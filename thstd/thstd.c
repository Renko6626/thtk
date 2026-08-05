/*
 * Redistribution and use in source and binary forms, with
 * or without modification, are permitted provided that the
 * following conditions are met:
 *
 * 1. Redistributions of source code must retain this list
 *    of conditions and the following disclaimer.
 * 2. Redistributions in binary form must reproduce this
 *    list of conditions and the following disclaimer in the
 *    documentation and/or other materials provided with the
 *    distribution.
 *
 * THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND
 * CONTRIBUTORS "AS IS" AND ANY EXPRESS OR IMPLIED
 * WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED
 * WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A
 * PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE
 * COPYRIGHT OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT,
 * INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR
 * CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO,
 * PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
 * DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
 * CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN
 * CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE
 * OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS
 * SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH
 * DAMAGE.
 */
#include <config.h>
#include <ctype.h>
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>
#include "file.h"
#include "seqmap.h"
#include "thstd.h"
#include "program.h"
#include "util.h"
#include "value.h"
#include "mygetopt.h"

unsigned int option_version;
static const char* option_map_file = NULL;
static _Bool option_label_jumps = 0;
static seqmap_t* option_ins_names = NULL;

typedef struct {
    uint32_t offset;
    unsigned int id;
} std_jump_label_t;

typedef struct {
    char* name;
    uint32_t offset;
} std_parsed_label_t;

typedef struct {
    std_instr_t* instr;
    size_t data_offset;
    char* name;
} std_label_fixup_t;

typedef struct {
    size_t data_offset;
    char* name;
} std_pending_fixup_t;

typedef struct {
    seqmap_t* map;
    seqmap_t* current;
    const char* fn;
} stdmap_state_t;

typedef struct {
    FILE* stream;
    const thstd_t* std;
    const id_format_pair_t* formats;
    std_jump_label_t* jump_labels;
    size_t jump_labels_count;
    size_t jump_labels_cap;
} std_dump_context_t;

typedef void (*std_dump_stage_func_t)(std_dump_context_t* ctx);

static const char*
std_get_mapped_ins_name(
    uint16_t type,
    char* fallback,
    size_t fallback_size);

static const std_jump_label_t*
std_find_jump_label(
    const std_jump_label_t* labels,
    size_t label_count,
    uint32_t offset);

/* Some of the S's here are actually colors. */
static const id_format_pair_t formats_v0[] = {
    { 0, "Sff" },
    { 1, "Sff" },
    { 2, "Sff" },
    { 3, "Sff" },
    { 4, "Sff" },
    { 5, "Sff" },
    { 6, "SSf" },
    { 7, "fff" },
    { 8, "SSf" },
    { 9, "Sff" },
    { 10, "Sff" },
    { 11, "fff" },
    { 12, "Sff" },
    { 13, "Sff" },
    { 0, NULL }
};

static const id_format_pair_t formats_v1[] = {
    { 0, "" },
    { 1, "SS" },
    { 2, "fff" },
    { 3, "SSfff" },
    { 4, "fff" },
    { 5, "SSfff" },
    { 6, "fff" },
    { 7, "f" },
    { 8, "Cff" },
    { 9, "SSCff" },
    { 10, "SSfffffffff" },
    { 12, "S" },
    { 13, "S" },
    { 14, "SS" },
    { 16, "S" },
    { 17, "S" },
    { 18, "SSfff" },
    { 19, "S" },
    { 0, NULL }
};


static const id_format_pair_t formats_v2[] = {
    { 0, "" },
    { 1, "SS" },
    { 2, "fff" },
    { 3, "SSfff" },
    { 4, "fff" },
    { 5, "SSfff" },
    { 6, "fff" },
    { 7, "f" },
    { 8, "Cff" },
    { 9, "SSCff" },
    { 10, "SSfffffffff" },
    { 12, "S" },
    { 13, "S" },
    { 14, "SSS" },
    { 16, "S" },
    { 17, "S" },
    { 18, "SSfff" },
    { 19, "S" },
    { 21, "SSf"},
    { 0, NULL }
};

static uint32_t
std_format_param_size(
    const char* format)
{
    uint32_t bytes = 0;

    if (!format)
        return 0;

    while (*format) {
        switch (*format++) {
        case 'S':
        case 'f':
        case 'C':
        case 'i':
            bytes += sizeof(uint32_t);
            break;
        default:
            break;
        }
    }

    return bytes;
}

static const id_format_pair_t*
std_get_formats(void)
{
    return option_version == 0 ? formats_v0 :
           option_version == 1 ? formats_v1 : formats_v2;
}

static uint16_t
std_get_jump_opcode(void)
{
    return option_version == 0 ? 4 : 1;
}

static uint32_t
std_instr_param_size_by_type(
    uint16_t type)
{
    const char* format = find_format(std_get_formats(), type);
    if (!format)
        return 0;
    return std_format_param_size(format);
}

static uint32_t
std_instr_write_size(
    const std_instr_t* instr)
{
    if (option_version == 0)
        return sizeof(std_instr_t) + std_instr_param_size_by_type(instr->type);
    return instr->size;
}

static uint32_t
std_v0_script_instr_size(void)
{
    return sizeof(std_instr_t) + std_format_param_size("Sff");
}

static _Bool
std_jump_param_to_script_offset(
    int32_t param,
    uint32_t* offset)
{
    if (param < 0)
        return 0;

    if (option_version == 0) {
        *offset = (uint32_t)param * std_v0_script_instr_size();
        return 1;
    }

    *offset = (uint32_t)param;
    return 1;
}

static _Bool
std_script_offset_to_jump_param(
    uint32_t offset,
    int32_t* param)
{
    if (option_version == 0) {
        const uint32_t unit = std_v0_script_instr_size();
        if (unit == 0 || offset % unit != 0)
            return 0;
        *param = (int32_t)(offset / unit);
        return 1;
    }

    *param = (int32_t)offset;
    return 1;
}

static int
stdmap_control(
    stdmap_state_t* state,
    int linenum,
    const char* cline)
{
    (void)linenum;
    if (!strcmp(cline, "!ins_names")) {
        state->current = state->map;
        return 0;
    }
    fprintf(stderr, "%s:%s:%u: unknown control line '%s'\n", argv0, state->fn, linenum, cline);
    return 1;
}

static int
stdmap_set(
    stdmap_state_t* state,
    int linenum,
    const seqmap_entry_t* ent)
{
    const char* ptr;

    if (!state->current) {
        fprintf(stderr, "%s:%s:%u: entry outside of a section\n", argv0, state->fn, linenum);
        return 1;
    }

    if (!ent->value || ent->value[0] == '\0') {
        seqmap_set(state->current, ent);
        return 0;
    }

    ptr = ent->value;
    if ((ptr[0] >= '0' && ptr[0] <= '9') || ptr[0] == '\0') {
        fprintf(stderr, "%s:%s:%u: '%s' isn't valid identifier\n", argv0, state->fn, linenum, ent->value);
        return 1;
    }

    while (*ptr) {
        if (!(isalnum((unsigned char)*ptr) || *ptr == '_')) {
            fprintf(stderr, "%s:%s:%u: '%s' isn't valid identifier\n", argv0, state->fn, linenum, ent->value);
            return 1;
        }
        ++ptr;
    }

    if (!strncmp(ent->value, "ins_", 4)) {
        fprintf(stderr, "%s:%s:%u: mnemonic can't start with 'ins_'\n", argv0, state->fn, linenum);
        return 1;
    }

    seqmap_set(state->current, ent);
    return 0;
}

static int
std_compare_jump_label(
    const void* a,
    const void* b)
{
    const std_jump_label_t* la = (const std_jump_label_t*)a;
    const std_jump_label_t* lb = (const std_jump_label_t*)b;
    if (la->offset < lb->offset)
        return -1;
    if (la->offset > lb->offset)
        return 1;
    return 0;
}

static _Bool
std_script_offset_exists(
    const thstd_t* std,
    uint32_t target)
{
    std_instr_t* instr;
    uint32_t offset = 0;

    list_for_each(&std->instrs, instr) {
        if (offset == target)
            return 1;
        offset += std_instr_write_size(instr);
    }

    return 0;
}

static void
std_dump_stage_collect_jump_labels(
    std_dump_context_t* ctx)
{
    std_instr_t* instr;
    const uint16_t jump_opcode = std_get_jump_opcode();

    if (!option_label_jumps)
        return;

    list_for_each(&ctx->std->instrs, instr) {
        if (instr->type == jump_opcode) {
            int32_t target = 0;
            uint32_t target_offset = 0;
            const uint32_t param_size = option_version == 0 ?
                std_instr_param_size_by_type(instr->type) :
                (uint32_t)(instr->size - sizeof(std_instr_t));

            if (param_size >= sizeof(int32_t)) {
                _Bool duplicate = 0;
                memcpy(&target, (char*)instr + sizeof(std_instr_t), sizeof(int32_t));

                if (!std_jump_param_to_script_offset(target, &target_offset))
                    continue;
                if (!std_script_offset_exists(ctx->std, target_offset))
                    continue;

                for (size_t i = 0; i < ctx->jump_labels_count; ++i) {
                    if (ctx->jump_labels[i].offset == target_offset) {
                        duplicate = 1;
                        break;
                    }
                }

                if (!duplicate) {
                    util_vec_ensure(&ctx->jump_labels,
                                    &ctx->jump_labels_cap,
                                    ctx->jump_labels_count + 1,
                                    sizeof(*ctx->jump_labels));
                    ctx->jump_labels[ctx->jump_labels_count].offset = target_offset;
                    ctx->jump_labels[ctx->jump_labels_count].id = 0;
                    ctx->jump_labels_count++;
                }
            }
        }
    }

    if (ctx->jump_labels_count > 1) {
        qsort(ctx->jump_labels,
              ctx->jump_labels_count,
              sizeof(*ctx->jump_labels),
              std_compare_jump_label);
    }
    for (size_t i = 0; i < ctx->jump_labels_count; ++i)
        ctx->jump_labels[i].id = (unsigned int)(i + 1);
}

static void
std_dump_stage_emit_script(
    std_dump_context_t* ctx)
{
    std_instr_t* instr;
    uint32_t time = 0;
    uint32_t script_offset = 0;
    const uint16_t jump_opcode = std_get_jump_opcode();

    fprintf(ctx->stream, "\n");
    fprintf(ctx->stream, "SCRIPT:\n");

    list_for_each(&ctx->std->instrs, instr) {
        char fallback_ins_name[32];
        const char* ins_name;
        const std_jump_label_t* label_here = std_find_jump_label(ctx->jump_labels, ctx->jump_labels_count, script_offset);
        const char *format = find_format(ctx->formats, instr->type);
        uint32_t param_size;

        if (!format) {
            fprintf(stderr, "%s: id %d was not found in the format table\n", argv0, instr->type);
            abort();
        }

        if (label_here)
            fprintf(ctx->stream, "@loop_%u:\n", label_here->id);

        if (instr->time != time) {
            fprintf(ctx->stream, "%i:\n", instr->time);
            time = instr->time;
        }

        ins_name = std_get_mapped_ins_name(instr->type, fallback_ins_name, sizeof(fallback_ins_name));
        fprintf(ctx->stream, "    %s(", ins_name);

        param_size = option_version == 0 ?
            std_instr_param_size_by_type(instr->type) :
            (uint32_t)(instr->size - sizeof(std_instr_t));

        if (option_label_jumps && instr->type == jump_opcode && param_size >= sizeof(int32_t) * 2) {
            int32_t target = 0;
            int32_t target_time = 0;
            const std_jump_label_t* target_label;
            uint32_t target_offset = 0;

            memcpy(&target, (char*)instr + sizeof(std_instr_t), sizeof(int32_t));
            memcpy(&target_time, (char*)instr + sizeof(std_instr_t) + sizeof(int32_t), sizeof(int32_t));

            if (std_jump_param_to_script_offset(target, &target_offset))
                target_label = std_find_jump_label(ctx->jump_labels, ctx->jump_labels_count, target_offset);
            else
                target_label = NULL;
            if (target_label)
                fprintf(ctx->stream, "@loop_%u, %d", target_label->id, target_time);
            else
                fprintf(ctx->stream, "%d, %d", target, target_time);

            if (param_size > sizeof(int32_t) * 2) {
                const uint32_t* extra = (const uint32_t*)((char*)instr + sizeof(std_instr_t) + sizeof(int32_t) * 2);
                const size_t extra_count = (size_t)((param_size - sizeof(int32_t) * 2) / sizeof(uint32_t));
                for (size_t i = 0; i < extra_count; ++i)
                    fprintf(ctx->stream, ", %u", extra[i]);
            }
        } else if (param_size > 0) {
            value_t* values;
            values = value_list_from_data(value_from_data,
                                          (unsigned char*)((char*)instr + sizeof(std_instr_t)),
                                          param_size,
                                          format);
            if (!values)
                abort();

            for (size_t i = 0; values[i].type; ++i) {
                char* disp = value_to_text(&values[i]);
                if (i != 0)
                    fprintf(ctx->stream, ", ");
                fprintf(ctx->stream, "%s", disp);
                value_free(&values[i]);
                free(disp);
            }

            free(values);
        }

        fprintf(ctx->stream, ");\n");
        script_offset += std_instr_write_size(instr);
    }
}

static seqmap_t*
stdmap_load_ins_names(
    const char* fn)
{
    FILE* f;
    seqmap_t* map;
    stdmap_state_t state;

    f = fopen(fn, "rb");
    if (!f) {
        fprintf(stderr, "%s: couldn't open %s for reading: %s\n", argv0, fn, strerror(errno));
        exit(1);
    }

    map = seqmap_new();
    state.map = map;
    state.current = map;
    state.fn = fn;
    seqmap_load("!stdmap", &state, (seqmap_setfunc_t)stdmap_set, (seqmap_controlfunc_t)stdmap_control, f, fn);
    fclose(f);
    return map;
}

static const char*
std_get_mapped_ins_name(
    uint16_t type,
    char* fallback,
    size_t fallback_size)
{
    seqmap_entry_t* ent;

    if (option_ins_names) {
        ent = seqmap_get(option_ins_names, type);
        if (ent && ent->value && ent->value[0])
            return ent->value;
    }

    snprintf(fallback, fallback_size, "ins_%u", type);
    return fallback;
}

static _Bool
std_parse_instruction_head(
    char* line,
    uint16_t* type,
    char** args_begin)
{
    char* lparen;
    char* name;
    char* end;

    lparen = strchr(line, '(');
    if (!lparen)
        return 0;

    name = line;
    while (*name == ' ' || *name == '\t')
        ++name;
    if (*name == '\0')
        return 0;

    end = lparen - 1;
    while (end >= name && (*end == ' ' || *end == '\t')) {
        *end = '\0';
        --end;
    }

    if (end < name)
        return 0;

    *lparen = '\0';

    if (!strncmp(name, "ins_", 4)) {
        char* endptr = NULL;
        unsigned long parsed = strtoul(name + 4, &endptr, 10);
        if (endptr == name + 4 || *endptr != '\0' || parsed > 0xFFFFUL) {
            *lparen = '(';
            return 0;
        }
        *type = (uint16_t)parsed;
    } else if (option_ins_names) {
        seqmap_entry_t* ent = seqmap_find(option_ins_names, name);
        if (!ent || ent->key < 0 || ent->key > 0xFFFF) {
            *lparen = '(';
            return 0;
        }
        *type = (uint16_t)ent->key;
    } else {
        *lparen = '(';
        return 0;
    }

    *lparen = '(';
    *args_begin = lparen + 1;
    return 1;
}

static _Bool
std_line_looks_instruction_call(
    const char* line)
{
    const char* p = line;
    while (*p == ' ' || *p == '\t')
        ++p;

    if (!((*p >= 'a' && *p <= 'z') ||
          (*p >= 'A' && *p <= 'Z') ||
          *p == '_')) {
        return 0;
    }

    return strchr(p, '(') != NULL;
}

static void
std_get_instruction_head_name(
    const char* line,
    char* out,
    size_t out_size)
{
    const char* p = line;
    const char* lparen;
    size_t n;

    while (*p == ' ' || *p == '\t')
        ++p;
    lparen = strchr(p, '(');
    if (!lparen) {
        snprintf(out, out_size, "%s", p);
        return;
    }

    n = (size_t)(lparen - p);
    while (n > 0 && (p[n - 1] == ' ' || p[n - 1] == '\t'))
        --n;

    if (n >= out_size)
        n = out_size - 1;
    memcpy(out, p, n);
    out[n] = '\0';
}

static const std_jump_label_t*
std_find_jump_label(
    const std_jump_label_t* labels,
    size_t label_count,
    uint32_t offset)
{
    size_t i;
    for (i = 0; i < label_count; ++i) {
        if (labels[i].offset == offset)
            return &labels[i];
    }
    return NULL;
}

static int
std_label_index_by_name(
    const std_parsed_label_t* labels,
    size_t label_count,
    const char* name)
{
    size_t i;
    for (i = 0; i < label_count; ++i) {
        if (!strcmp(labels[i].name, name))
            return (int)i;
    }
    return -1;
}

static int
std_parse_label_definition(
    const char* line,
    char* out,
    size_t out_size)
{
    const char* p;
    const char* colon;
    size_t n;

    if (!line || line[0] != '@')
        return 0;

    p = line + 1;
    colon = strchr(p, ':');
    if (!colon)
        return 0;

    n = (size_t)(colon - p);
    if (!n || n >= out_size)
        return -1;

    memcpy(out, p, n);
    out[n] = '\0';

    for (size_t i = 0; i < n; ++i) {
        if (!(out[i] == '_' || (out[i] >= '0' && out[i] <= '9') ||
              (out[i] >= 'a' && out[i] <= 'z') || (out[i] >= 'A' && out[i] <= 'Z')))
            return -1;
    }
    if (out[0] >= '0' && out[0] <= '9')
        return -1;
    return 1;
}

static thstd_t*
std_read_file(
    FILE* in)
{
    /* Input. */
    long file_size;
    unsigned char* map;
    unsigned char* map_base;

    /* Helpers. */
    std_header_t *header;
    std_entry_t *entry;
    std_entry_header_t *entry_header;
    std_object_instance_t *instance;
    std_instr_t *instr;
    uint32_t *offsets;

    /* Temporary */
    unsigned int *quad_type;
    size_t i;

    thstd_t* std = malloc(sizeof(*std));
    list_init(&std->entries);
    list_init(&std->instances);
    list_init(&std->instrs);

    std->map_size = file_size = file_fsize(in);
    std->map = map_base = file_mmap(in, file_size);
    map = map_base;

    std->header = header = (std_header_t*)map;
    std->header_06 = (std_header_06_t*)map;
    std->header_10 = (std_header_10_t*)map;
    std->instance_count = 0;

    if (option_version == 0)
        offsets = (uint32_t*)(map_base + sizeof(std_header_06_t));
    else
        offsets = (uint32_t*)(map_base + sizeof(std_header_10_t));

    for(i = 0; i < header->nb_objects; i++) {
        entry = malloc(sizeof(*entry));
        list_append_new(&std->entries, entry);

        list_init(&entry->quads);

        map = map_base + offsets[i];
        entry_header = (std_entry_header_t*)map;
        entry->header = entry_header;
        map += sizeof(*entry_header);


        for(;;) {
            quad_type = (unsigned int*)map;
            if (*quad_type == 0x0004FFFF) {
                break;
            }

            list_append_new(&entry->quads, (std_object_t*)map);

            map = map + sizeof(std_object_t);
        }
    }

    if (option_version == 0)
        map = (map_base + std->header_06->faces_offset);
    else
        map = (map_base + std->header_10->faces_offset);
    for(;;) {
        instance = (std_object_instance_t*)map;
        if (instance->object_id == 0xFFFF) {
            break;
        }

        list_append_new(&std->instances, instance);
        map = map + sizeof(std_object_instance_t);
    }

    if (option_version == 0) {
        instr = (std_instr_t*)(map_base + std->header_06->script_offset);
    }
    else
        instr = (std_instr_t*)(map_base + std->header_10->script_offset);

    for(;;) {
        if (instr->size == 0xFFFF)
            break;
        list_append_new(&std->instrs, instr);

        if (option_version == 0)
            instr = (std_instr_t*)((char*)instr + instr->size +
                                   sizeof(uint32_t)*2);
        else
            instr = (std_instr_t*)((char*)instr + instr->size);
    }

    return std;
}

static void
std_dump(
    FILE* stream,
    const thstd_t* std)
{
    std_entry_t* entry;
    std_entry_header_t *entry_header;
    std_object_t *object;
    std_object_instance_t *instance;

    const id_format_pair_t *formats = std_get_formats();
    std_dump_context_t dump_ctx;
    const std_dump_stage_func_t script_stages[] = {
        std_dump_stage_collect_jump_labels,
        std_dump_stage_emit_script
    };

    uint16_t object_id;

    if (option_version == 0) {
        fprintf(stream, "Stage: %s\n", std->header_06->stage_name);
        fprintf(stream, "Song1: %s\n", std->header_06->song1_name);
        fprintf(stream, "Path1: %s\n", std->header_06->song1_path);
        fprintf(stream, "Song2: %s\n", std->header_06->song2_name);
        fprintf(stream, "Path2: %s\n", std->header_06->song2_path);
        fprintf(stream, "Song3: %s\n", std->header_06->song3_name);
        fprintf(stream, "Path3: %s\n", std->header_06->song3_path);
        fprintf(stream, "Song4: %s\n", std->header_06->song4_name);
        fprintf(stream, "Path4: %s\n", std->header_06->song4_path);
        fprintf(stream, "Std_unknown: %i\n", std->header_06->unknown);
    } else {
        fprintf(stream, "ANM: %s\n", std->header_10->anm_name);
        fprintf(stream, "Std_unknown: %i\n", std->header_10->unknown);
    }

    object_id = 0;
    list_for_each(&std->entries, entry) {
        entry_header = entry->header;
        fprintf(stream, "\n");
        fprintf(stream, "ENTRY:\n");
        fprintf(stream, "    Unknown: %i\n", entry_header->unknown);
        fprintf(stream, "    Position: %g %g %g\n",
                entry_header->x, entry_header->y, entry_header->z);
        fprintf(stream, "    Depth: %g\n", entry_header->depth);
        fprintf(stream, "    Width: %g\n", entry_header->width);
        fprintf(stream, "    Height: %g\n", entry_header->height);

        list_for_each(&entry->quads, object) {
            fprintf(stream, "\n");
            fprintf(stream, "    QUAD:\n");
            fprintf(stream, "        Type: %i\n", object->unknown);
            fprintf(stream, "        Script_index: %i\n", object->script_index);
            fprintf(stream, "        Position: %g %g %g\n",
                    object->x, object->y, object->z);
            fprintf(stream, "        Padding: %i\n", object->_padding);
            fprintf(stream, "        Width: %g\n", object->width);
            fprintf(stream, "        Height: %g\n", object->height);
        }
        fprintf(stream, "\n");

        list_for_each(&std->instances, instance) {
            if (instance->object_id != object_id)
                continue;

            fprintf(stream, "    FACE: ");
            fprintf(stream, "%i ", instance->unknown1);
            fprintf(stream, "%g %g %g\n",
                    instance->x, instance->y, instance->z);
        }

        object_id++;
    }

    dump_ctx.stream = stream;
    dump_ctx.std = std;
    dump_ctx.formats = formats;
    dump_ctx.jump_labels = NULL;
    dump_ctx.jump_labels_count = 0;
    dump_ctx.jump_labels_cap = 0;

    for (size_t stage = 0; stage < sizeof(script_stages) / sizeof(script_stages[0]); ++stage)
        script_stages[stage](&dump_ctx);

    free(dump_ctx.jump_labels);
}

static char*
filename_cut(
    char *line,
    size_t len)
{
    char *p = line;

    assert(line);

    if (len == 0) {
        return line;
    }

    /* isspace(3) is only asking for trouble; we don't parse Unicode anyway. */
#define is_space(c) (c == ' ' || c == '\t')

    while(len > 0 && is_space(*p)) {
        len--;
        p++;
    }

    char *start = p;
    char *end = p;

    while(len > 0 && *p != '\n') {
        if (!is_space(*p)) {
            end = p;
        }
        len--;
        p++;
    }

#undef is_space

    end[len == 0 ? 0 : 1] = '\0';
    return start;
}

static thstd_t *
std_create(
    const char *spec)
{
    FILE *f;
    char line[4096];
    thstd_t *std;
    std_header_t *header;
    std_entry_t *entry = NULL;
    std_object_instance_t *instance;
    std_object_t *quad = NULL;
    std_instr_t *instr = NULL;
    std_parsed_label_t* labels = NULL;
    size_t labels_count = 0;
    size_t labels_cap = 0;
    std_label_fixup_t* fixups = NULL;
    size_t fixups_count = 0;
    size_t fixups_cap = 0;
    _Bool set_object = 1;
    _Bool in_script = 0;
    int16_t object_id = -1;

    uint32_t instr_time = 0;
    uint32_t script_offset = 0;

    const id_format_pair_t *formats =
        option_version == 0 ? formats_v0 :
      option_version == 1 ? formats_v1 : formats_v2;

    f = fopen(spec, "r");
    if (!f) {
        fprintf(stderr, "%s: couldn't open %s for reading: %s\n",
                argv0, spec, strerror(errno));
        exit(1);
    }

    std = malloc(sizeof(*std));
    std->map = NULL;
    std->map_size = 0;

    if (option_version == 0) {
        std->header_06 = malloc(sizeof(std_header_06_t));
        header = std->header = (std_header_t*) std->header_06;
    } else {
        std->header_10 = malloc(sizeof(std_header_10_t));
        header = std->header = (std_header_t*) std->header_10;
    }

    header->nb_faces = 0;
    header->nb_objects = 0;
    std->instance_count = 0;

    list_init(&std->entries);
    list_init(&std->instances);
    list_init(&std->instrs);

    while (fgets(line, sizeof(line), f)) {
        char* comment = strstr(line, "//");
        if (comment)
            *comment = '\0';

        /* Ignore indenting */
        while(line[0] == ' ' || line[0] == '\t') {
            memmove(line, line+1, 4095);
        }

        {
            char label_name[256];
            int label_parse = std_parse_label_definition(line, label_name, sizeof(label_name));
            if (label_parse < 0) {
                fprintf(stderr, "%s: invalid label definition: %s\n", argv0, line);
                exit(1);
            }
            if (label_parse > 0) {
                if (std_label_index_by_name(labels, labels_count, label_name) >= 0) {
                    fprintf(stderr, "%s: duplicate label: @%s\n", argv0, label_name);
                    exit(1);
                }

                util_vec_ensure(&labels, &labels_cap, labels_count + 1, sizeof(*labels));
                labels[labels_count].name = strdup(label_name);
                labels[labels_count].offset = script_offset;
                labels_count++;
                continue;
            }
        }

        if (line[0] == '\0' || line[0] == '\n')
            continue;

        if (option_version >= 1 &&
            util_strcmp_ref(line, stringref("ANM: ")) == 0) {
            size_t offset = stringref("ANM: ").len;
            char *name = filename_cut(line + offset, sizeof(line) - offset);
            memset(std->header_10->anm_name, 0, 128);
            strncpy(std->header_10->anm_name, name, 128);
        } else if ( option_version == 0 &&
                    util_strcmp_ref(line, stringref("Std_unknown: ")) == 0) {
            if (1 != sscanf(line, "Std_unknown: %u", &std->header_06->unknown)) {
                fprintf(stderr, "%s: Script parsing failed for %s\n",
                        argv0, line);
                exit(1);
            }
        } else if ( option_version == 1 &&
                    util_strcmp_ref(line, stringref("Std_unknown: ")) == 0) {
            if (1 != sscanf(line, "Std_unknown: %u", &std->header_10->unknown)) {
                fprintf(stderr, "%s: Script parsing failed for %s\n",
                        argv0, line);
                exit(1);
            }
        } else if ( option_version == 0 &&
                    util_strcmp_ref(line, stringref("Stage: ")) == 0) {
            size_t offset = stringref("Stage: ").len;
            char *name = filename_cut(line + offset, sizeof(line) - offset);
            if (name[0] == '\n')
                name[0] = ' ';
            memset(std->header_06->stage_name, 0, 128);
            strncpy(std->header_06->stage_name, name, 128);
        } else if ( option_version == 0 &&
                    util_strcmp_ref(line, stringref("Song1: ")) == 0) {
            size_t offset = stringref("Songx: ").len;
            char *name = filename_cut(line + offset, sizeof(line) - offset);
            if (name[0] == '\n')
                name[0] = ' ';
            memset(std->header_06->song1_name, 0, 128);
            strncpy(std->header_06->song1_name, name, 128);
        } else if ( option_version == 0 &&
                    util_strcmp_ref(line, stringref("Song2: ")) == 0) {
            size_t offset = stringref("Songx: ").len;
            char *name = filename_cut(line + offset, sizeof(line) - offset);
            if (name[0] == '\n')
                name[0] = ' ';
            memset(std->header_06->song2_name, 0, 128);
            strncpy(std->header_06->song2_name, name, 128);
        } else if ( option_version == 0 &&
                    util_strcmp_ref(line, stringref("Song3: ")) == 0) {
            size_t offset = stringref("Songx: ").len;
            char *name = filename_cut(line + offset, sizeof(line) - offset);
            if (name[0] == '\n')
                name[0] = ' ';
            memset(std->header_06->song3_name, 0, 128);
            strncpy(std->header_06->song3_name, name, 128);
        } else if ( option_version == 0 &&
                    util_strcmp_ref(line, stringref("Song4: ")) == 0) {
            size_t offset = stringref("Songx: ").len;
            char *name = filename_cut(line + offset, sizeof(line) - offset);
            if (name[0] == '\n')
                name[0] = ' ';
            memset(std->header_06->song4_name, 0, 128);
            strncpy(std->header_06->song4_name, name, 128);
        } else if ( option_version == 0 &&
                    util_strcmp_ref(line, stringref("Path1: ")) == 0) {
            size_t offset = stringref("Pathx: ").len;
            char *name = filename_cut(line + offset, sizeof(line) - offset);
            if (name[0] == '\n')
                name[0] = ' ';
            memset(std->header_06->song1_path, 0, 128);
            strncpy(std->header_06->song1_path, name, 128);
        } else if ( option_version == 0 &&
                    util_strcmp_ref(line, stringref("Path2: ")) == 0) {
            size_t offset = stringref("Pathx: ").len;
            char *name = filename_cut(line + offset, sizeof(line) - offset);
            if (name[0] == '\n')
                name[0] = ' ';
            memset(std->header_06->song2_path, 0, 128);
            strncpy(std->header_06->song2_path, name, 128);
        } else if ( option_version == 0 &&
                    util_strcmp_ref(line, stringref("Path3: ")) == 0) {
            size_t offset = stringref("Pathx: ").len;
            char *name = filename_cut(line + offset, sizeof(line) - offset);
            if (name[0] == '\n')
                name[0] = ' ';
            memset(std->header_06->song3_path, 0, 128);
            strncpy(std->header_06->song3_path, name, 128);
        } else if ( option_version == 0 &&
                    util_strcmp_ref(line, stringref("Path4: ")) == 0) {
            size_t offset = stringref("Pathx: ").len;
            char *name = filename_cut(line + offset, sizeof(line) - offset);
            if (name[0] == '\n')
                name[0] = ' ';
            memset(std->header_06->song4_path, 0, 128);
            strncpy(std->header_06->song4_path, name, 128);
        } else if (util_strcmp_ref(line, stringref("ENTRY:")) == 0) {
            in_script = 0;
            std->header->nb_objects++;
            entry = malloc(sizeof(*entry));
            list_init(&entry->quads);
            entry->header = malloc(sizeof(*entry->header));
            list_append_new(&std->entries, entry);
            set_object = 1;
            object_id++;
        } else if (util_strcmp_ref(line, stringref("SCRIPT:")) == 0) {
            in_script = 1;
            continue;
        } else if (util_strcmp_ref(line, stringref("QUAD:")) == 0) {
            std->header->nb_faces++;
            quad = malloc(sizeof(*quad));
            list_append_new(&entry->quads, quad);
            set_object = 0;
        } else if (util_strcmp_ref(line, stringref("FACE: ")) == 0) {
            instance = malloc(sizeof(*instance));
            instance->object_id = object_id;
            if (4 != sscanf(line, "FACE: %hu %g %g %g",
                            &instance->unknown1, &instance->x,
                            &instance->y, &instance->z)) {
                fprintf(stderr, "%s: Script parsing failed for %s\n",
                        argv0, line);
                exit(1);
            }
            std->instance_count++;
            list_append_new(&std->instances, instance);
        } else {
            uint16_t parsed_type = 0;
            char* args_begin = NULL;

            if (std_parse_instruction_head(line, &parsed_type, &args_begin)) {
            std_pending_fixup_t* pending_fixups = NULL;
            size_t pending_fixups_count = 0;
            size_t pending_fixups_cap = 0;

            instr = malloc(sizeof(*instr));
            instr->size = sizeof(*instr);
            instr->time = instr_time;

            instr->type = parsed_type;

            const char *format = find_format(formats, instr->type);
            const uint32_t expected_param_size = std_format_param_size(format);
            uint32_t parsed_param_size = 0;
            if (!format) {
                fprintf(stderr, "%s: id %d was not found in the format table\n", argv0, instr->type);
                abort();
            }

            char *before = args_begin;
            char *after = NULL;
            for(;;) {
                int32_t i;
                float f;
                uint8_t C;
                _Bool parsed = 0;

                if (*before == '@') {
                    const char* name_start = before + 1;
                    const char* p = name_start;
                    size_t n = 0;
                    char* name;

                    while (*p == '_' || (*p >= '0' && *p <= '9') ||
                           (*p >= 'a' && *p <= 'z') || (*p >= 'A' && *p <= 'Z')) {
                        ++p;
                    }

                    n = (size_t)(p - name_start);
                    if (!n) {
                        fprintf(stderr, "%s: malformed label reference in %s\n", argv0, line);
                        exit(1);
                    }

                    name = malloc(n + 1);
                    memcpy(name, name_start, n);
                    name[n] = '\0';

                    instr->size = instr->size + (uint16_t)sizeof(int32_t);
                    instr = realloc(instr, instr->size);
                          parsed_param_size += (uint32_t)sizeof(int32_t);
                    i = 0;
                    memcpy((void*)((uintptr_t)instr + instr->size - (uintptr_t)sizeof(int32_t)),
                           &i, sizeof(int32_t));

                    util_vec_ensure(&pending_fixups, &pending_fixups_cap, pending_fixups_count + 1, sizeof(*pending_fixups));
                    pending_fixups[pending_fixups_count].data_offset = instr->size - sizeof(int32_t);
                    pending_fixups[pending_fixups_count].name = name;
                    pending_fixups_count++;

                    after = (char*)p;
                    parsed = 1;
                }

                if (!parsed) {
                    i = strtol(before, &after, 10);
                    if (after == before && *before != '#') {
                        break;
                    }
                    instr->size = instr->size + (uint16_t)sizeof(int32_t);
                    instr = realloc(instr, instr->size);
                    parsed_param_size += (uint32_t)sizeof(int32_t);
                    if(*before == '#') {
                        for(size_t pos = 0; pos < 4; pos++) {
                            if(1 != sscanf(before + (pos*2) + 1, "%02hhx", &C)) {
                                fprintf(stderr, "%s: malformed color structure\n", argv0);
                                abort();
                            }
                            memcpy((char*)((uintptr_t)instr + instr->size - (uintptr_t)sizeof(int32_t)) + pos*sizeof(uint8_t), &C, sizeof(uint8_t));
                        }
                        after = before + stringref("#RRBBGGAA").len;
                    } else if (*after == 'f' || *after == '.') {
                        f = strtof(before, &after);
                        memcpy((void*)((uintptr_t)instr + instr->size - (uintptr_t)sizeof(float)),
                               &f, sizeof(float));
                        ++after;
                    } else {
                        memcpy((void*)((uintptr_t)instr + instr->size - (uintptr_t)sizeof(int32_t)),
                               &i, sizeof(int32_t));
                    }
                }
                before = after;
                while (before[0] == ',' || before[0] == ' ') {
                    before++;
                }
            }

            while (parsed_param_size < expected_param_size) {
                int32_t zero = 0;
                instr->size = instr->size + (uint16_t)sizeof(int32_t);
                instr = realloc(instr, instr->size);
                memcpy((void*)((uintptr_t)instr + instr->size - (uintptr_t)sizeof(int32_t)),
                       &zero, sizeof(int32_t));
                parsed_param_size += (uint32_t)sizeof(int32_t);
            }

            if (parsed_param_size > expected_param_size) {
                fprintf(stderr, "%s: too many parameters for ins_%u\n", argv0, instr->type);
                exit(1);
            }

            list_append_new(&std->instrs, instr);
            script_offset += std_instr_write_size(instr);

            for (size_t i = 0; i < pending_fixups_count; ++i) {
                util_vec_ensure(&fixups, &fixups_cap, fixups_count + 1, sizeof(*fixups));
                fixups[fixups_count].instr = instr;
                fixups[fixups_count].data_offset = pending_fixups[i].data_offset;
                fixups[fixups_count].name = pending_fixups[i].name;
                fixups_count++;
            }
            free(pending_fixups);
            } else {
            if (in_script && std_line_looks_instruction_call(line)) {
                char head[128];
                std_get_instruction_head_name(line, head, sizeof(head));
                if (option_ins_names) {
                    fprintf(stderr,
                            "%s: unknown instruction '%s' (map: %s)\n",
                            argv0,
                            head,
                            option_map_file ? option_map_file : "<unknown>");
                } else {
                    fprintf(stderr,
                            "%s: unknown instruction '%s' (did you forget -m STDMAP?)\n",
                            argv0,
                            head);
                }
                exit(1);
            }

            if (object_id >= 0) {
                if (set_object) {
                    sscanf(line, "Unknown: %hu", &entry->header->unknown);
                    sscanf(line, "Position: %g %g %g",
                           &entry->header->x, &entry->header->y, &entry->header->z);
                    sscanf(line, "Depth: %g", &entry->header->depth);
                    sscanf(line, "Width: %g", &entry->header->width);
                    sscanf(line, "Height: %g", &entry->header->height);
                } else  {
                    sscanf(line, "Type: %hu", &quad->unknown);
                    sscanf(line, "Script_index: %hu", &quad->script_index);
                    sscanf(line, "Position: %g %g %g",
                           &quad->x, &quad->y, &quad->z);
                    sscanf(line, "Padding: %hu", &quad->_padding);
                    sscanf(line, "Width: %g", &quad->width);
                    sscanf(line, "Height: %g", &quad->height);
                }
            }
            if (in_script) {
                unsigned int parsed_time;
                if (sscanf(line, "%u", &parsed_time) == 1) {
                    instr_time = parsed_time;
                } else if (!(line[0] == '\n' || line[0] == '\0')) {
                    fprintf(stderr, "%s: unrecognized script line: %s\n", argv0, line);
                    exit(1);
                }
            } else {
                sscanf(line, "%u", &instr_time);
            }
            }
        }
    }
    fclose(f);

    for (size_t i = 0; i < fixups_count; ++i) {
        int idx = std_label_index_by_name(labels, labels_count, fixups[i].name);
        int32_t target_param;
        const uint16_t jump_opcode = std_get_jump_opcode();
        if (idx < 0) {
            fprintf(stderr, "%s: label not found: @%s\n", argv0, fixups[i].name);
            exit(1);
        }

        if (option_version == 0 &&
            fixups[i].instr->type == jump_opcode &&
            fixups[i].data_offset == sizeof(std_instr_t)) {
            if (!std_script_offset_to_jump_param(labels[idx].offset, &target_param)) {
                fprintf(stderr, "%s: label offset cannot be encoded: @%s\n", argv0, fixups[i].name);
                exit(1);
            }
        } else {
            target_param = (int32_t)labels[idx].offset;
        }

        memcpy((char*)fixups[i].instr + fixups[i].data_offset,
               &target_param,
               sizeof(int32_t));
    }

    for (size_t i = 0; i < labels_count; ++i)
        free(labels[i].name);
    for (size_t i = 0; i < fixups_count; ++i)
        free(fixups[i].name);
    free(labels);
    free(fixups);

    if (option_version == 0)
        std->header_06->faces_offset = (sizeof(std_header_06_t) +
                                        sizeof(int32_t) * std->header->nb_objects +
                                        sizeof(std_entry_header_t) * std->header->nb_objects +
                                        sizeof(int32_t) * std->header->nb_objects +
                                        sizeof(std_object_t) * std->header->nb_faces);
    else
        std->header_10->faces_offset = (sizeof(std_header_10_t) +
                                        sizeof(int32_t) * std->header->nb_objects +
                                        sizeof(std_entry_header_t) * std->header->nb_objects +
                                        sizeof(int32_t) * std->header->nb_objects +
                                        sizeof(std_object_t) * std->header->nb_faces);

    int inst_test = 0;
    list_for_each(&std->instances, instance) {
        inst_test++;
    }
    if (option_version == 0)
        std->header_06->script_offset = (std->header_06->faces_offset +
                                         sizeof(std_object_instance_t) * std->instance_count +
                                         sizeof(int32_t) * 4);
    else
        std->header_10->script_offset = (std->header_10->faces_offset +
                                         sizeof(std_object_instance_t) * std->instance_count +
                                         sizeof(int32_t) * 4);

    return std;
}

static void
std_write(
          thstd_t* std,
          const char *filename)
{
    FILE *stream;
    size_t i;
    std_entry_t *entry;
    std_object_t *quad;
    std_object_instance_t *instance;
    std_instr_t *instr;
    uint32_t offset;
    uint32_t entry_offset;
    int32_t endcode;

    stream = fopen(filename, "wb");
    if (!stream) {
        fprintf(stderr, "%s: couldn't open %s for writing: %s\n",
                argv0, filename, strerror(errno));
    }

    if (option_version == 0) {
        file_write(stream, std->header_06, sizeof(std_header_06_t));
        offset = sizeof(std_header_06_t);
    } else {
        file_write(stream, std->header_10, sizeof(std_header_10_t));
        offset = sizeof(std_header_10_t);
    }


    entry_offset = (offset +
                    sizeof(int32_t) * (uint32_t)std->header->nb_objects);

    i = 0;
    list_for_each(&std->entries, entry) {
        entry->header->id = i;

        file_seek(stream, offset + i*sizeof(int32_t));
        file_write(stream, &entry_offset, sizeof(uint32_t));

        file_seek(stream, entry_offset);
        file_write(stream, entry->header, sizeof(std_entry_header_t));
        entry_offset += sizeof(std_entry_header_t);

        list_for_each(&entry->quads, quad) {
            quad->size = 0x1c;
            file_write(stream, quad, sizeof(std_object_t));
            entry_offset += sizeof(std_object_t);
        }

        endcode = 0x0004FFFF;
        file_write(stream, &endcode, sizeof(int32_t));
        entry_offset += sizeof(int32_t);

        i++;
    }

    list_for_each(&std->instances, instance) {
        file_write(stream, instance, sizeof(std_object_instance_t));
    }

    endcode = 0xFFFFFFFF;
    for(i = 0; i < 4; i++)
        file_write(stream, &endcode, sizeof(int32_t));

    list_for_each(&std->instrs, instr) {
        if (option_version == 0) {
            instr->size = (uint16_t)std_instr_param_size_by_type(instr->type);
            file_write(stream, instr, instr->size + sizeof(uint32_t) * 2);
        }
        else
            file_write(stream, instr, instr->size);
    }

    for(i = 0; i < 5; i++)
        file_write(stream, &endcode, sizeof(int32_t));

    fclose(stream);
}

static void
std_free(
         thstd_t* std)
{
    int is_mapped = std->map != NULL;

    std_entry_t *entry;
    std_object_t *quad;
    std_object_instance_t *instance;
    std_instr_t *instr;

    list_for_each(&std->entries, entry) {
        if (!is_mapped) {
            free(entry->header);
            list_for_each(&entry->quads, quad) {
                free(quad);
            }
        }
        list_free_nodes(&entry->quads);
        free(entry);
    }

    list_free_nodes(&std->entries);

    if (!is_mapped) {
        list_for_each(&std->instances, instance) {
            free(instance);
        }

        list_for_each(&std->instrs, instr) {
            free(instr);
        }
    }
    list_free_nodes(&std->instances);
    list_free_nodes(&std->instrs);

    if (is_mapped)
        file_munmap(std->map, std->map_size);
    else {
        free(std->header);
    }

    free(std);
}

static void
print_usage(void)
{
    printf("Usage: %s [-V] [-L] [-m STDMAP] [-c | -d VERSION] [INPUT [OUTPUT]]\n"
           "Options:\n", argv0);
    printf("  -V                    display version information and exit\n"
        "  -L                    dump jump labels (@loop_N) for jmp targets\n"
        "  -m STDMAP             use map file for translating instruction names\n"
           "  -c                    create STD file\n"
           "  -d                    dump STD file\n"
           "VERSION can be:\n"
           "  6, 7, 8, 9, 95, 10, 103 (for Uwabami Breakers), 11, 12, 125, 128, 13, 14, 143, 15, 16, 165, 17, 18, 185, 19, or 20\n"
           /* NEWHU: 20 */
           "Report bugs to <" PACKAGE_BUGREPORT ">.\n");
}

int
main(
     int argc,
     char* argv[])
{
    const char commands[] = "+:c:d:m:LV";
    int command = -1;

    FILE* in;
    FILE* out = stdout;

    thstd_t* std;

    argv0 = util_shortname(argv[0]);
    int opt;
    int ind=0;
    unsigned int version = 0;
    while(argv[util_optind]) {
        switch(opt = util_getopt(argc,argv,commands)) {
        case 'c':
        case 'd':
            if (command != -1) {
                fprintf(stderr,"%s: More than one mode specified\n",argv0);
                print_usage();
                exit(1);
            }
            command = opt;
            version = parse_version(util_optarg);
            break;
        case 'm':
            option_map_file = util_optarg;
            break;
        case 'L':
            option_label_jumps = 1;
            break;
        default:
            util_getopt_default(&ind,argv,opt,print_usage);
        }
    }
    argc = ind;
    argv[argc] = NULL;

    switch (version) {
    case 6:
    case 7:
    case 8:
    case 9:
    case 95:
        option_version = 0;
        break;
    case 10:
    case 103:
    case 11:
    case 12:
    case 125:
    case 128:
    case 13:
        option_version = 1;
        break;
    case 14:
    case 143:
    case 15:
    case 16:
    case 165:
    case 17:
    case 18:
    case 185:
    case 19:
    case 20:
    /* NEWHU: 20 */
        option_version = 2;
        break;
    default:
        if (command == 'c' || command == 'd') {
            if (version == 0)
                fprintf(stderr, "%s: version must be specified\n", argv0);
            else
                fprintf(stderr, "%s: version %u is unsupported\n", argv0, version);
            exit(1);
        }
    }

    switch (command) {
    case 'd':
        if (argc < 1 || argc > 2) {
            print_usage();
            exit(1);
        }

        current_input = argv[0];
        in = fopen(argv[0], "rb");
        if (!in) {
            fprintf(stderr, "%s: couldn't open %s for reading\n", argv0, current_input);
            exit(1);
        }

        if (argc > 1) {
            out = fopen(argv[1], "wb");
            if (!out) {
                fprintf(stderr, "%s: couldn't open %s for writing: %s\n",
                        argv0, argv[1], strerror(errno));
                fclose(in);
                exit(1);
            }
        }

        if (option_map_file)
            option_ins_names = stdmap_load_ins_names(option_map_file);

        std = std_read_file(in);
        fclose(in);
        std_dump(out, std);
        std_free(std);
        seqmap_free(option_ins_names);
        option_ins_names = NULL;
        fclose(out);
        exit(0);
    case 'c':
        if (argc != 2) {
            print_usage();
            exit(1);
        }

        if (option_map_file)
            option_ins_names = stdmap_load_ins_names(option_map_file);

        std = std_create(argv[0]);
        std_write(std, argv[1]);
        std_free(std);
        seqmap_free(option_ins_names);
        option_ins_names = NULL;
        exit(0);
        break;
    default:
        print_usage();
    }
}
