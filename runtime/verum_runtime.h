#ifndef VERUM_RUNTIME_H
#define VERUM_RUNTIME_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
	uint8_t *base;
	size_t cap;
	size_t offset;
} Arena;

static inline void verum_arena_init(Arena *a, void *buf, size_t cap) {
	a->base = (uint8_t *)buf;
	a->cap = cap;
	a->offset = 0;
}

static inline void *verum_arena_alloc(Arena *a, size_t elem_size, size_t count) {
	size_t aligned = (a->offset + 7u) & ~(size_t)7u;
	if (count > 0 && elem_size > SIZE_MAX / count) {
		fprintf(stderr, "verum: arena allocation size overflow\n");
		abort();
	}
	size_t total = elem_size * count;
	if (aligned > a->cap || total > a->cap - aligned) {
		fprintf(stderr, "verum: arena out of memory\n");
		abort();
	}
	void *ptr = a->base + aligned;
	a->offset = aligned + total;
	return ptr;
}

static inline void verum_arena_reset(Arena *a) {
	a->offset = 0;
}

typedef struct {
	int64_t *ptr;
	size_t len;
} Slice_i64;

typedef struct {
	size_t *ptr;
	size_t len;
} Slice_usize;

typedef struct {
	bool *ptr;
	size_t len;
} Slice_bool;

#endif /* VERUM_RUNTIME_H */
