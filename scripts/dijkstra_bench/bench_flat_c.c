/*
 * C11 benchmark harness for Muro-emitted examples/dijkstra_flat.muro vs a
 * hand-written binary-heap Dijkstra over CSR adjacency arrays.
 *
 * Compiled alongside the unmodified Muro-emitted dijkstra_flat.c using
 * -Dmuro__ALLOC=muro_bench_alloc (Muro's documented C arena hook).
 */

#define _POSIX_C_SOURCE 200809L

#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "dijkstra_flat.h"

#define INF_DIST UINT64_MAX
#define OOM_EXIT_CODE 42

/* Bounded bump arena for Muro's documented muro__ALLOC hook. */
static uint8_t *g_arena_buf = NULL;
static size_t g_arena_cap = 0;
static size_t g_arena_pos = 0;
static size_t g_arena_peak = 0;

void *muro_bench_alloc(size_t n) {
  size_t aligned = (n + 7u) & ~(size_t)7u;
  if (aligned < 8u) aligned = 8u;
  if (g_arena_pos > g_arena_cap || aligned > g_arena_cap - g_arena_pos) {
    fprintf(stderr, "OOM_ARENA: exceeded %zu MiB arena limit\n", g_arena_cap / (1024u * 1024u));
    exit(OOM_EXIT_CODE);
  }
  void *ptr = g_arena_buf + g_arena_pos;
  g_arena_pos += aligned;
  if (g_arena_pos > g_arena_peak) g_arena_peak = g_arena_pos;
  return ptr;
}

static double now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

static uint64_t g_rng_state = 0;

static uint64_t splitmix64_next(void) {
  g_rng_state += 0x9e3779b97f4a7c15ULL;
  uint64_t z = g_rng_state;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

static size_t rng_range(size_t upper) {
  return (size_t)(splitmix64_next() % (uint64_t)upper);
}

typedef struct {
  uint64_t u;
  uint64_t v;
  uint64_t w;
} RawEdge;

typedef struct {
  size_t n;
  size_t m;
  RawEdge *edges;
  size_t *offsets;
  uint32_t *adj_to;
  uint64_t *adj_w;
} Graph;

static void free_graph(Graph *g) {
  free(g->edges);
  free(g->offsets);
  free(g->adj_to);
  free(g->adj_w);
}

static int parse_dimacs(const char *path, Graph *g) {
  memset(g, 0, sizeof(*g));
  FILE *fp = fopen(path, "r");
  if (!fp) {
    fprintf(stderr, "failed to open graph file\n");
    return -1;
  }
  char line[512];
  size_t cap = 0;
  size_t *deg = NULL;

  while (fgets(line, sizeof(line), fp) != NULL) {
    if (line[0] == 'c' || line[0] == '\n' || line[0] == '\r') continue;
    if (line[0] == 'p') {
      char kind[32];
      unsigned long long n_in = 0, m_in = 0;
      if (sscanf(line, "p %31s %llu %llu", kind, &n_in, &m_in) != 3) {
        fclose(fp);
        free(deg);
        return -1;
      }
      g->n = (size_t)n_in;
      cap = (size_t)m_in;
      g->edges = (RawEdge *)malloc((cap > 0 ? cap : 1) * sizeof(RawEdge));
      deg = (size_t *)calloc(g->n + 1, sizeof(size_t));
      if (!g->edges || !deg) {
        fclose(fp);
        free(deg);
        return -1;
      }
    } else if (line[0] == 'a') {
      unsigned long long u = 0, v = 0, w = 0;
      if (sscanf(line, "a %llu %llu %llu", &u, &v, &w) != 3) {
        fclose(fp);
        free(deg);
        return -1;
      }
      if (u > g->n || v > g->n) {
        fclose(fp);
        free(deg);
        return -1;
      }
      if (g->m >= cap) {
        cap = cap ? cap * 2 : 16;
        g->edges = (RawEdge *)realloc(g->edges, cap * sizeof(RawEdge));
        if (!g->edges) {
          fclose(fp);
          free(deg);
          return -1;
        }
      }
      g->edges[g->m].u = (uint64_t)u;
      g->edges[g->m].v = (uint64_t)v;
      g->edges[g->m].w = (uint64_t)w;
      g->m++;
      deg[(size_t)u]++;
    }
  }
  fclose(fp);

  g->offsets = (size_t *)calloc(g->n + 2, sizeof(size_t));
  size_t *cursor = (size_t *)malloc((g->n + 2) * sizeof(size_t));
  g->adj_to = (uint32_t *)malloc((g->m > 0 ? g->m : 1) * sizeof(uint32_t));
  g->adj_w = (uint64_t *)malloc((g->m > 0 ? g->m : 1) * sizeof(uint64_t));
  if (!g->offsets || !cursor || !g->adj_to || !g->adj_w) {
    free(deg);
    free(cursor);
    return -1;
  }

  for (size_t i = 1; i <= g->n; i++) {
    g->offsets[i + 1] = g->offsets[i] + deg[i];
  }
  memcpy(cursor, g->offsets, (g->n + 2) * sizeof(size_t));
  for (size_t i = 0; i < g->m; i++) {
    size_t u = (size_t)g->edges[i].u;
    size_t pos = cursor[u]++;
    g->adj_to[pos] = (uint32_t)g->edges[i].v;
    g->adj_w[pos] = g->edges[i].w;
  }
  free(deg);
  free(cursor);
  return 0;
}

static int graph_has_edge(const Graph *g, size_t u, size_t v, uint64_t w) {
  if (u > g->n || v > g->n) return 0;
  size_t start = g->offsets[u];
  size_t end = g->offsets[u + 1];
  for (size_t idx = start; idx < end; idx++) {
    if ((size_t)g->adj_to[idx] == v && g->adj_w[idx] == w) return 1;
  }
  return 0;
}

/* Hand-written binary min-heap for baseline Dijkstra. */
typedef struct {
  uint64_t dist;
  uint32_t node;
} HeapItem;

typedef struct {
  HeapItem *data;
  size_t len;
  size_t cap;
} MinHeap;

static void heap_init(MinHeap *h, size_t cap) {
  h->data = (HeapItem *)malloc((cap > 0 ? cap : 16) * sizeof(HeapItem));
  h->len = 0;
  h->cap = cap > 0 ? cap : 16;
  assert(h->data != NULL);
}

static void heap_free(MinHeap *h) {
  free(h->data);
  h->data = NULL;
  h->len = 0;
  h->cap = 0;
}

static inline void heap_push(MinHeap *h, uint64_t dist, uint32_t node) {
  if (h->len == h->cap) {
    h->cap *= 2;
    h->data = (HeapItem *)realloc(h->data, h->cap * sizeof(HeapItem));
    assert(h->data != NULL);
  }
  size_t i = h->len++;
  while (i > 0) {
    size_t parent = (i - 1) >> 1;
    if (h->data[parent].dist <= dist) break;
    h->data[i] = h->data[parent];
    i = parent;
  }
  h->data[i].dist = dist;
  h->data[i].node = node;
}

static inline HeapItem heap_pop(MinHeap *h) {
  HeapItem top = h->data[0];
  HeapItem last = h->data[--h->len];
  size_t i = 0;
  for (;;) {
    size_t left = (i << 1) + 1;
    if (left >= h->len) break;
    size_t right = left + 1;
    size_t smallest = (right < h->len && h->data[right].dist < h->data[left].dist) ? right : left;
    if (last.dist <= h->data[smallest].dist) break;
    h->data[i] = h->data[smallest];
    i = smallest;
  }
  if (h->len > 0) {
    h->data[i] = last;
  }
  return top;
}

static void baseline_dijkstra_dist(const Graph *g, size_t src, uint64_t *dist, MinHeap *heap) {
  for (size_t i = 0; i <= g->n; i++) dist[i] = INF_DIST;
  heap->len = 0;
  dist[src] = 0;
  heap_push(heap, 0, (uint32_t)src);

  while (heap->len > 0) {
    HeapItem it = heap_pop(heap);
    if (it.dist > dist[it.node]) continue;
    size_t start = g->offsets[it.node];
    size_t end = g->offsets[it.node + 1];
    for (size_t idx = start; idx < end; idx++) {
      uint32_t v = g->adj_to[idx];
      uint64_t w = g->adj_w[idx];
      uint64_t nd = (it.dist > INF_DIST - w) ? INF_DIST : (it.dist + w);
      if (nd < dist[v]) {
        dist[v] = nd;
        heap_push(heap, nd, v);
      }
    }
  }
}

static void baseline_dijkstra_routes(
    const Graph *g,
    size_t src,
    uint64_t *dist,
    uint32_t *pred_node,
    uint64_t *pred_weight,
    MinHeap *heap) {
  for (size_t i = 0; i <= g->n; i++) {
    dist[i] = INF_DIST;
    pred_node[i] = UINT32_MAX;
    pred_weight[i] = 0;
  }
  heap->len = 0;
  dist[src] = 0;
  heap_push(heap, 0, (uint32_t)src);

  while (heap->len > 0) {
    HeapItem it = heap_pop(heap);
    if (it.dist > dist[it.node]) continue;
    size_t start = g->offsets[it.node];
    size_t end = g->offsets[it.node + 1];
    for (size_t idx = start; idx < end; idx++) {
      uint32_t v = g->adj_to[idx];
      uint64_t w = g->adj_w[idx];
      uint64_t nd = (it.dist > INF_DIST - w) ? INF_DIST : (it.dist + w);
      if (nd < dist[v]) {
        dist[v] = nd;
        pred_node[v] = it.node;
        pred_weight[v] = w;
        heap_push(heap, nd, v);
      }
    }
  }
}

static size_t baseline_reconstruct_route(
    size_t src,
    size_t dst,
    const uint64_t *dist,
    const uint32_t *pred_node,
    const uint64_t *pred_weight,
    RawEdge *buf,
    size_t buf_cap) {
  assert(dist[dst] != INF_DIST);
  size_t len = 0;
  size_t cur = dst;
  while (cur != src) {
    uint32_t p = pred_node[cur];
    assert(p != UINT32_MAX);
    assert(len < buf_cap);
    buf[len].u = (uint64_t)p;
    buf[len].v = (uint64_t)cur;
    buf[len].w = pred_weight[cur];
    len++;
    cur = (size_t)p;
  }
  for (size_t i = 0; i < len / 2; i++) {
    RawEdge tmp = buf[i];
    buf[i] = buf[len - 1 - i];
    buf[len - 1 - i] = tmp;
  }
  return len;
}

static void verify_route_edges(
    const Graph *g,
    size_t src,
    size_t dst,
    uint64_t want_dist,
    const RawEdge *buf,
    size_t len) {
  if (src == dst) {
    assert(len == 0);
  }
  size_t walk = src;
  uint64_t sum = 0;
  for (size_t i = 0; i < len; i++) {
    RawEdge e = buf[i];
    assert((size_t)e.u == walk);
    assert(graph_has_edge(g, (size_t)e.u, (size_t)e.v, e.w));
    walk = (size_t)e.v;
    if (e.w > UINT64_MAX - sum) {
      fprintf(stderr, "weight overflow\n");
      exit(1);
    }
    sum += e.w;
  }
  assert(walk == dst);
  assert(sum == want_dist);
}

static FlatResult muro_build_flat_buffers(const Graph *g) {
  size_t n_buf = g->n + 1;
  size_t m = g->m;
  uint64_t *off = (uint64_t *)calloc(n_buf + 1, sizeof(uint64_t));
  uint64_t *cur = (uint64_t *)calloc(n_buf + 1, sizeof(uint64_t));
  uint64_t *adj_to = (uint64_t *)calloc(m > 0 ? m : 1, sizeof(uint64_t));
  uint64_t *adj_w = (uint64_t *)calloc(m > 0 ? m : 1, sizeof(uint64_t));
  uint64_t *dist = (uint64_t *)calloc(n_buf, sizeof(uint64_t));
  uint8_t *st = (uint8_t *)calloc(n_buf, sizeof(uint8_t));
  uint64_t *pnode = (uint64_t *)calloc(n_buf, sizeof(uint64_t));
  uint64_t *pw = (uint64_t *)calloc(n_buf, sizeof(uint64_t));
  uint64_t *hd = (uint64_t *)calloc(m + 1, sizeof(uint64_t));
  uint64_t *hn = (uint64_t *)calloc(m + 1, sizeof(uint64_t));
  assert(off && cur && adj_to && adj_w && dist && st && pnode && pw && hd && hn);

  for (size_t i = 0; i < m; i++) {
    off[g->edges[i].u + 1]++;
  }
  for (size_t i = 0; i < n_buf; i++) {
    off[i + 1] += off[i];
  }
  memcpy(cur, off, (n_buf + 1) * sizeof(uint64_t));
  for (size_t i = 0; i < m; i++) {
    uint64_t pos = cur[g->edges[i].u]++;
    adj_to[pos] = g->edges[i].v;
    adj_w[pos] = g->edges[i].w;
  }
  free(cur);

  FlatResult r;
  r.muro__field_tag = muro__tag_FlatResult_flatResult;
  r.muro__as.flatResult.muro__f_0 = (muro__buf_u64){ .p = off, .n = (uint64_t)(n_buf + 1) };
  r.muro__as.flatResult.muro__f_1 = (muro__buf_u64){ .p = adj_to, .n = (uint64_t)m };
  r.muro__as.flatResult.muro__f_2 = (muro__buf_u64){ .p = adj_w, .n = (uint64_t)m };
  r.muro__as.flatResult.muro__f_3 = (muro__buf_u64){ .p = dist, .n = (uint64_t)n_buf };
  r.muro__as.flatResult.muro__f_4 = (muro__buf_u8){ .p = st, .n = (uint64_t)n_buf };
  r.muro__as.flatResult.muro__f_5 = (muro__buf_u64){ .p = pnode, .n = (uint64_t)n_buf };
  r.muro__as.flatResult.muro__f_6 = (muro__buf_u64){ .p = pw, .n = (uint64_t)n_buf };
  r.muro__as.flatResult.muro__f_7 = (muro__buf_u64){ .p = hd, .n = (uint64_t)(m + 1) };
  r.muro__as.flatResult.muro__f_8 = (muro__buf_u64){ .p = hn, .n = (uint64_t)(m + 1) };
  return r;
}

static void muro_free_flat_buffers(FlatResult r) {
  free(r.muro__as.flatResult.muro__f_0.p);
  free(r.muro__as.flatResult.muro__f_1.p);
  free(r.muro__as.flatResult.muro__f_2.p);
  free(r.muro__as.flatResult.muro__f_3.p);
  free(r.muro__as.flatResult.muro__f_4.p);
  free(r.muro__as.flatResult.muro__f_5.p);
  free(r.muro__as.flatResult.muro__f_6.p);
  free(r.muro__as.flatResult.muro__f_7.p);
  free(r.muro__as.flatResult.muro__f_8.p);
}

static FlatResult muro_run_csr(FlatResult st, size_t n_buf, size_t m, uint64_t src) {
  return dijkstraFlatCSR(
      (muro__nat)n_buf,
      (muro__nat)m,
      (muro__nat)src,
      st.muro__as.flatResult.muro__f_0,
      st.muro__as.flatResult.muro__f_1,
      st.muro__as.flatResult.muro__f_2,
      st.muro__as.flatResult.muro__f_3,
      st.muro__as.flatResult.muro__f_4,
      st.muro__as.flatResult.muro__f_5,
      st.muro__as.flatResult.muro__f_6,
      st.muro__as.flatResult.muro__f_7,
      st.muro__as.flatResult.muro__f_8);
}

static uint64_t fnv1a_mix(uint64_t h, uint64_t v) {
  for (int i = 0; i < 8; i++) {
    h ^= (v >> (8 * i)) & 0xffu;
    h *= 0x100000001b3ULL;
  }
  return h;
}

static int cmp_double(const void *a, const void *b) {
  double da = *(const double *)a;
  double db = *(const double *)b;
  if (da < db) return -1;
  if (da > db) return 1;
  return 0;
}

typedef struct {
  double *data;
  size_t len;
  size_t cap;
} DoubleVec;

static void dvec_init(DoubleVec *v) {
  v->cap = 64;
  v->len = 0;
  v->data = (double *)malloc(v->cap * sizeof(double));
  assert(v->data != NULL);
}

static void dvec_push(DoubleVec *v, double x) {
  if (v->len == v->cap) {
    v->cap *= 2;
    v->data = (double *)realloc(v->data, v->cap * sizeof(double));
    assert(v->data != NULL);
  }
  v->data[v->len++] = x;
}

static void dvec_stats(const DoubleVec *v, double *med, double *mn, double *mx) {
  if (v->len == 0) {
    *med = *mn = *mx = 0.0;
    return;
  }
  double *copy = (double *)malloc(v->len * sizeof(double));
  assert(copy != NULL);
  memcpy(copy, v->data, v->len * sizeof(double));
  qsort(copy, v->len, sizeof(double), cmp_double);
  *mn = copy[0];
  *mx = copy[v->len - 1];
  if (v->len % 2 == 1) {
    *med = copy[v->len / 2];
  } else {
    *med = 0.5 * (copy[v->len / 2 - 1] + copy[v->len / 2]);
  }
  free(copy);
}

int main(int argc, char **argv) {
  if (argc < 2) {
    fprintf(
        stderr,
        "usage: bench_flat_c <gr_path> [--seed N] [--sources S] [--targets T] [--repeats R] [--mode baseline|muro|both] [--arena-mb MB]\n");
    return 2;
  }
  const char *gr_path = argv[1];
  uint64_t seed = 20260514ULL;
  size_t num_sources = 20;
  size_t num_targets = 10;
  size_t repeats = 5;
  const char *mode = "both";
  size_t arena_mb = 64;

  for (int i = 2; i < argc; i++) {
    if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) {
      seed = strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--sources") == 0 && i + 1 < argc) {
      num_sources = (size_t)strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--targets") == 0 && i + 1 < argc) {
      num_targets = (size_t)strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--repeats") == 0 && i + 1 < argc) {
      repeats = (size_t)strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) {
      mode = argv[++i];
    } else if (strcmp(argv[i], "--arena-mb") == 0 && i + 1 < argc) {
      arena_mb = (size_t)strtoull(argv[++i], NULL, 10);
    } else {
      fprintf(stderr, "unknown option: %s\n", argv[i]);
      return 2;
    }
  }

  int run_baseline = (strcmp(mode, "baseline") == 0 || strcmp(mode, "both") == 0);
  int run_muro = (strcmp(mode, "muro") == 0 || strcmp(mode, "both") == 0);

  double t_parse = now_ms();
  Graph g;
  if (parse_dimacs(gr_path, &g) != 0) {
    fprintf(stderr, "DIMACS parse failed\n");
    return 1;
  }
  double parse_ms = now_ms() - t_parse;

  g_rng_state = seed;
  size_t actual_sources = num_sources < g.n ? num_sources : g.n;
  size_t *sources = (size_t *)malloc(actual_sources * sizeof(size_t));
  assert(sources != NULL);
  size_t scount = 0;
  while (scount < actual_sources) {
    size_t cand = rng_range(g.n) + 1;
    int dup = 0;
    for (size_t k = 0; k < scount; k++) {
      if (sources[k] == cand) {
        dup = 1;
        break;
      }
    }
    if (!dup) sources[scount++] = cand;
  }

  size_t *targets = (size_t *)malloc(actual_sources * num_targets * sizeof(size_t));
  assert(targets != NULL);
  for (size_t si = 0; si < actual_sources; si++) {
    size_t ti = 0;
    if (si == 0 && num_targets > 0) {
      targets[si * num_targets + ti] = sources[si];
      ti++;
    }
    for (; ti < num_targets; ti++) {
      targets[si * num_targets + ti] = rng_range(g.n) + 1;
    }
  }

  DoubleVec base_dist_times, base_routes_times, base_recon_times;
  DoubleVec muro_flat_times, muro_recon_times;
  dvec_init(&base_dist_times);
  dvec_init(&base_routes_times);
  dvec_init(&base_recon_times);
  dvec_init(&muro_flat_times);
  dvec_init(&muro_recon_times);

  uint64_t *ref_pair_dists = (uint64_t *)malloc(actual_sources * num_targets * sizeof(uint64_t));
  assert(ref_pair_dists != NULL);

  size_t pairs_checked = 0;
  size_t reachable_pairs = 0;
  size_t unreachable_pairs = 0;
  size_t base_routes_verified = 0;
  size_t base_total_hops = 0;
  uint64_t dist_checksum = 0xcbf29ce484222325ULL;

  if (run_baseline) {
    uint64_t *dist = (uint64_t *)malloc((g.n + 1) * sizeof(uint64_t));
    uint64_t *dist2 = (uint64_t *)malloc((g.n + 1) * sizeof(uint64_t));
    uint32_t *pred_node = (uint32_t *)malloc((g.n + 1) * sizeof(uint32_t));
    uint64_t *pred_weight = (uint64_t *)malloc((g.n + 1) * sizeof(uint64_t));
    RawEdge *route_buf = (RawEdge *)malloc((g.n + 1) * sizeof(RawEdge));
    assert(dist && dist2 && pred_node && pred_weight && route_buf);

    MinHeap heap;
    heap_init(&heap, g.m > 64 ? g.m : 64);

    if (actual_sources > 0) {
      baseline_dijkstra_dist(&g, sources[0], dist, &heap);
    }
    for (size_t si = 0; si < actual_sources; si++) {
      size_t s = sources[si];
      for (size_t rep = 0; rep < repeats; rep++) {
        double t0 = now_ms();
        baseline_dijkstra_dist(&g, s, dist, &heap);
        double dt = now_ms() - t0;
        dvec_push(&base_dist_times, dt);
      }
      for (size_t rep = 0; rep < repeats; rep++) {
        double t0 = now_ms();
        baseline_dijkstra_routes(&g, s, dist2, pred_node, pred_weight, &heap);
        double dt = now_ms() - t0;
        dvec_push(&base_routes_times, dt);
        if (rep == 0) {
          for (size_t ti = 0; ti < num_targets; ti++) {
            size_t t = targets[si * num_targets + ti];
            assert(dist2[t] == dist[t]);
            ref_pair_dists[si * num_targets + ti] = dist2[t];
            dist_checksum = fnv1a_mix(dist_checksum, (uint64_t)s);
            dist_checksum = fnv1a_mix(dist_checksum, (uint64_t)t);
            dist_checksum = fnv1a_mix(dist_checksum, dist2[t]);
            pairs_checked++;
            if (dist2[t] == INF_DIST) {
              unreachable_pairs++;
              dvec_push(&base_recon_times, 0.0);
            } else {
              reachable_pairs++;
              double tr = now_ms();
              size_t hops = baseline_reconstruct_route(
                  s, t, dist2, pred_node, pred_weight, route_buf, g.n + 1);
              double dtr = now_ms() - tr;
              dvec_push(&base_recon_times, dtr);
              verify_route_edges(&g, s, t, dist2[t], route_buf, hops);
              base_routes_verified++;
              base_total_hops += hops;
            }
          }
        }
      }
    }

    heap_free(&heap);
    free(dist);
    free(dist2);
    free(pred_node);
    free(pred_weight);
    free(route_buf);
  }

  double muro_convert_ms = 0.0;
  size_t muro_pairs_matched = 0;
  size_t muro_routes_verified = 0;
  size_t muro_total_hops = 0;
  size_t muro_peak_arena_bytes = 0;
  size_t muro_search_arena_bytes = 0;
  uint64_t muro_dist_checksum = 0xcbf29ce484222325ULL;

  if (run_muro) {
    g_arena_cap = arena_mb * 1024u * 1024u;
    g_arena_buf = (uint8_t *)malloc(g_arena_cap);
    assert(g_arena_buf != NULL);
    g_arena_pos = 0;
    g_arena_peak = 0;

    size_t n_buf = g.n + 1;
    size_t m = g.m;

    double tc = now_ms();
    FlatResult flat_st = muro_build_flat_buffers(&g);
    muro_convert_ms = now_ms() - tc;

    /* Warmup run on first source. */
    if (actual_sources > 0) {
      flat_st = muro_run_csr(flat_st, n_buf, m, (uint64_t)sources[0]);
    }
    muro_search_arena_bytes = g_arena_peak;

    for (size_t si = 0; si < actual_sources; si++) {
      size_t s = sources[si];
      for (size_t rep = 0; rep < repeats; rep++) {
        size_t before = g_arena_pos;
        double t0 = now_ms();
        flat_st = muro_run_csr(flat_st, n_buf, m, (uint64_t)s);
        double dt = now_ms() - t0;
        dvec_push(&muro_flat_times, dt);
        assert(g_arena_pos == before);

        if (rep == 0) {
          for (size_t ti = 0; ti < num_targets; ti++) {
            size_t t = targets[si * num_targets + ti];
            g_arena_pos = 0;

            FlatDistOut *dout = flatDistOf((muro__nat)t, flat_st);
            Maybe *got_m = dout->muro__as.flatDistOut.muro__f_0;
            flat_st = dout->muro__as.flatDistOut.muro__f_1;
            int got_reach = (got_m->muro__field_tag == muro__tag_Maybe_just);
            uint64_t got_d = got_reach ? (uint64_t)got_m->muro__as.just.muro__f_0 : INF_DIST;

            double tr = now_ms();
            FlatRouteOut *rout = flatRouteOf((muro__nat)n_buf, (muro__nat)s, (muro__nat)t, flat_st);
            double dtr = now_ms() - tr;
            dvec_push(&muro_recon_times, dtr);
            RouteResult *res = rout->muro__as.flatRouteOut.muro__f_0;
            flat_st = rout->muro__as.flatRouteOut.muro__f_1;

            muro_dist_checksum = fnv1a_mix(muro_dist_checksum, (uint64_t)s);
            muro_dist_checksum = fnv1a_mix(muro_dist_checksum, (uint64_t)t);
            muro_dist_checksum = fnv1a_mix(muro_dist_checksum, got_d);

            if (run_baseline) {
              uint64_t want = ref_pair_dists[si * num_targets + ti];
              assert(got_d == want);
            } else {
              pairs_checked++;
              if (!got_reach) {
                unreachable_pairs++;
              } else {
                reachable_pairs++;
              }
            }

            if (!got_reach) {
              assert(res->muro__field_tag == muro__tag_RouteResult_noRoute);
              muro_pairs_matched++;
            } else {
              assert(res->muro__field_tag == muro__tag_RouteResult_routeFound);
              uint64_t rd = (uint64_t)res->muro__as.routeFound.muro__f_0;
              List *p = res->muro__as.routeFound.muro__f_1;
              assert(rd == got_d);
              assert((uint64_t)pathWeight(p) == got_d);

              size_t cur = s;
              uint64_t sum = 0;
              size_t hops = 0;
              while (p->muro__field_tag == muro__tag_List_cons) {
                Edge *e = (Edge *)(uintptr_t)p->muro__as.cons.muro__f_0;
                size_t a = (size_t)edgeFrom(e);
                size_t b = (size_t)edgeTo(e);
                uint64_t w = (uint64_t)edgeWeight(e);
                assert(a == cur);
                assert(graph_has_edge(&g, a, b, w));
                cur = b;
                if (w > UINT64_MAX - sum) {
                  fprintf(stderr, "weight overflow\n");
                  exit(1);
                }
                sum += w;
                hops++;
                p = p->muro__as.cons.muro__f_1;
              }
              if (s == t) assert(hops == 0);
              assert(cur == t);
              assert(sum == got_d);
              muro_pairs_matched++;
              muro_routes_verified++;
              muro_total_hops += hops;
            }
            g_arena_pos = 0;
          }
        }
      }
    }

    muro_peak_arena_bytes = g_arena_peak;
    muro_free_flat_buffers(flat_st);
    free(g_arena_buf);

    if (!run_baseline) {
      dist_checksum = muro_dist_checksum;
    } else {
      assert(dist_checksum == muro_dist_checksum);
    }
  }

  double bd_med, bd_min, bd_max;
  double br_med, br_min, br_max;
  double bq_med, bq_min, bq_max;
  double mf_med, mf_min, mf_max;
  double mq_med, mq_min, mq_max;
  dvec_stats(&base_dist_times, &bd_med, &bd_min, &bd_max);
  dvec_stats(&base_routes_times, &br_med, &br_min, &br_max);
  dvec_stats(&base_recon_times, &bq_med, &bq_min, &bq_max);
  dvec_stats(&muro_flat_times, &mf_med, &mf_min, &mf_max);
  dvec_stats(&muro_recon_times, &mq_med, &mq_min, &mq_max);

  printf(
      "{\"lang\":\"c\",\"variant\":\"flat\",\"mode\":\"%s\",\"nodes\":%zu,\"arcs\":%zu,\"seed\":%" PRIu64 ","
      "\"sources\":%zu,\"targets_per_source\":%zu,\"repeats\":%zu,"
      "\"parse_ms\":%.4f,\"muro_convert_ms\":%.4f,"
      "\"pairs_checked\":%zu,\"reachable_pairs\":%zu,\"unreachable_pairs\":%zu,"
      "\"dist_checksum\":\"%016" PRIx64 "\","
      "\"baseline_dist_ms\":{\"median\":%.4f,\"min\":%.4f,\"max\":%.4f,\"samples\":%zu},"
      "\"baseline_routes_ms\":{\"median\":%.4f,\"min\":%.4f,\"max\":%.4f,\"samples\":%zu},"
      "\"baseline_route_query_ms\":{\"median\":%.6f,\"min\":%.6f,\"max\":%.6f,\"samples\":%zu},"
      "\"baseline_routes_verified\":%zu,\"baseline_total_hops\":%zu,"
      "\"muro_flat_ms\":{\"median\":%.4f,\"min\":%.4f,\"max\":%.4f,\"samples\":%zu},"
      "\"muro_route_query_ms\":{\"median\":%.6f,\"min\":%.6f,\"max\":%.6f,\"samples\":%zu},"
      "\"muro_pairs_matched\":%zu,\"muro_routes_verified\":%zu,\"muro_total_hops\":%zu,"
      "\"muro_search_arena_bytes\":%zu,\"muro_peak_arena_bytes\":%zu}\n",
      mode, g.n, g.m, seed, actual_sources, num_targets, repeats,
      parse_ms, muro_convert_ms,
      pairs_checked, reachable_pairs, unreachable_pairs, dist_checksum,
      bd_med, bd_min, bd_max, base_dist_times.len,
      br_med, br_min, br_max, base_routes_times.len,
      bq_med, bq_min, bq_max, base_recon_times.len,
      base_routes_verified, base_total_hops,
      mf_med, mf_min, mf_max, muro_flat_times.len,
      mq_med, mq_min, mq_max, muro_recon_times.len,
      muro_pairs_matched, muro_routes_verified, muro_total_hops,
      muro_search_arena_bytes, muro_peak_arena_bytes);

  free(ref_pair_dists);
  free(sources);
  free(targets);
  free(base_dist_times.data);
  free(base_routes_times.data);
  free(base_recon_times.data);
  free(muro_flat_times.data);
  free(muro_recon_times.data);
  free_graph(&g);
  return 0;
}
