/* Independent Q55 arithmetic verifier for ordinary and multi-bridge fans. */
typedef unsigned char Byte;
typedef unsigned int Mask;
typedef unsigned long long U64;
typedef long long S64;
typedef unsigned __int128 WideU;
typedef __int128 Wide;
#ifdef _WIN32
#define API __declspec(dllexport)
int entry(void *image, Mask reason, void *reserved) {
    (void)image;
    (void)reason;
    (void)reserved;
    return 1;
}
#else
#define API __attribute__((visibility("default")))
#endif

enum { SLOTS = 7, MAX_POINTS = 1536, MAX_RUNS = 64, BASIS = 5,
       BASE_VARIABLES = 18, ALL_VARIABLES = 22, FRAC = 55, SCALE = 1024 };
static const S64 unit = (S64)1 << FRAC;

typedef struct { S64 x, y; } Vec;
typedef struct { S64 x, y, hx, hy, c, s, d, e; } Place;
_Static_assert(sizeof(S64) == 8 && sizeof(Vec) == 16 && sizeof(Place) == 64,
               "expected x86-64 verifier ABI");
typedef struct {
    unsigned count;
    Vec vertex[MAX_POINTS];
    S64 fan[MAX_POINTS + 1], cap[MAX_POINTS + 1];
} Shape;
typedef struct { Vec term[BASIS], middle; unsigned stamp; } Point;
typedef struct {
    Place place;
    unsigned stamp, valid;
    Point vertex[MAX_POINTS];
} PoseCache;
typedef struct { Point *begin, *end; unsigned slot; } Run;
typedef struct { S64 term[BASIS][BASIS]; Wide lower; } Edge;
typedef struct {
    Wide offset, unary[ALL_VARIABLES], pair[ALL_VARIABLES][ALL_VARIABLES];
} Form;

static Shape shapes[SLOTS];
static PoseCache cache[SLOTS];
static Run runs[MAX_RUNS];
static Form area;
static Wide influence[ALL_VARIABLES];
static Mask edges[ALL_VARIABLES];

static Wide absolute(Wide x) { return x < 0 ? -x : x; }
static Wide cross(Vec a, Vec b) { return (Wide)a.x * b.y - (Wide)a.y * b.x; }

static S64 grid(Wide x) {
    /* Floor without depending on a signed right shift. */
    if (x >= 0) return (S64)((WideU)x >> FRAC);
    return -(S64)(((WideU)(-x) + (U64)unit - 1) >> FRAC);
}

static Vec difference(Vec a, Vec b) {
    return (Vec){a.x - b.x, a.y - b.y};
}

static WideU square_sum(Vec v) {
    return (WideU)((Wide)v.x * v.x) + (WideU)((Wide)v.y * v.y);
}

static int lower_half(Vec a) {
    return a.y < 0 || (a.y == 0 && a.x < 0);
}

static int wraps(Vec a, Vec b) {
    int left = lower_half(a), right = lower_half(b);
    if (left != right) return left;
    return cross(a, b) < 0;
}

static void forget(unsigned slot) {
    if (++cache[slot].stamp == 0) {
        for (unsigned j = 0; j < MAX_POINTS; ++j) cache[slot].vertex[j].stamp = 0;
        cache[slot].stamp = 1;
    }
}

static U64 chord_floor(WideU square) {
    U64 root = 0;
    /* The admitted chord length is below 2^50 grid units. */
    for (U64 bit = (U64)1 << 49; bit; bit >>= 1) {
        U64 candidate = root | bit;
        if ((WideU)candidate * candidate <= square) root = candidate;
    }
    return root;
}

static WideU cube_over_unit_squared(U64 x) {
    WideU square = (WideU)x * x;
    WideU high = (square >> 64) * x + (((WideU)(U64)square * x) >> 64);
    return high >> (2 * FRAC - 64);
}

API int put(int slot, int count, const Vec *points, const S64 *bonuses) {
    if (slot < 0 || slot >= SLOTS) return -1;
    Shape *shape = &shapes[slot];
    if (points && bonuses && count > 1 && (unsigned)count == shape->count) {
        /* Repeated T/U binding often supplies the same six source shapes. */
        int j = 0;
        for (; j < count; ++j) {
            if (points[j].x != shape->vertex[j].x || points[j].y != shape->vertex[j].y ||
                bonuses[j] != shape->cap[j + 1] - shape->cap[j]) break;
        }
        if (j == count) return 1;
    }
    shape->count = 0;
    forget((unsigned)slot);
    if (!points || !bonuses || count < 2 || count > MAX_POINTS) return -1;

    const WideU unit_squared = (WideU)unit * unit;
    const WideU maximum_norm = slot == 0 ? unit_squared / 4
                                          : unit_squared * 58 * 58 / 10000;
    for (int j = 0; j < count; ++j) {
        Vec p = points[j];
        if (p.x <= -unit || p.x >= unit || p.y <= -unit || p.y >= unit ||
            square_sum(p) > maximum_norm)
            return -2;
        shape->vertex[j] = p;
    }

    unsigned winding = 0;
    shape->fan[0] = shape->cap[0] = 0;
    for (int j = 0; j < count; ++j) {
        Vec a = shape->vertex[j], b = shape->vertex[j + 1 == count ? 0 : j + 1];
        WideU length_squared = square_sum(difference(b, a));
        S64 twice_triangle = grid(cross(a, b));
        S64 bonus = bonuses[j];
        if (twice_triangle <= 0 || twice_triangle >= unit / 20 ||
            length_squared <= unit_squared / 100000000 ||
            length_squared * 1600 >= unit_squared ||
            (WideU)twice_triangle * twice_triangle * 1000000 <= length_squared * 422 * 422 ||
            bonus < 0 || bonus >= unit / 1000)
            return -3;
        if (bonus && ((WideU)bonus * (slot == 0 ? 3 : 6) >
                       cube_over_unit_squared(chord_floor(length_squared))))
            return -3;
        winding += (unsigned)wraps(a, b);
        shape->cap[j + 1] = shape->cap[j] + bonus;
        shape->fan[j + 1] = shape->fan[j] + twice_triangle + bonus;
        if (shape->fan[j + 1] >= 3 * unit) return -3;
    }
    if (winding != 1) return -3;
    shape->count = (unsigned)count;
    return 1;
}

static int same_place(Place a, Place b) {
    return a.x == b.x && a.y == b.y && a.hx == b.hx && a.hy == b.hy &&
           a.c == b.c && a.s == b.s && a.d == b.d && a.e == b.e;
}

static int update_place(unsigned slot, Place p, Mask *checked) {
    Mask bit = 1u << slot;
    if (*checked & bit) return 1;
    if (!shapes[slot].count) return 0;
    if (cache[slot].valid && same_place(cache[slot].place, p)) {
        *checked |= bit;
        return 1;
    }
    if (p.x <= -unit || p.x >= unit || p.y <= -unit || p.y >= unit ||
        p.hx < 0 || p.hx >= unit || p.hy < 0 || p.hy >= unit ||
        (absolute(p.x) + p.hx) * 1000 >= (Wide)201 * unit ||
        (absolute(p.y) + p.hy) * 1000 >= (Wide)201 * unit ||
        p.c < -unit - 1 || p.c > unit + 1 || p.s < -unit - 1 || p.s > unit + 1 ||
        p.d < 0 || p.d > unit || p.e < 0 || p.e > unit ||
        absolute((Wide)p.c * p.c + (Wide)p.s * p.s - (Wide)unit * unit) > (Wide)8 * unit ||
        (slot < 2 && (p.c != unit || p.s || p.d || p.e)) ||
        (slot == 0 && (p.x || p.y || p.hx || p.hy)))
        return 0;
    forget(slot);
    cache[slot].place = p;
    cache[slot].valid = 1;
    *checked |= bit;
    return 1;
}

static Point *point_at(unsigned slot, unsigned index) {
    PoseCache *store = &cache[slot];
    Point *point = &store->vertex[index];
    if (point->stamp == store->stamp) return point;

    Place p = store->place;
    Vec v = shapes[slot].vertex[index];
    Vec rotated = {grid((Wide)p.c * v.x - (Wide)p.s * v.y),
                   grid((Wide)p.s * v.x + (Wide)p.c * v.y)};
    Vec cosine = {grid((Wide)p.d * rotated.x), grid((Wide)p.d * rotated.y)};
    point->middle = (Vec){p.x + rotated.x, p.y + rotated.y};
    point->term[0] = difference(point->middle, cosine);
    point->term[1] = (Vec){p.hx, 0};
    point->term[2] = (Vec){0, p.hy};
    point->term[3] = cosine;
    point->term[4] = (Vec){grid(-(Wide)p.e * rotated.y), grid((Wide)p.e * rotated.x)};
    point->stamp = store->stamp;
    return point;
}

static unsigned load16(const Byte *p) { return (unsigned)p[0] | ((unsigned)p[1] << 8); }
static U64 load32(const Byte *p) { return (U64)load16(p) | ((U64)load16(p + 2) << 16); }
static unsigned dimensions(unsigned slot) { return slot == 0 ? 1u : slot == 1 ? 3u : 5u; }
static unsigned variable(unsigned slot, unsigned axis) {
    /* The disk has no variables and slot 1 has translation only. */
    return slot == 1 ? axis - 1 : 4 * slot + axis - 7;
}

static Wide *pair_slot(unsigned i, unsigned j) {
    return i > j ? &area.pair[i][j] : &area.pair[j][i];
}

static void add_term(int i, int j, Wide term) {
    if (i >= 0 && j >= 0) *pair_slot((unsigned)i, (unsigned)j) += term;
    else if (i >= 0) area.unary[i] += term;
    else if (j >= 0) area.unary[j] += term;
    else area.offset += term;
}

static S64 circular_interval(const S64 *p, unsigned n, unsigned begin, unsigned end) {
    return p[end] - p[begin] + (end < begin ? p[n] : 0);
}

static void translate_run(unsigned slot, Point *a, Point *b, U64 weight) {
    Place pose = cache[slot].place;
    Vec offset[3] = {{pose.x, pose.y}, {pose.hx, 0}, {0, pose.hy}};
    const unsigned rotation[] = {0, 3, 4};
    unsigned terms = slot == 1 ? 1 : 3;
    for (unsigned axis = 0; axis < terms; ++axis) {
        unsigned j = rotation[axis];
        Vec delta = difference(b->term[j], a->term[j]);
        for (unsigned k = 0; k != 3; ++k) {
            int i = k ? (int)variable(slot, k) : -1;
            int angle = j ? (int)variable(slot, j) : -1;
            add_term(i, angle, (Wide)weight * grid(cross(offset[k], delta)));
        }
    }
}

static void measure(Edge *edge, Point *a, unsigned from, Point *b, unsigned to) {
    edge->lower = -256;
    for (unsigned j = 0; j < dimensions(from); ++j) {
        for (unsigned k = 0; k < dimensions(to); ++k) {
            S64 t = grid(cross(a->term[j], b->term[k]));
            edge->term[j][k] = t;
            edge->lower += (j || k) ? -absolute(t) : t;
        }
    }
}

static void charge(const Edge *edge, unsigned from, unsigned to, S64 weight, unsigned ratio) {
    for (unsigned j = 0; j < dimensions(from); ++j) {
        for (unsigned k = 0; k < dimensions(to); ++k) {
            S64 t = edge->term[j][k];
            if (ratio != SCALE) t = (S64)(((Wide)t * SCALE) / ratio);
            int i = j ? (int)variable(from, j) : -1;
            int l = k ? (int)variable(to, k) : -1;
            add_term(i, l, (Wide)weight * t);
        }
    }
}

static S64 clipping(Wide lower, Wide width) {
    if (lower > 0) return 0;
    const Wide limit = 4096 * SCALE;
    Wide scaled = -lower * SCALE;
    if (scaled >= (limit - 1) * width) return (S64)limit;
    return 1 + (S64)(scaled / width);
}

static int add_column(const Byte *data, unsigned count, unsigned insertions, U64 weight,
                      const Place *poses, Mask *checked, Wide *caps) {
    unsigned winding = 0;
    area.offset -= (Wide)weight * 256 * count;
    for (unsigned j = 0; j < count; ++j) {
        unsigned tag = load16(data + 4 * j);
        unsigned slot = tag >> 11, begin = tag & 2047, end = load16(data + 4 * j + 2);
        if (slot >= 6 || !update_place(slot, poses[slot], checked)) return -4;
        const Shape *shape = &shapes[slot];
        if (begin >= shape->count || end >= shape->count) return -4;
        Point *a = point_at(slot, begin), *b = point_at(slot, end);
        runs[j] = (Run){a, b, slot};
        if (begin == end) continue;
        winding += (unsigned)wraps(a->middle, b->middle);
        area.offset += (Wide)weight * circular_interval(shape->fan, shape->count, begin, end);
        *caps += (Wide)weight * circular_interval(shape->cap, shape->count, begin, end);
        if (slot) translate_run(slot, a, b, weight);
    }

    const Byte *ins = data + 4 * count;
    unsigned inserted = 0;
    for (unsigned j = 0; j < count; ++j) {
        Run a = runs[j], b = runs[j + 1 == count ? 0 : j + 1];
        Edge original;
        if (a.slot == b.slot) return -4;
        measure(&original, a.end, a.slot, b.begin, b.slot);
        if (original.lower <= 0) return 0;
        winding += (unsigned)wraps(a.end->middle, b.begin->middle);
        charge(&original, a.slot, b.slot, (S64)weight, SCALE);
        if (inserted == insertions || ins[3 * inserted] != j) continue;

        unsigned index = load16(ins + 3 * inserted + 1);
        if (!update_place(6, poses[6], checked) || index >= shapes[6].count) return -5;
        Point *y = point_at(6, index);
        Edge incoming, outgoing;
        measure(&incoming, a.end, a.slot, y, 6);
        measure(&outgoing, y, 6, b.begin, b.slot);
        S64 ratio = SCALE + clipping(incoming.lower, original.lower)
                          + clipping(outgoing.lower, original.lower);
        if (ratio > 4096 * SCALE) return 0;
        charge(&incoming, a.slot, 6, (S64)weight, (unsigned)ratio);
        charge(&outgoing, 6, b.slot, (S64)weight, (unsigned)ratio);
        charge(&original, a.slot, b.slot, -(S64)weight, (unsigned)ratio);
        area.offset -= (Wide)weight * 1024;
        ++inserted;
    }
    if (inserted != insertions) return -5;
    return winding == 1;
}

static unsigned first_bit(Mask x) { return (unsigned)__builtin_ctz(x); }

/* Return the exact minimum if below stop; otherwise return a lower bound >= stop. */
static Wide minimum(Mask free, Wide offset, Wide pair_mass, Wide stop) {
    if (!free) return offset;
    Wide lower = offset - pair_mass;
    unsigned forced = ALL_VARIABLES, branch = ALL_VARIABLES;
    Wide best_forced = -1, best_conflict = -1;
    for (Mask m = free; m; m &= m - 1) {
        unsigned j = first_bit(m);
        Wide a = absolute(area.unary[j]);
        lower -= a;
        Wide conflict = influence[j] - a;
        if (conflict <= 0) {
            if (influence[j] > best_forced) {
                best_forced = influence[j];
                forced = j;
            }
        } else if (conflict > best_conflict) {
            best_conflict = conflict;
            branch = j;
        }
    }
    if (lower >= stop) return lower;
    unsigned j = forced != ALL_VARIABLES ? forced : branch;
    Mask rest = free ^ (1u << j);
    Mask incident = edges[j] & rest;
    Wide shift = absolute(area.unary[j]);
    int sign = area.unary[j] > 0 ? -1 : 1;
    Wide rest_mass = pair_mass - influence[j];
    for (Mask m = incident; m; m &= m - 1) {
        unsigned k = first_bit(m);
        Wide q = *pair_slot(j, k);
        area.unary[k] += sign == 1 ? q : -q;
        influence[k] -= absolute(q);
    }
    Wide result = minimum(rest, offset - shift, rest_mass, stop);
    if (forced == ALL_VARIABLES) {
        for (Mask m = incident; m; m &= m - 1) {
            unsigned k = first_bit(m);
            Wide q = *pair_slot(j, k);
            area.unary[k] += sign == 1 ? -2 * q : 2 * q;
        }
        Wide other = minimum(rest, offset + shift, rest_mass, result < stop ? result : stop);
        if (other < result) result = other;
        sign = -sign;
    }
    for (Mask m = incident; m; m &= m - 1) {
        unsigned k = first_bit(m);
        Wide q = *pair_slot(j, k);
        area.unary[k] -= sign == 1 ? q : -q;
        influence[k] += absolute(q);
    }
    return result;
}

static Wide evaluate(unsigned dimensions_used, Wide stop) {
    Mask active = 0;
    Wide pair_mass = 0;
    for (unsigned i = 0; i < dimensions_used; ++i) {
        influence[i] = 0;
        edges[i] = 0;
    }
    for (unsigned i = 0; i < dimensions_used; ++i) {
        if (area.unary[i]) active |= 1u << i;
        for (unsigned j = 0; j < i; ++j) {
            Wide q = area.pair[i][j];
            if (!q) continue;
            edges[i] |= 1u << j;
            edges[j] |= 1u << i;
            active |= (1u << i) | (1u << j);
            Wide magnitude = absolute(q);
            pair_mass += magnitude;
            influence[i] += magnitude;
            influence[j] += magnitude;
        }
    }
    return minimum(active, area.offset, pair_mass, stop);
}

static int verify(const Byte *data, int size, const Place *poses, S64 goal, S64 *out, int multi) {
    if (!data || !poses || !out || size < 1 || size > (multi ? 45000 : 16800)) return -1;
    int columns = (int)data[0] - (multi ? 0 : 32);
    if (columns < 1 || columns > (multi ? 96 : 64)) return -1;
    unsigned dimensions_used = multi ? ALL_VARIABLES : BASE_VARIABLES;
    area.offset = 0;
    for (unsigned j = 0; j < dimensions_used; ++j) {
        area.unary[j] = 0;
        for (unsigned k = 0; k < j; ++k) area.pair[j][k] = 0;
    }
    U64 total = 0;
    Wide caps = 0;
    Mask checked = 0;
    int at = 1;
    for (int j = 0; j < columns; ++j) {
        unsigned m, n = 0;
        U64 weight;
        if (multi) {
            if (size - at < 6) return -1;
            weight = load32(data + at);
            m = data[at + 4];
            n = data[at + 5];
            at += 6;
        } else {
            if (size - at < (columns == 1 ? 1 : 5)) return -1;
            m = data[at++];
            weight = columns == 1 ? 1 : load32(data + at);
            if (columns != 1) at += 4;
        }
        unsigned used = 4 * m + 3 * n;
        if (!weight || m < 2 || m > MAX_RUNS || n > m || used > (unsigned)(size - at))
            return -1;
        /* Reject repeated and out-of-order bridge IDs before reading any point. */
        int previous = -1;
        for (unsigned k = 0; k < n; ++k) {
            int edge = data[at + 4 * m + 3 * k];
            if (edge <= previous || edge >= (int)m) return -5;
            previous = edge;
        }
        int result = add_column(data + at, m, n, weight, poses, &checked, &caps);
        if (result != 1) return result;
        at += (int)used;
        total += weight;
    }
    if (at != size) return -1;
    Wide minimum_bound = evaluate(dimensions_used, ((Wide)goal + 1) * total);
    WideU result = minimum_bound <= 0 ? 0 : (WideU)minimum_bound / total;
    if (result > ((U64)1 << 63) - 1) return -6;
    out[0] = (S64)result;
    if (!multi) out[1] = (S64)((WideU)caps / total);
    return 1;
}

API int calc(const Byte *data, int size, const Place *poses, S64 goal, S64 *out) {
    return verify(data, size, poses, goal, out, 0);
}

API int augmented(const Byte *data, int size, const Place *poses, S64 goal, S64 *out) {
    return verify(data, size, poses, goal, out, 1);
}
