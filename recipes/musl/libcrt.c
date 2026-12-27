typedef __UINT32_TYPE__ uint32_t;
typedef __INT32_TYPE__ int32_t;
typedef __UINT64_TYPE__ uint64_t;
typedef __INT64_TYPE__ int64_t;
typedef __UINTPTR_TYPE__ uintptr_t;

#define UINT32_MAX __UINT32_MAX__
#define INT32_MAX __INT32_MAX__
#define INT32_MIN (-INT32_MAX - 1)
#define UINT64_MAX __UINT64_MAX__
#define INT64_MAX __INT64_MAX__
#define INT64_MIN (-INT64_MAX - 1)

#if defined(__aarch64__)
typedef long double f128;
#elif defined(__x86_64__)
typedef __float128 f128;
#else
#error "unsupported architecture: only x86_64 and aarch64 are supported"
#endif

typedef unsigned __int128 u128;
typedef __int128 i128;

static inline u128 f128_to_u128(f128 x) {
  union {
    f128 f;
    u128 u;
  } v = {.f = x};
  return v.u;
}
static inline f128 u128_to_f128(u128 x) {
  union {
    u128 u;
    f128 f;
  } v = {.u = x};
  return v.f;
}
static inline uint64_t f64_to_u64(double x) {
  union {
    double f;
    uint64_t u;
  } v = {.f = x};
  return v.u;
}
static inline double u64_to_f64(uint64_t x) {
  union {
    uint64_t u;
    double f;
  } v = {.u = x};
  return v.f;
}
static inline uint32_t f32_to_u32(float x) {
  union {
    float f;
    uint32_t u;
  } v = {.f = x};
  return v.u;
}
static inline float u32_to_f32(uint32_t x) {
  union {
    uint32_t u;
    float f;
  } v = {.u = x};
  return v.f;
}

#define F128_SIGN ((u128)1 << 127)
#define F128_EXP_MASK ((u128)0x7fff << 112)
#define F128_IMP ((u128)1 << 112)
#define F128_FRAC_MASK (F128_IMP - 1)
#define F128_BIAS 16383
#define F128_QNAN (F128_EXP_MASK | ((u128)1 << 111))

static inline int clz128(u128 x) {
  uint64_t hi = (uint64_t)(x >> 64);
  if (hi)
    return __builtin_clzll(hi);
  uint64_t lo = (uint64_t)x;
  return lo ? 64 + __builtin_clzll(lo) : 128;
}

u128 __udivmodti4(u128 n, u128 d, u128 *rem) {
  if (d == 0) {
    if (rem)
      *rem = 0;
    return 0;
  }
  if (n < d) {
    if (rem)
      *rem = n;
    return 0;
  }
  int shift = clz128(d) - clz128(n);
  u128 ds = d << shift, q = 0;
  for (int i = 0; i <= shift; i++) {
    q <<= 1;
    if (n >= ds) {
      n -= ds;
      q |= 1;
    }
    ds >>= 1;
  }
  if (rem)
    *rem = n;
  return q;
}

u128 __udivti3(u128 a, u128 b) { return __udivmodti4(a, b, 0); }
u128 __umodti3(u128 a, u128 b) {
  u128 r;
  __udivmodti4(a, b, &r);
  return r;
}

i128 __divti3(i128 a, i128 b) {
  int neg = (a < 0) ^ (b < 0);
  u128 ua = a < 0 ? (u128)0 - (u128)a : (u128)a;
  u128 ub = b < 0 ? (u128)0 - (u128)b : (u128)b;
  u128 q = __udivmodti4(ua, ub, 0);
  return neg ? (i128)((u128)0 - q) : (i128)q;
}

i128 __modti3(i128 a, i128 b) {
  int neg = a < 0;
  u128 ua = a < 0 ? (u128)0 - (u128)a : (u128)a;
  u128 ub = b < 0 ? (u128)0 - (u128)b : (u128)b;
  u128 r;
  __udivmodti4(ua, ub, &r);
  return neg ? (i128)((u128)0 - r) : (i128)r;
}

static inline u128 f128_pack_round(u128 sign, int exp, u128 sig, int round_bit,
                                   int sticky) {
  if (sig == 0 && !round_bit && !sticky)
    return sign;
  if (exp <= 0) {
    int shift = 1 - exp;
    if (shift > 114)
      return sign;
    for (int i = 0; i < shift; i++) {
      sticky |= round_bit;
      round_bit = (int)(sig & 1);
      sig >>= 1;
    }
    exp = 0;
  }
  if (round_bit && (sticky || (sig & 1))) {
    sig++;
    if (exp == 0 && sig >= F128_IMP)
      exp = 1;
    else if (sig >= (F128_IMP << 1)) {
      sig >>= 1;
      exp++;
    }
  }
  if (exp >= 0x7fff)
    return sign | F128_EXP_MASK;
  if (exp == 0)
    return sign | (sig & F128_FRAC_MASK);
  return sign | ((u128)exp << 112) | (sig & F128_FRAC_MASK);
}

static inline int f128_unpack(u128 a, int *exp, u128 *sig) {
  int e = (int)((a >> 112) & 0x7fff);
  u128 f = a & F128_FRAC_MASK;
  if (e == 0x7fff) {
    *exp = e;
    *sig = f;
    return f ? 2 : 1;
  }
  if (e == 0) {
    if (f == 0) {
      *exp = 0;
      *sig = 0;
      return 0;
    }
    int lz = clz128(f) - 15;
    *exp = 1 - lz;
    *sig = f << lz;
    return 0;
  }
  *exp = e;
  *sig = F128_IMP | f;
  return 0;
}

int __unordtf2(f128 a, f128 b) {
  return ((f128_to_u128(a) & ~F128_SIGN) > F128_EXP_MASK) ||
         ((f128_to_u128(b) & ~F128_SIGN) > F128_EXP_MASK);
}

static int f128_cmp(f128 a, f128 b, int unord_ret) {
  if (__unordtf2(a, b))
    return unord_ret;
  u128 ua = f128_to_u128(a), ub = f128_to_u128(b);
  if (((ua | ub) & ~F128_SIGN) == 0)
    return 0;
  int sa = (ua >> 127) != 0, sb = (ub >> 127) != 0;
  if (sa != sb)
    return sa ? -1 : 1;
  if (ua == ub)
    return 0;
  int mag_lt = (ua & ~F128_SIGN) < (ub & ~F128_SIGN);
  return (sa ? !mag_lt : mag_lt) ? -1 : 1;
}

int __lttf2(f128 a, f128 b) { return f128_cmp(a, b, 1); }
int __letf2(f128 a, f128 b) { return f128_cmp(a, b, 1); }
int __eqtf2(f128 a, f128 b) { return f128_cmp(a, b, 1); }
int __netf2(f128 a, f128 b) { return f128_cmp(a, b, 1); }
int __gttf2(f128 a, f128 b) { return f128_cmp(a, b, -1); }
int __getf2(f128 a, f128 b) { return f128_cmp(a, b, -1); }

f128 __addtf3(f128 a, f128 b) {
  u128 ua = f128_to_u128(a), ub = f128_to_u128(b);
  u128 sa = ua & F128_SIGN, sb = ub & F128_SIGN;
  int ea, eb;
  u128 ma, mb;
  int ka = f128_unpack(ua, &ea, &ma);
  int kb = f128_unpack(ub, &eb, &mb);
  if (ka == 2 || kb == 2)
    return u128_to_f128(F128_QNAN);
  if (ka == 1 && kb == 1)
    return u128_to_f128(sa == sb ? ua : F128_QNAN);
  if (ka == 1)
    return a;
  if (kb == 1)
    return b;
  if (ma == 0 && mb == 0)
    return u128_to_f128(sa & sb);
  if (ma == 0)
    return b;
  if (mb == 0)
    return a;

  if (ea < eb || (ea == eb && ma < mb)) {
    int te = ea;
    ea = eb;
    eb = te;
    u128 tm = ma;
    ma = mb;
    mb = tm;
    u128 ts = sa;
    sa = sb;
    sb = ts;
  }

  int diff = ea - eb;
  ma <<= 3;
  if (diff > 117) {
    mb = 1;
  } else if (diff >= 3) {
    int sh = diff - 3;
    u128 sticky = sh ? ((mb & (((u128)1 << sh) - 1)) != 0) : 0;
    mb = (mb >> sh) | sticky;
  } else {
    mb <<= (3 - diff);
  }

  u128 res;
  if (sa == sb) {
    res = ma + mb;
    if (res >= (F128_IMP << 4)) {
      res = (res >> 1) | (res & 1);
      ea++;
    }
  } else {
    res = ma - mb;
    if (res == 0)
      return u128_to_f128(0);
    while (res < (F128_IMP << 3)) {
      res <<= 1;
      ea--;
    }
  }

  return u128_to_f128(
      f128_pack_round(sa, ea, res >> 3, (int)((res >> 2) & 1), (res & 3) != 0));
}

f128 __subtf3(f128 a, f128 b) {
  return __addtf3(a, u128_to_f128(f128_to_u128(b) ^ F128_SIGN));
}

static void mul128(u128 a, u128 b, u128 *hi, u128 *lo) {
  uint64_t a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64);
  uint64_t b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
  u128 p00 = (u128)a0 * b0, p01 = (u128)a0 * b1;
  u128 p10 = (u128)a1 * b0, p11 = (u128)a1 * b1;
  u128 mid = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
  *lo = (mid << 64) | (uint64_t)p00;
  *hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
}

f128 __multf3(f128 a, f128 b) {
  u128 ua = f128_to_u128(a), ub = f128_to_u128(b);
  u128 sign = (ua ^ ub) & F128_SIGN;
  int ea, eb;
  u128 ma, mb;
  int ka = f128_unpack(ua, &ea, &ma);
  int kb = f128_unpack(ub, &eb, &mb);
  if (ka == 2 || kb == 2)
    return u128_to_f128(F128_QNAN);
  if ((ka == 1 && mb == 0) || (kb == 1 && ma == 0))
    return u128_to_f128(F128_QNAN);
  if (ka == 1 || kb == 1)
    return u128_to_f128(sign | F128_EXP_MASK);
  if (ma == 0 || mb == 0)
    return u128_to_f128(sign);

  u128 hi, lo;
  mul128(ma, mb, &hi, &lo);
  int exp = ea + eb - F128_BIAS;
  u128 sig;
  int round_bit, sticky;
  if (hi >= ((u128)1 << 97)) {
    exp++;
    sig = (hi << 15) | (lo >> 113);
    round_bit = (int)((lo >> 112) & 1);
    sticky = (lo & (((u128)1 << 112) - 1)) != 0;
  } else {
    sig = (hi << 16) | (lo >> 112);
    round_bit = (int)((lo >> 111) & 1);
    sticky = (lo & (((u128)1 << 111) - 1)) != 0;
  }
  return u128_to_f128(f128_pack_round(sign, exp, sig, round_bit, sticky));
}

f128 __divtf3(f128 a, f128 b) {
  u128 ua = f128_to_u128(a), ub = f128_to_u128(b);
  u128 sign = (ua ^ ub) & F128_SIGN;
  int ea, eb;
  u128 ma, mb;
  int ka = f128_unpack(ua, &ea, &ma);
  int kb = f128_unpack(ub, &eb, &mb);
  if (ka == 2 || kb == 2)
    return u128_to_f128(F128_QNAN);
  if ((ka == 1 && kb == 1) || (ma == 0 && mb == 0))
    return u128_to_f128(F128_QNAN);
  if (ka == 1 || mb == 0)
    return u128_to_f128(sign | F128_EXP_MASK);
  if (kb == 1 || ma == 0)
    return u128_to_f128(sign);

  int exp = ea - eb + F128_BIAS;
  if (ma < mb) {
    ma <<= 1;
    exp--;
  }
  u128 q = 0;
  for (int i = 0; i < 114; i++) {
    q <<= 1;
    if (ma >= mb) {
      ma -= mb;
      q |= 1;
    }
    ma <<= 1;
  }
  return u128_to_f128(
      f128_pack_round(sign, exp, q >> 1, (int)(q & 1), ma != 0));
}

f128 __extenddftf2(double a) {
  uint64_t u = f64_to_u64(a);
  u128 sign = (u128)(u >> 63) << 127;
  int e = (int)((u >> 52) & 0x7ff);
  uint64_t f = u & (((uint64_t)1 << 52) - 1);
  if (e == 0x7ff)
    return u128_to_f128(f ? F128_QNAN : (sign | F128_EXP_MASK));
  if (e == 0) {
    if (f == 0)
      return u128_to_f128(sign);
    int lz = __builtin_clzll(f) - 11;
    return u128_to_f128(sign | ((u128)(F128_BIAS - 1022 - lz) << 112) |
                        (((u128)f << (lz + 60)) & F128_FRAC_MASK));
  }
  return u128_to_f128(sign | ((u128)(e - 1023 + F128_BIAS) << 112) |
                      ((u128)f << 60));
}

f128 __extendsftf2(float a) {
  uint32_t u = f32_to_u32(a);
  u128 sign = (u128)(u >> 31) << 127;
  int e = (int)((u >> 23) & 0xff);
  uint32_t f = u & (((uint32_t)1 << 23) - 1);
  if (e == 0xff)
    return u128_to_f128(f ? F128_QNAN : (sign | F128_EXP_MASK));
  if (e == 0) {
    if (f == 0)
      return u128_to_f128(sign);
    int lz = __builtin_clz(f) - 8;
    return u128_to_f128(sign | ((u128)(F128_BIAS - 126 - lz) << 112) |
                        (((u128)f << (lz + 89)) & F128_FRAC_MASK));
  }
  return u128_to_f128(sign | ((u128)(e - 127 + F128_BIAS) << 112) |
                      ((u128)f << 89));
}

double __trunctfdf2(f128 a) {
  u128 u = f128_to_u128(a);
  uint64_t sign = (uint64_t)(u >> 64) & (1ULL << 63);
  int e;
  u128 m;
  int k = f128_unpack(u, &e, &m);
  if (k == 2)
    return u64_to_f64(0x7ff8000000000000ULL);
  if (k == 1)
    return u64_to_f64(sign | 0x7ff0000000000000ULL);
  if (m == 0)
    return u64_to_f64(sign);

  int de = e - F128_BIAS + 1023;
  uint64_t sig = (uint64_t)(m >> 60);
  int round_bit = (int)((m >> 59) & 1);
  int sticky = (m & (((u128)1 << 59) - 1)) != 0;
  if (de <= 0) {
    int sh = 1 - de;
    if (sh > 55)
      return u64_to_f64(sign);
    for (int i = 0; i < sh; i++) {
      sticky |= round_bit;
      round_bit = (int)(sig & 1);
      sig >>= 1;
    }
    de = 0;
  }
  if (round_bit && (sticky || (sig & 1))) {
    sig++;
    if (de == 0 && sig >= (1ULL << 52))
      de = 1;
    else if (sig >= (1ULL << 53)) {
      sig >>= 1;
      de++;
    }
  }
  if (de >= 0x7ff)
    return u64_to_f64(sign | 0x7ff0000000000000ULL);
  return u64_to_f64(sign | ((uint64_t)de << 52) | (sig & ((1ULL << 52) - 1)));
}

float __trunctfsf2(f128 a) {
  u128 u = f128_to_u128(a);
  uint32_t sign = (uint32_t)(u >> 96) & (1U << 31);
  int e;
  u128 m;
  int k = f128_unpack(u, &e, &m);
  if (k == 2)
    return u32_to_f32(0x7fc00000U);
  if (k == 1)
    return u32_to_f32(sign | 0x7f800000U);
  if (m == 0)
    return u32_to_f32(sign);

  int fe = e - F128_BIAS + 127;
  uint32_t sig = (uint32_t)(m >> 89);
  int round_bit = (int)((m >> 88) & 1);
  int sticky = (m & (((u128)1 << 88) - 1)) != 0;
  if (fe <= 0) {
    int sh = 1 - fe;
    if (sh > 26)
      return u32_to_f32(sign);
    for (int i = 0; i < sh; i++) {
      sticky |= round_bit;
      round_bit = (int)(sig & 1);
      sig >>= 1;
    }
    fe = 0;
  }
  if (round_bit && (sticky || (sig & 1))) {
    sig++;
    if (fe == 0 && sig >= (1U << 23))
      fe = 1;
    else if (sig >= (1U << 24)) {
      sig >>= 1;
      fe++;
    }
  }
  if (fe >= 0xff)
    return u32_to_f32(sign | 0x7f800000U);
  return u32_to_f32(sign | ((uint32_t)fe << 23) | (sig & ((1U << 23) - 1)));
}

f128 __floatunditf(uint64_t a) {
  if (a == 0)
    return u128_to_f128(0);
  int msb = 63 - __builtin_clzll(a);
  return u128_to_f128(((u128)(F128_BIAS + msb) << 112) |
                      (((u128)a << (112 - msb)) & F128_FRAC_MASK));
}

f128 __floatditf(int64_t a) {
  if (a < 0)
    return u128_to_f128(f128_to_u128(__floatunditf((uint64_t)0 - (uint64_t)a)) |
                        F128_SIGN);
  return __floatunditf((uint64_t)a);
}

f128 __floatunsitf(uint32_t a) { return __floatunditf(a); }
f128 __floatsitf(int32_t a) { return __floatditf(a); }

uint64_t __fixunstfdi(f128 a) {
  u128 u = f128_to_u128(a);
  if (u & F128_SIGN)
    return 0;
  int e;
  u128 m;
  if (f128_unpack(u, &e, &m) != 0 || m == 0)
    return 0;
  int unb = e - F128_BIAS;
  if (unb < 0)
    return 0;
  if (unb >= 64)
    return UINT64_MAX;
  return (uint64_t)(m >> (112 - unb));
}

int64_t __fixtfdi(f128 a) {
  u128 u = f128_to_u128(a);
  int neg = (u & F128_SIGN) != 0;
  int e;
  u128 m;
  if (f128_unpack(u, &e, &m) != 0 || m == 0)
    return 0;
  int unb = e - F128_BIAS;
  if (unb < 0)
    return 0;
  if (unb >= 63)
    return neg ? INT64_MIN : INT64_MAX;
  uint64_t mag = (uint64_t)(m >> (112 - unb));
  return neg ? (int64_t)(0ULL - mag) : (int64_t)mag;
}

uint32_t __fixunstfsi(f128 a) {
  uint64_t v = __fixunstfdi(a);
  return v > UINT32_MAX ? UINT32_MAX : (uint32_t)v;
}

int32_t __fixtfsi(f128 a) {
  int64_t v = __fixtfdi(a);
  if (v > INT32_MAX)
    return INT32_MAX;
  if (v < INT32_MIN)
    return INT32_MIN;
  return (int32_t)v;
}

static inline f128 f128_inf(void) { return u128_to_f128(F128_EXP_MASK); }
static inline int f128_isinf(f128 x) {
  return (f128_to_u128(x) & ~F128_SIGN) == F128_EXP_MASK;
}
static inline int f128_isnan(f128 x) {
  return (f128_to_u128(x) & ~F128_SIGN) > F128_EXP_MASK;
}
static inline f128 f128_copysign(f128 mag, f128 sgn) {
  return u128_to_f128((f128_to_u128(mag) & ~F128_SIGN) |
                      (f128_to_u128(sgn) & F128_SIGN));
}

#define DEFINE_MULC3(FN, T, INF, ISINF, ISNAN, COPYSIGN)                       \
  T _Complex FN(T a, T b, T c, T d) {                                          \
    T ac = a * c, bd = b * d, ad = a * d, bc = b * c;                          \
    T x = ac - bd, y = ad + bc;                                                \
    if (ISNAN(x) && ISNAN(y)) {                                                \
      int recalc = 0;                                                          \
      if (ISINF(a) || ISINF(b)) {                                              \
        a = COPYSIGN(ISINF(a) ? (T)1 : (T)0, a);                               \
        b = COPYSIGN(ISINF(b) ? (T)1 : (T)0, b);                               \
        if (ISNAN(c))                                                          \
          c = COPYSIGN((T)0, c);                                               \
        if (ISNAN(d))                                                          \
          d = COPYSIGN((T)0, d);                                               \
        recalc = 1;                                                            \
      }                                                                        \
      if (ISINF(c) || ISINF(d)) {                                              \
        c = COPYSIGN(ISINF(c) ? (T)1 : (T)0, c);                               \
        d = COPYSIGN(ISINF(d) ? (T)1 : (T)0, d);                               \
        if (ISNAN(a))                                                          \
          a = COPYSIGN((T)0, a);                                               \
        if (ISNAN(b))                                                          \
          b = COPYSIGN((T)0, b);                                               \
        recalc = 1;                                                            \
      }                                                                        \
      if (!recalc && (ISINF(ac) || ISINF(bd) || ISINF(ad) || ISINF(bc))) {     \
        if (ISNAN(a))                                                          \
          a = COPYSIGN((T)0, a);                                               \
        if (ISNAN(b))                                                          \
          b = COPYSIGN((T)0, b);                                               \
        if (ISNAN(c))                                                          \
          c = COPYSIGN((T)0, c);                                               \
        if (ISNAN(d))                                                          \
          d = COPYSIGN((T)0, d);                                               \
        recalc = 1;                                                            \
      }                                                                        \
      if (recalc) {                                                            \
        x = (INF) * (a * c - b * d);                                           \
        y = (INF) * (a * d + b * c);                                           \
      }                                                                        \
    }                                                                          \
    union {                                                                    \
      T _Complex z;                                                            \
      struct {                                                                 \
        T r, i;                                                                \
      } s;                                                                     \
    } out = {.s = {x, y}};                                                     \
    return out.z;                                                              \
  }

DEFINE_MULC3(__mulsc3, float, __builtin_inff(), __builtin_isinf,
             __builtin_isnan, __builtin_copysignf)
DEFINE_MULC3(__muldc3, double, __builtin_inf(), __builtin_isinf,
             __builtin_isnan, __builtin_copysign)

#if defined(__aarch64__)
DEFINE_MULC3(__multc3, long double, f128_inf(), f128_isinf, f128_isnan,
             f128_copysign)
#elif defined(__x86_64__)
DEFINE_MULC3(__mulxc3, long double, __builtin_infl(), __builtin_isinf,
             __builtin_isnan, __builtin_copysignl)
#endif

void __clear_cache(void *start, void *end) {
#if defined(__aarch64__)
  uintptr_t s = (uintptr_t)start, e = (uintptr_t)end;
  uint64_t ctr;
  __asm__ volatile("mrs %0, ctr_el0" : "=r"(ctr));
  uintptr_t dline = (uintptr_t)4 << (ctr >> 16 & 0xf);
  uintptr_t iline = (uintptr_t)4 << (ctr & 0xf);
  for (uintptr_t p = s & ~(dline - 1); p < e; p += dline)
    __asm__ volatile("dc cvau, %0" ::"r"(p) : "memory");
  __asm__ volatile("dsb ish" ::: "memory");
  for (uintptr_t p = s & ~(iline - 1); p < e; p += iline)
    __asm__ volatile("ic ivau, %0" ::"r"(p) : "memory");
  __asm__ volatile("dsb ish; isb" ::: "memory");
#else
  (void)start;
  (void)end;
#endif
}
