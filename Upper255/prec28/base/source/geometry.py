"""Endpoint checks and the finite inequalities for three balanced orientations."""

from dataclasses import dataclass
from fractions import Fraction
from math import isqrt


SCALE = 10**64
DISPLAY = 10**34


def ceil_div(n, d):
    return -((-n) // d)


@dataclass(frozen=True)
class Interval:
    lo: int
    hi: int

    @staticmethod
    def of(value):
        if isinstance(value, Interval):
            return value
        value = Fraction(value)
        n, d = value.numerator * SCALE, value.denominator
        return Interval(n // d, ceil_div(n, d))

    def __add__(self, other):
        other = self.of(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-self.of(other))

    def __rsub__(self, other):
        return self.of(other) + (-self)

    def __mul__(self, other):
        other = self.of(other)
        products = [x * y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(products) // SCALE, ceil_div(max(products), SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.of(other)
        if other.hi < 0:
            return (-self) / (-other)
        if other.lo <= 0:
            raise ValueError("cannot certify a nonzero interval denominator")
        reciproc = Interval(SCALE**2 // other.hi, ceil_div(SCALE**2, other.lo))
        return self * reciproc

    def __rtruediv__(self, other):
        return self.of(other) / self

    def sq(self):
        lo = 0 if self.lo <= 0 <= self.hi else min(self.lo**2, self.hi**2)
        hi = max(self.lo**2, self.hi**2)
        return Interval(lo // SCALE, ceil_div(hi, SCALE))

    def sqrt(self):
        if self.lo < 0:
            raise ValueError("cannot certify a nonnegative square-root argument")
        lo, hi = self.lo * SCALE, self.hi * SCALE
        hi_root = isqrt(hi)
        return Interval(isqrt(lo), hi_root + (hi_root * hi_root != hi))

    def bounds(self):
        def fmt(integer):
            whole, frac = divmod(abs(integer), DISPLAY)
            return ("-" if integer < 0 else "") + f"{whole}.{frac:034d}"

        return [fmt(self.lo * DISPLAY // SCALE), fmt(ceil_div(self.hi * DISPLAY, SCALE))]


@dataclass(frozen=True)
class Vector:
    x: Interval
    y: Interval

    def __add__(self, other):
        return Vector(self.x + other.x, self.y + other.y)

    def __sub__(self, other):
        return Vector(self.x - other.x, self.y - other.y)

    def __neg__(self):
        return Vector(-self.x, -self.y)

    def __mul__(self, scalar):
        return Vector(self.x * scalar, self.y * scalar)

    def __truediv__(self, scalar):
        return Vector(self.x / scalar, self.y / scalar)

    def dot(self, other):
        return self.x * other.x + self.y * other.y

    def j(self):
        return Vector(-self.y, self.x)

    def det(self, other):
        return self.j().dot(other)

    def norm_sq(self):
        return self.x.sq() + self.y.sq()


def vec(x, y):
    return Vector(Interval.of(x), Interval.of(y))


def rotate(point, cosine, sine):
    return point * cosine + point.j() * sine


def rotation_from_half_tangent(t):
    return (1 - t.sq()) / (1 + t.sq()), 2 * t / (1 + t.sq())


def verify(a, b0, c0, tangent, report, eps, tan_gamma):
    def positive(name, margin):
        margin = Interval.of(margin)
        report[name] = margin.bounds()
        if margin.lo <= 0:
            raise ValueError(f"{name}: strict positivity unproved {report[name]}")

    eps = Interval.of(eps)
    tan_gamma = Interval.of(tan_gamma)
    half = Fraction(1, 2)
    r = Interval.of(3).sqrt() / 2
    u, v, w = vec(1, 0), vec(half, r), vec(-half, r)
    j, k = v.j(), -w.j()
    top = r / 3
    f, e = vec(-r, half), vec(-r, -half)

    def mirror(z):
        return v * (2 * v.dot(z)) - z

    def N(b):
        return -v * half + j * b

    def L(c):
        return -w * half + k * c

    def M(d):
        return vec(-half, d)

    def D(c, label):
        rad = 1 - (Fraction(3, 4) + r * c).sq()
        positive("D radicand at " + label, rad)
        return -r / 2 + c / 2 + rad.sqrt()

    def circles(m, l):
        difference = l - m
        return (m + l) * half + difference.j() * (1 / difference.norm_sq() - Fraction(1, 4)).sqrt()

    def X(b, c):
        return circles(N(b), L(c))

    positive("a > 0", a)
    positive("b0 > 0", b0)
    positive("a - b0", a - b0)
    positive("c0 - a", c0 - a)
    cosine_delta, sine_delta = rotation_from_half_tangent(tangent)
    positive("tan(delta/2) > 0", tangent)
    positive("delta below half the angle-selection shift", cosine_delta - r)
    cosine_psi, sine_psi = rotation_from_half_tangent(2 * a)
    positive("psi > 0 via sine", sine_psi)
    positive("psi below 30 degrees via cosine", cosine_psi - r)
    cosine_sigma = r * cosine_psi + sine_psi / 2
    sine_sigma = cosine_psi / 2 - r * sine_psi
    positive("cos sigma > 0", cosine_sigma)
    positive("sin sigma > 0", sine_sigma)
    d0, da = D(c0, "c0"), D(a, "a")
    positive("d0 - c0", d0 - c0)
    positive("D(a) - d0", da - d0)
    positive("r/3 - D(a)", top - da)
    positive("both partial derivatives of Gu (3) on the parameter square", r + 2 * a - top)

    p = vec(cosine_psi, -sine_psi)
    q = rotate(p, half, r)
    nAminus = mirror(q)
    nEminus = rotate(e, cosine_sigma, -sine_sigma)
    Z, H = vec(half, -a), vec(-half, -a)
    Zb = N(-a) + v
    R0 = f / (2 * cosine_sigma)
    s0 = (1 - (half - R0.x).sq()).sqrt() - R0.y
    positive("s0 > 0", s0)
    positive("a - s0", a - s0)
    Zs = vec(half, -s0)
    positive("epsilon", eps)
    m = half - eps - e.dot(Z)
    Ue = Z + e * m - e.j() * (1 - m.sq()).sqrt()
    Te = circles(Zs, Zb)
    Ie, Ic, G = Zb - q, M(a) + p, L(da)
    F, B, Dstar = vec(-half, top), vec(half, top), vec(0, -2 * top)
    Pr, Pl = N(a) + v, G + w
    I, Q, R, U = X(a, a), L(a), X(b0, c0), X(-b0, d0)
    h = R - Q
    hh = h.norm_sq()
    positive("|R-Q|^2 - 1", hh - 1)
    T = Q + (h - h.j() * (hh - 1).sqrt()) / hh

    def branch_rad(z, direction):
        return 1 - (direction.dot(z) + half).sq()

    def branch_value(z, direction, transverse):
        return transverse.dot(z) - branch_rad(z, direction).sqrt()

    beta_T = branch_value(T, v, j)
    positive("a - beta(T)", a - beta_T)
    positive("beta(T) - b0", beta_T - b0)
    V = X(-beta_T, da)

    for label, z in (("I", I), ("T", T), ("R", R), ("U", U), ("V", V)):
        positive(label + " beta radicand", branch_rad(z, v))
        positive(label + " chi radicand", branch_rad(z, w))

    Rn, Rl = R - N(b0), R - L(c0)
    Un, Ul = U - N(-b0), U - L(d0)
    Vn, Vl = V - N(-beta_T), V - G
    for name, radius, transverse in (
        ("I beta", I - N(a), j), ("I chi", I - Q, k),
        ("T chi", T - Q, k), ("R beta", Rn, j), ("R chi", Rl, k),
        ("U beta", Un, j), ("U chi", Ul, k), ("V beta", Vn, j), ("V chi", Vl, k),
    ):
        positive(name + " branch radius projection", radius.dot(transverse))

    positive("RT initial beta derivative numerator", Rn.dot(T - R))
    positive("RT initial negative chi derivative numerator", Rl.dot(R - T))
    positive("RU final negative beta derivative numerator", Un.dot(R - U))
    positive("RU initial chi derivative numerator", Rl.dot(U - R))

    # Solve the differentiated two circle equations at s=-1.
    z_prime = (T - R) * half
    b_prime = -Rn.dot(z_prime) / Rn.dot(j)
    chi_prime = Rl.dot(z_prime) / Rl.dot(k)
    c_prime = -(r + 2 * c0 - d0) / (r + 2 * d0 - c0) * chi_prime
    denominator = Un.det(Ul)
    positive("Gamma initial circle Jacobian", denominator)
    gamma_prime = (Un.j() * (Ul.dot(k) * c_prime) -
                   Ul.j() * (Un.dot(j) * b_prime)) / denominator
    positive("Gamma initial -x derivative", -gamma_prime.x)
    positive("Gamma initial -y derivative", -gamma_prime.y)

    def normal(x, y):
        return -(y - x).j()

    rows = (
        ("lower left", (-u, Ue - Z, normal(Ue, Te), Te - Zb, -q, -v)),
        ("lower right", (-w, G - M(a), p, u)),
        ("top", (v, I - N(a), I - Q, T - Q, normal(R, U), -gamma_prime.j(), Vl, w)),
    )
    for name, row in rows:
        for i in range(1, len(row) - 1):
            positive(f"{name} sector start to {i}", row[0].det(row[i]))
            positive(f"{name} sector {i} to end", row[i].det(row[-1]))
        for i, (first, second) in enumerate(zip(row, row[1:])):
            positive(f"{name} successive normals {i}-{i + 1}", first.det(second))

    lines = (
        ("FH", F, H, -u), ("UeTe", Ue, Te, normal(Ue, Te)),
        ("IeN", Ie, N(a), -q), ("ND", N(a), Dstar, -v),
        ("DG", Dstar, G, -w), ("IcZ", Ic, Z, p), ("ZB", Z, B, u),
        ("BPr", B, Pr, v), ("TR", T, R, T - Q), ("RU", R, U, normal(R, U)),
        ("PlF", Pl, F, w),
    )
    for label, start, end, expected_normal in lines:
        positive(label + " line right normal orientation", normal(start, end).dot(expected_normal))
        positive(label + " line has origin on its left", start.det(end))

    arcs = (
        ("HUe", H - Z, Ue - Z), ("TeIe", Te - Zb, Ie - Zb),
        ("GIc", G - M(a), Ic - M(a)), ("PrI", Pr - N(a), I - N(a)),
        ("IT", I - Q, T - Q), ("VPl", Vl, Pl - G),
    )
    for label, rad1, rad2 in arcs:
        positive(label + " arc determinant", rad1.det(rad2))
        positive(label + " arc dot product", rad1.dot(rad2))

    for label, endpoint in (("I", I), ("T", T)):
        positive(label + " arc normal -x", -(endpoint - Q).x)
        positive(label + " arc normal y", (endpoint - Q).y)
    for label, start, end in (("TR", T, R), ("RU", R, U)):
        positive(label + " decreasing x", start.x - end.x)
        positive(label + " decreasing y", start.y - end.y)
    positive("Vl in second quadrant -x", -Vl.x)
    positive("Vl in second quadrant y", Vl.y)
    positive("V.y > 0", V.y)
    positive("v dot V + 1/2 > r", v.dot(V) + half - r)
    positive("v dot V > 0", v.dot(V))
    positive("k dot V > 0", k.dot(V))
    positive("all top rectangle points have w projection > 0", r * V.y)
    positive("all top rectangle points have j projection > 0", V.y / 2)

    # The other endpoint of each following weak arc projection is an exact
    # zero when its radius is +/-u, +/-q, +/-p, v, or w.
    positive("HUe terminal normal down", -(Ue - Z).y)
    positive("v dot Jq", v.dot(q.j()))
    positive("TeIe initial normal dot Jq", (Te - Zb).dot(q.j()))
    positive("u dot Jp", u.dot(p.j()))
    positive("GIc initial normal negative dot Jp", -(G - M(a)).dot(p.j()))
    positive("GIc initial normal dot k", (G - M(a)).dot(k))
    positive("PrI terminal normal dot j", (I - N(a)).dot(j))
    positive("VPl initial normal dot k", Vl.dot(k))
    positive("A^- normal x", nAminus.x)
    positive("A^- normal y", nAminus.y)
    positive("A^- normal dot V > 1/2", nAminus.dot(V) - half)

    positive("Te past E^0 cut", e.dot(Te) - half)
    positive("Ue short of E^0 cut", half - e.dot(Ue))
    positive("Ue past E^- cut", nEminus.dot(Ue) - half)
    positive("Te past E^- cut", nEminus.dot(Te) - half)
    positive("Ue below Zs", -s0 - Ue.y)
    positive("Te below Zs", -s0 - Te.y)
    positive("lower chord clears circle at Te", (Te - Zs).dot(Ue - Te))
    offset = R0 - Zs
    positive("R0-Zs points up", offset.y)
    positive("(R0-Zs) dot f", offset.dot(f))
    positive("lower chord F dual orientation",
             offset.dot(f.j()) * cosine_sigma - offset.dot(f) * sine_sigma)

    # The half-plane dual replaces the two-disk bound in Gu §2.
    n0, n1, n2 = (rotate(n, cosine_delta, sine_delta) for n in (u, v, w))
    H0 = L(c0) - M(d0)
    determinant = (-w).det(H0)
    positive("dual basis determinant", determinant)
    alpha = (-n2).det(H0) / determinant
    mu = (-w).det(-n2) / determinant
    positive("dual alpha", alpha)
    positive("dual mu", mu)
    positive("dual H0 points down", -H0.y)
    Gb, Gc = Un / Un.dot(j), Ul / Ul.dot(k)
    gy = mirror(n0) + Gb * sine_delta - Gc * (mu * H0.y)
    val_U = mirror(U).dot(n0) - N(b0).dot(n1) - half - alpha / 2 - mu * (1 + H0.dot(M(d0)))
    positive("dual val(U)", val_U)
    positive("dual val(R)", val_U + gy.dot(R - U))
    positive("dual gy dot R", gy.dot(R))
    positive("dual gy dot U", gy.dot(U))
    verify_symmetries(report)

    # W is reflection across w. Its exact symmetry actions are verified below.
    def W(point):
        return w * (2 * w.dot(point)) - point

    n = nAminus
    transverse = n.j()
    theta_cos_gamma, theta_sin_gamma = rotation_from_half_tangent(tan_gamma)
    positive("gamma is positive", tan_gamma)
    positive("gamma below 30 degrees", theta_cos_gamma - r)
    theta_cos = r * theta_cos_gamma + theta_sin_gamma / 2
    theta_sin = theta_cos_gamma / 2 - r * theta_sin_gamma
    # The chord parameters obey s+t<=1 by e dot (x-Wy)<=1.
    h = e.dot(Te) - half
    positive("E0 cut height at Te exceeds epsilon", h - eps)
    cap = 2 * eps / (eps + h)
    Delta = (Te - Ue) * cap
    positive("lower cap step x", Delta.x)
    positive("origin cap point below Z", Z.y - Ue.y)

    # Keep the transverse component of x-Wy. Its square gives the
    # strengthened constraint t <= end - rate*s, and its mirror.
    kappa = e.j().dot(Delta).sq() / (4*eps)
    positive("transverse kappa", kappa)
    end = (1+kappa)/(1+2*kappa)
    rate = (1-2*kappa)/(1+2*kappa)
    positive("right endpoint of cap", end)
    positive("endpoint below one", 1-end)
    positive("cap slope coefficient", rate)
    corner = Ue + Delta*end

    def f_data(point):
        inward = half - point.x
        radicand = 1 - inward.sq()
        root = radicand.sqrt()
        return point.y + root, Delta.y + inward * Delta.x / root, radicand

    _, fprime0, f_rad0 = f_data(Ue)
    D1, fprime1, f_rad1 = f_data(corner)
    positive("f radicand at 0", f_rad0)
    positive("f radicand at end", f_rad1)
    positive("f prime at 0", fprime0)
    positive("f prime at end", fprime1)
    positive("D1 exceeds -a", D1 + a)
    positive("D1 + a below 0.005", Fraction(5,1000)-(D1+a))
    positive("D1 below -0.12039", -Fraction(12039,100000)-D1)

    jn = n.dot(j)
    jtransverse = transverse.dot(j)
    positive("N(b) longitudinal derivative", jn)
    positive("N(b) transverse derivative", jtransverse)
    shift = half - n.dot(N(D1))
    positive("q shift at D1", shift)
    q_rad = 1 - shift.sq()
    positive("q radicand at D1", q_rad)
    q_root = q_rad.sqrt()
    q_min = transverse.dot(N(D1)) - q_root
    qprime = jtransverse - shift * jn / q_root
    positive("q minimum", q_min)
    positive("q prime at D1 is negative", -qprime)
    C = -qprime
    positive("negative derivative C", C)
    Y = n * half + transverse * q_min
    Bbase, Abase = -e, vec(0, 1)
    Z1 = vec(half, D1)
    for name, value in (
        ("fraction", cap), ("D1", D1), ("q_min", q_min),
        ("end", end), ("rate", rate), ("Delta x", Delta.x), ("Delta y", Delta.y),
        ("f prime at 0", fprime0), ("f prime at end", fprime1), ("C", C),
    ):
        report["cap " + name] = value.bounds()

    # Tangent disks at Ue and N(D1) supply the reference normals.
    # The actual centers are x and N(b). Their offsets contribute
    # s*p1.Delta <= 0 and (b-D1)*p2.j >= 0, respectively.
    P = circles(Ue, N(D1))
    p1, p2 = P - Ue, P - N(D1)
    cg, sg = theta_cos_gamma, theta_sin_gamma
    Bg, Ag, Fg = (rotate(direction, cg, sg) for direction in (Bbase, Abase, f))
    positive("disk determinant", p1.det(p2))
    lam = Bg.det(p2) / p1.det(p2)
    mu2 = p1.det(Bg) / p1.det(p2)
    positive("disk negative N derivative", -p2.dot(j))
    positive("disk N derivative magnitude below 0.015", Fraction(15,1000)+p2.dot(j))
    positive("disk negative chord derivative", -p1.dot(Delta))
    positive("disk mu at gamma below 0.23", Fraction(23,100)-mu2)
    intercept = -Bg.dot(P) - Fg.dot(Z) + Ag.dot(Y) - half
    gain = C * Ag.dot(transverse) + mu2*p2.dot(j)
    slope = -lam * p1.dot(Delta) - Fg.y * fprime0 + gain * fprime1 * rate
    positive("second zero intercept", intercept)
    positive("second zero gain", gain)
    positive("second zero slope", slope)

    positive("inset below 1/2", half-eps)
    positive("twice gamma below 30 degrees", 1 - 2 * sg.sq() - r)
    amin = Fraction(17, 10000)
    end_points = (("Ue", Ue), ("cap", corner))
    # For a fixed point the variable parts of the next tests are
    # first harmonics. See sections 6-8 for the sine-interpolation identities.
    for label, ch, sh in (("zero",Interval.of(1),Interval.of(0)), ("gamma",cg,sg)):
        Bh, Ah, Fh = (rotate(direction, ch, sh) for direction in (Bbase, Abase, f))
        prefix = "return " + label + " "
        positive(prefix + "disk lambda numerator", Bh.det(p2))
        positive(prefix + "disk mu numerator", p1.det(Bh))
        positive(prefix + "disk mu derivative numerator", p1.dot(Bh))
        positive(prefix + "A.n", Ah.dot(n))
        positive(prefix + "A.Jn", Ah.dot(transverse))
        positive(prefix + "F.y", Fh.y)
        positive(prefix + "sA - 0.0017", Ah.dot(Y) - half - amin)
        positive(prefix + "B.P derivative", Bh.j().dot(P))
        positive(prefix + "negative F.Z1 derivative", -Fh.j().dot(Z1))
        for label_y, y in end_points:
            part = prefix + label_y + " "
            # At h=0, y=Ue both equalities use exactly e.Ue = 1/2 - eps.
            if label != "zero" or label_y != "Ue":
                positive(part + "sB + epsilon", Bh.dot(W(y)) - half + eps)
                positive(part + "rotated projection", e.dot(y)*ch - e.j().dot(y)*sh - half + eps)
    positive("return B.P gap", Fraction(118,10000) - (Bg.dot(P)-half))
    positive("return F.Z1 gap", Fraction(7,1000) - (half+f.dot(Z1)))
    positive("return sB lower gap", Fraction(3,10000) - eps)
    positive("return sB upper gap", Fraction(12,1000) - Fraction(118,10000)
             -Fraction(23,100)*Fraction(15,1000)*Fraction(5,1000))

    # Centering and projecting the upper chord to the original hexagon.
    norm_limit = Fraction(23,1000)
    positive("return norm squared gap", norm_limit**2 - Fraction(4,3)*Fraction(193,10000)**2)
    positive("return U x negative", -U.x)
    positive("return U y positive", U.y)
    positive("return chord projection gap", U.y*cg + U.x*sg - norm_limit - half)
    # The three contacts need only one-sided bounds at the second root.
    for label_y, y in end_points:
        positive("B0 anchor " + label_y, Bbase.j().dot(W(y)) - 2*eps.sqrt())
    positive("return small angle cosine", cg*cosine_sigma-sg*sine_sigma)
    positive("return small angle sine gap", Fraction(14,100)-(sg*cosine_sigma+cg*sine_sigma))
    positive("return contact gap", Fraction(105,1000)-Fraction(14,100)/(2*r)-norm_limit)
    positive("return negative threshold gap", -D1 - Fraction(105,1000))

    # Exclude a second double lower crossing after a half turn.
    positive("v translation coefficient", cg/(2*r) - sg)
    positive("v translation exceeds epsilon", amin*(cg/(2*r)-sg) - eps*(1/(2*r)+sg) - eps)

    # At the third root the two coordinate systems give opposite
    # one-sided bounds for d and b.  tau = 30 degrees - gamma.
    ct, st = theta_cos, theta_sin
    positive("third tau positive", st)
    positive("third tau below psi", ct - cosine_psi)
    positive("third s lower endpoint", half*ct - D1*st - half)
    cap_u = Fraction(16, 1000)
    cap_j = Fraction(95, 1000)
    cap_contact = Fraction(115, 1000)
    positive("third support excess limit", cap_u - ((1+4*a.sq()).sqrt()-1)/2)
    positive("third tangent limit", cap_j - half*st - D1*ct)
    positive("third centered limit", cap_contact - cap_j - cap_u/r)
    positive("third excludes lower pair", -D1 - cap_contact)
    positive("third excludes upper pair", a - cap_contact)


def verify_symmetries(report):
    # An angle is an integer multiple of 30 degrees plus a signed copy of
    # sigma. The transformations act exactly on this pair.
    angles = dict(zip("ABCDEF", (3, 1, 11, 9, 7, 5), strict=True))
    signs = {"+": 1, "0": 0, "-": -1}
    cases = (
        ("reflect F", -1, 10, (("C+", "C-"), ("E+", "A-"), ("C-", "C+"),
                              ("F+", "F-"), ("F-", "F+"))),
        ("rotate 120", 1, -4, (("C+", "E+"), ("E+", "A+"), ("C-", "E-"), ("A-", "C-"))),
        ("reflect w", -1, 8, (("C+", "D-"), ("E+", "B-"), ("E0", "B0"), ("C-", "D+"), ("A-", "F+"))),
        ("reflect v", -1, 4, (("C+", "F-"), ("E+", "D-"), ("C-", "F+"))),
    )
    for key, angle, expected in (
        ("e0", 7, 1), ("u", 0, 8), ("vertical", 3, 5),
        ("k", 1, 7), ("w", 4, 4),
    ):
        if (8 - angle) % 12 != expected:
            raise ValueError(f"reflect w incorrect direction for {key}")
        report["reflect w exact direction " + key] = str(expected)
    for name, parity, offset, pairs in cases:
        for output, source in pairs:
            label = name + " preimage " + output
            actual = ((parity * angles[output[0]] + offset) % 12, parity * signs[output[1]])
            expected = (angles[source[0]], signs[source[1]])
            if actual != expected:
                raise ValueError(f"{label}: expected {source}, got {actual}")
            report[label] = source


def verify_exit_logic():
    """Exhaust the ordinary implications for the six independent signs.

    This checks the discrete case distinction. The geometric premises
    (support constraints, the F-reflection exclusion and the two contact
    lemmas) still require the mathematical proof.
    """
    from itertools import product

    angles = dict(zip("ABCDEF", (3, 1, 11, 9, 7, 5), strict=True))
    independent = list(product((1, 3, 5), (-1, 1)))
    counts = {"patterns": 0, "legal rotations": 0, "top": 0,
              "lower by F": 0, "lower by 120": 0, "lower by W": 0}
    for signs in product((-1, 0, 1), repeat=6):
        data = dict(zip(independent, signs, strict=True))
        counts["patterns"] += 1

        def look(rotation, parity=1, shift=0):
            # Read signs of a rotated body followed by a symmetry.
            # Directions for support evaluation transform by the inverse.
            def value(letter, sign):
                phi = (parity * angles[letter] + shift - rotation) % 12
                raw = data[phi % 6, sign * parity]
                return raw if phi < 6 else -raw
            return value

        def legal(dev):
            return dev("C", 1) <= 0 and dev("E", 1) <= 0

        def top(dev):
            return dev("C", -1) > 0 and dev("A", -1) > 0

        def lower(dev):
            return dev("E", -1) > 0 and dev("C", -1) < 0

        found = False
        for rot in range(0, 12, 2):
            current = look(rot)
            if not legal(current):
                continue
            found = True
            counts["legal rotations"] += 1
            if top(current):
                counts["top"] += 1
                other = look(rot, -1, 4)
                if not legal(other) or lower(other):
                    raise ValueError("S fails to reduce to the top pair")
            elif lower(current):
                if current("A", -1) <= 0:
                    counts["lower by F"] += 1
                    other = look(rot, -1, 10)
                    # The sign of the transverse coordinate in the proof
                    # excludes a simultaneous lower exit in this case.
                    if not legal(other) or top(other):
                        raise ValueError("F case failed")
                elif current("A", 1) <= 0:
                    counts["lower by 120"] += 1
                    other = look(rot, 1, -4)
                    if not legal(other) or top(other) or lower(other):
                        raise ValueError("120-degree case failed")
                else:
                    counts["lower by W"] += 1
                    other = look(rot, -1, 8)
                    if not legal(other) or top(other) or other("A", -1) < 0:
                        raise ValueError("W fails to reduce to the lower pair")
        if not found:
            raise ValueError("no rotation respects the two slants")
    return counts


def verify_return_symmetries():
    """Check signed permutations, bad-pair possibilities, and the third frame."""
    # The six tangential coordinates in cyclic order are
    # (d,b,-c,-d,-b,c). Labels 1,2,3 represent d,b,c respectively.
    raw = (1, 2, -3, -1, -2, 3)
    lower = []
    rows = {}
    for kturn in range(6):
        for parity in (1, -1):
            def tangent(index):
                return parity * raw[parity * (index - kturn) % 6]
            d, b, c = tangent(0), tangent(1), -tangent(2)
            name = ("R" if parity == 1 else "H") + str(kturn)
            rows[name] = [d, b, c]
            if sorted((abs(d), abs(b), abs(c))) != [1, 2, 3]:
                raise ValueError("invalid absolute permutation")
            # A positive label denotes an unnegated coordinate, which
            # exceeds -0.105. Both labels must therefore be negative.
            if d < 0 and b < 0:
                lower.append(name)
    if set(lower) != {"R3", "R4", "H0", "H1"}:
        raise ValueError("wrong set of lower alternatives")
    # W=H4. It maps R3 to H1 and H0 to R4. As a signed
    # permutation it sends (d,b,c) to (b,d,-c).
    for start, end in (("R3", "H1"), ("H0", "R4")):
        d, b, c = rows[start]
        if rows[end] != [b, d, -c]:
            raise ValueError("lower pair is not W-related")
    if rows["H1"] != [-2, -1, 3]:
        raise ValueError("wrong third-frame contact action")
    return rows
