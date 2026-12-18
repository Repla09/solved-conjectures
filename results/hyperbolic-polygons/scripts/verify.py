"""Numerical cross-check for PROOF.md. Run with Python 3 and mpmath."""
from mpmath import mp

mp.dps = 110
X = 2 * mp.atanh((2 - mp.sqrt(3)) / mp.tanh(mp.mpf(1) / 2))
TOL = mp.mpf("1e-65")


def boundary(n):
    """Return (interior degrees, outgoing length) in counterclockwise order."""
    if n < 4:
        raise ValueError("need n >= 4")
    # None marks x. Keep DA last, and extend at the other x.
    data = [(90, 1), (60, None), (90, 1), (60, None)]
    for _ in range(n - 4):
        i = next(j for j, (_, length) in enumerate(data) if length is None)
        a, _ = data[i]
        b, following = data[i + 1]
        assert {a, b} == {60, 90}
        # Reflect the end tile. The three new edges have lengths 1, x, 1.
        data[i:i + 2] = [(2*a, 1), (b, None), (a, 1), (2*b, following)]
        j = i if a == 90 else i + 3
        assert data[j][0] == 180
        angle, previous = data[j - 1]
        data[j - 1:j + 1] = [(angle, previous + data[j][1])]

    assert len(data) == n and data[-1][1] is None
    assert sum(length is None for _, length in data) == 2
    assert all(angle in (60, 90, 120) and length in (1, 2, None)
               for angle, length in data)
    split = next(i for i, (_, length) in enumerate(data) if length is None)
    assert sum(length for _, length in data[:split]) == n - 3
    assert sum(length for _, length in data[split+1:-1]) == n - 3
    return [(mp.radians(angle), X if length is None else mp.mpf(length))
            for angle, length in data]


def dot(p, q):
    return -p[0]*q[0] + p[1]*q[1] + p[2]*q[2]


def walk(data):
    # Hyperboloid frame at the start of the first side, with left normal w.
    start = mp.eye(3)
    p, v, w = (start[:, j] for j in range(3))
    vertices = []
    for i, (_, length) in enumerate(data):
        vertices.append(p)
        c, s = mp.cosh(length), mp.sinh(length)
        p, v = c*p + s*v, s*p + c*v
        turn = mp.pi - data[(i + 1) % len(data)][0]
        c, s = mp.cos(turn), mp.sin(turn)
        v, w = c*v + s*w, -s*v + c*w
    error = max(mp.norm(u - start[:, j]) for j, u in enumerate((p, v, w)))
    return vertices, error


def check(n):
    data = boundary(n)
    assert all(length > 0 and 0 < angle < mp.pi for angle, length in data)
    points, closure = walk(data)
    assert closure < TOL, (n, "frame closure", closure)

    # Recover every length and angle from cyclic vertex triples, closing
    # directly to the initial vertex. Use unit tangents to the two neighbors.
    side_error = angle_error = mp.mpf(0)
    for i, (angle, length) in enumerate(data):
        a, p, b = points[i-1], points[i], points[(i+1) % n]
        assert p[0] > 0 and abs(dot(p, p) + 1) < TOL
        ca, cb = -dot(p, a), -dot(p, b)
        assert min(ca, cb) > 1
        u = (a - ca*p) / mp.sqrt(ca**2 - 1)
        v = (b - cb*p) / mp.sqrt(cb**2 - 1)
        side_error = max(side_error, abs(mp.acosh(cb) - length))
        angle_error = max(angle_error, abs(mp.acos(dot(u, v)) - angle))
    assert max(side_error, angle_error) < TOL, (n, side_error, angle_error)

    # Klein segments are straight. Each directed edge must have ALL other
    # vertices strictly to its left, ruling out crossings and contacts.
    klein = [(p[1]/p[0], p[2]/p[0]) for p in points]
    margin = mp.inf
    for i, (x, y) in enumerate(klein):
        k = (i+1) % n
        X1, Y1 = klein[k]
        for j, (a, b) in enumerate(klein):
            if j not in (i, k):
                margin = min(margin, (X1-x)*(b-y) - (Y1-y)*(a-x))
    assert margin > TOL, (n, "Klein determinant", margin)
    return closure, side_error, angle_error, margin


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so checks are enabled")
    print("x =", mp.nstr(X, 30))
    print(" n     frame err     side err    angle err    min left det")
    for n in range(4, 26):
        print(f"{n:2d}", *(mp.nstr(e, 5).rjust(13) for e in check(n)))
    print("Passed for all n from 4 through 25.")
