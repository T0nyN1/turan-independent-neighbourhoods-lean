# The plan for 1.10 <= p <= 1.40: strips of the band, and the blocks of the far cells they use
import math
from strip import LO, HI
def alp(p):
    f = lambda a: (4 * a ** 3 * (1 - a) + 4 * a * (1 - a) ** 3) * a ** p + (a ** 4 + 6 * a ** 2 * (1 - a) ** 2) * (1 - a) ** p; l, h = .6, .85
    for _ in range(80):
        x, y = l + (h - l) * .382, l + (h - l) * .618
        if f(x) < f(y): l = x
        else: h = y
    return (l + h) / 2
al = lambda P: float(alp(P / 100)) * 1000
BLOCKS = [(110, 115), (115, 120), (120, 125), (125, 130), (130, 135), (135, 140)]
STRIPS = [(P, P + 1) for P in range(110, 120)] + [(120, 122), (122, 123), (123, 124), (124, 125), (125, 127), (127, 129), (129, 130), (130, 132), (132, 134), (134, 135), (135, 137), (137, 139), (139, 140)]
def block(P0, P1): return None if P0 < 110 else next(b for b in BLOCKS if b[0] <= P0 and P1 <= b[1])
def far_ends(b): return (660, 684) if b is None else (int(al(b[0]) - 20), int(al(b[1] + .1) + 12) + 1)          # as in lowfar.py (q1 = 10 (P1 - 100) + 1)
def band_ends(P0, P1):
    if P0 < 110: return math.floor(al(P0) - 1), math.ceil(al(P1) + 2)
    return math.floor(al(P0) - 5 - .12 * max(P0 - 110, 0)), math.ceil(al(P1) + 3)
