"""Exact checks for the bipartite edge walk on a blow-up of a 16-cycle.

Run with Python 3.9+. The --sectors option also checks the signed 8 by 8 matrices.
The default computation constructs the graph and evolves all 240 edge entries.
"""

import argparse
from collections import Counter
from fractions import Fraction
from math import lcm


HALF_SIZES = (1, 1, 5, 3, 5, 3, 5, 9)


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def build_graph():
    cells = []
    count = 0
    for size in HALF_SIZES * 2:
        cells.append(range(count, count + size))
        count += size

    edges = []
    interfaces = []
    stars = [[] for _ in range(count)]
    for i, left in enumerate(cells):
        start = len(edges)
        for u in left:
            for v in cells[(i + 1) % len(cells)]:
                edge = len(edges)
                edges.append((u, v))
                stars[u].append(edge)
                stars[v].append(edge)
        interfaces.append(range(start, len(edges)))

    require((count, len(edges)) == (64, 240), "graph size")
    require(len({tuple(sorted(edge)) for edge in edges}) == 240, "parallel edge")
    even_vertices = {v for cell in cells[::2] for v in cell}
    require(all((u in even_vertices) != (v in even_vertices) for u, v in edges),
            "edge inside a colour class")
    reached = {0}
    frontier = [0]
    while frontier:
        v = frontier.pop()
        for edge in stars[v]:
            left, right = edges[edge]
            neighbour = right if v == left else left
            if neighbour not in reached:
                reached.add(neighbour)
                frontier.append(neighbour)
    require(len(reached) == count, "disconnected graph")

    degrees = Counter(map(len, stars))
    require(degrees == {4: 10, 6: 30, 10: 14, 12: 10}, "degree counts")
    require([i for i, row in enumerate(interfaces) if len(row) == 1] == [0, 8],
            "singleton interfaces")
    odd_stars = [stars[v] for cell in cells[1::2] for v in cell]
    even_stars = [stars[v] for cell in cells[::2] for v in cell]
    return edges, odd_stars, even_stars, interfaces[0][0], interfaces[8][0]


def reflect(state, stars):
    """Apply each disjoint star reflection directly to its incident edges."""
    for star in stars:
        twice_mean = 2 * sum(state[e] for e in star) / len(star)
        for edge in star:
            state[edge] = twice_mean - state[edge]


def check_full_walk():
    edges, odd_stars, even_stars, source, target = build_graph()
    state = [Fraction(0) for _ in edges]
    state[source] = Fraction(1)
    hits = []
    denominator = 1
    for step in range(1, 61):
        reflect(state, odd_stars)
        reflect(state, even_stars)
        require(sum(a * a for a in state) == 1, f"norm at step {step}")
        require(sum(state) == 1, f"sum of amplitudes at step {step}")
        denominator = lcm(denominator, *(a.denominator for a in state))
        support = [edge for edge, amplitude in enumerate(state) if amplitude]
        if len(support) == 1:
            edge = support[0]
            require(state[edge] == 1, f"phase at step {step}")
            hits.append((step, edge))

    require(hits == [(30, target), (60, source)], f"unexpected hits {hits}")
    require(denominator == 180, f"unexpected denominator {denominator}")
    print("64 vertices and 240 edges. Degree counts {4: 10, 6: 30, 10: 14, 12: 10}.")
    print("The only single-edge states at steps 1..60 are the target at 30 "
          "and the source at 60, both with amplitude +1.")
    print("The full-step amplitudes through step 60 have least common denominator 180.")


def signed_step(vector, sign):
    """Evolve per-edge amplitudes in the sector x[i+8] = sign * x[i]."""
    weights = [size * HALF_SIZES[(i + 1) % 8]
               for i, size in enumerate(HALF_SIZES)]
    result = list(vector)
    for parity in (1, 0):
        for i in range(parity, 8, 2):
            j = (i - 1) % 8
            seam = sign if i == 0 else 1
            left, right = seam * result[j], result[i]
            twice_mean = 2 * (weights[j] * left + weights[i] * right) / (
                weights[j] + weights[i])
            result[j] = seam * (twice_mean - left)
            result[i] = twice_mean - right
    return result


def multiply(left, right):
    columns = list(zip(*right))
    return [[sum(a * b for a, b in zip(row, column)) for column in columns]
            for row in left]


def check_sectors():
    identity = [[Fraction(i == j) for j in range(8)] for i in range(8)]
    for sign, exponent in ((1, 6), (-1, 10)):
        columns = [signed_step(column, sign) for column in identity]
        walk = list(zip(*columns))
        power = identity
        traces = []
        for k in range(1, max(8, exponent) + 1):
            power = multiply(walk, power)
            if k <= 8:
                traces.append(sum(power[i][i] for i in range(8)))
            if sign == 1 and k == 2:
                require(power[4][0] == Fraction(1, 6), "two-step entry")
            if k == exponent:
                expected = [[sign * entry for entry in row] for row in identity]
                require(power == expected, f"power {exponent} in sector {sign}")

        # Newton's identities give the descending characteristic coefficients.
        coeffs = [Fraction(1)]
        for k in range(1, 9):
            coeffs.append(-sum(coeffs[k - j] * traces[j - 1]
                               for j in range(1, k + 1)) / k)
        middle = 0 if sign == 1 else 1
        require(coeffs == [1, 0, -1, 0, middle, 0, -1, 0, 1],
                f"characteristic polynomial in sector {sign}")
        scalar = "+I" if sign == 1 else "-I"
        print(f"Sector {sign:+d} has characteristic coefficients "
              f"{[int(c) for c in coeffs]} and U^{exponent} = {scalar}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sectors", action="store_true",
                        help="also check the signed characteristic polynomials and powers")
    options = parser.parse_args()
    check_full_walk()
    if options.sectors:
        check_sectors()
