import sys
from fractions import Fraction
from collections import defaultdict


def main():
    pattern = [1, 1, 5, 3, 5, 3, 5, 9]
    layer_sizes = pattern * 2
    n_layers = len(layer_sizes)
    assert n_layers == 16

    layers_vertices = []
    for i, size in enumerate(layer_sizes):
        layers_vertices.append([(i, j) for j in range(size)])

    all_vertices = [v for layer in layers_vertices for v in layer]
    vertex_set = set(all_vertices)
    assert len(all_vertices) == len(vertex_set), "duplicate vertex labels"

    X_vertices = set()
    Y_vertices = set()
    for i in range(n_layers):
        if i % 2 == 0:
            X_vertices.update(layers_vertices[i])
        else:
            Y_vertices.update(layers_vertices[i])
    assert X_vertices.isdisjoint(Y_vertices)
    assert X_vertices | Y_vertices == vertex_set

    # Edges: complete bipartite between cyclically consecutive layers only.
    edge_list = []          # list of (x_vertex, y_vertex), one X and one Y endpoint
    edge_set = set()
    for i in range(n_layers):
        j = (i + 1) % n_layers
        la, lb = layers_vertices[i], layers_vertices[j]
        if i % 2 == 0:          # layer i in X, layer j in Y
            xs, ys = la, lb
        else:                   # layer i in Y, layer j in X
            xs, ys = lb, la
        for x in xs:
            for y in ys:
                e = (x, y)
                if e in edge_set:
                    raise AssertionError(f"duplicate edge {e}")
                edge_set.add(e)
                edge_list.append(e)

    num_edges = len(edge_list)
    edge_index = {e: k for k, e in enumerate(edge_list)}

    # --- Simplicity ---
    for (x, y) in edge_list:
        assert x != y, "self-loop detected"
    assert len(edge_set) == num_edges, "multi-edge detected"

    # --- Bipartiteness w.r.t. the claimed X, Y ---
    for (x, y) in edge_list:
        assert x in X_vertices and y in Y_vertices, "edge not between X and Y"

    # --- Adjacency / connectedness / degree ---
    adj = defaultdict(set)
    for (x, y) in edge_list:
        adj[x].add(y)
        adj[y].add(x)

    start = next(iter(vertex_set))
    seen = {start}
    stack = [start]
    while stack:
        u = stack.pop()
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    connected = (len(seen) == len(vertex_set))

    min_degree = min(len(adj[v]) for v in vertex_set)

    print(f"Vertices: {len(vertex_set)}  (|X|={len(X_vertices)}, |Y|={len(Y_vertices)})")
    print(f"Edges: {num_edges}")
    print("Simple graph: True (checked: no loops, no repeated edges)")
    print("Bipartite w.r.t. given X,Y: True (checked)")
    print(f"Connected: {connected}")
    print(f"Minimum degree: {min_degree}")

    if not connected:
        print("FAIL: graph is not connected")
        sys.exit(1)
    if min_degree < 3:
        print("FAIL: minimum degree is less than 3")
        sys.exit(1)

    # --- Identify e (unique L0-L1 edge) and f (unique L8-L9 edge) ---
    e_candidates = [edge_index[(x, y)] for (x, y) in edge_list if x[0] == 0 and y[0] == 1]
    f_candidates = [edge_index[(x, y)] for (x, y) in edge_list if x[0] == 8 and y[0] == 9]
    assert len(e_candidates) == 1, f"expected a unique L0-L1 edge, found {len(e_candidates)}"
    assert len(f_candidates) == 1, f"expected a unique L8-L9 edge, found {len(f_candidates)}"
    e_idx = e_candidates[0]
    f_idx = f_candidates[0]
    print(f"e = edge {edge_list[e_idx]}  (index {e_idx})")
    print(f"f = edge {edge_list[f_idx]}  (index {f_idx})")

    # --- Stars of X-vertices and Y-vertices partition the edge set ---
    x_star = defaultdict(list)
    y_star = defaultdict(list)
    for k, (x, y) in enumerate(edge_list):
        x_star[x].append(k)
        y_star[y].append(k)

    covered = set()
    for idxs in x_star.values():
        for i in idxs:
            assert i not in covered
            covered.add(i)
    assert covered == set(range(num_edges)), "X-stars do not partition E"

    covered = set()
    for idxs in y_star.values():
        for i in idxs:
            assert i not in covered
            covered.add(i)
    assert covered == set(range(num_edges)), "Y-stars do not partition E"

    # --- P_X, P_Y as exact rational averaging maps; U = (2P_X-I)(2P_Y-I) ---
    def apply_P(vec, star_map):
        result = [None] * num_edges
        for idxs in star_map.values():
            s = sum((vec[i] for i in idxs), Fraction(0))
            avg = s / len(idxs)
            for i in idxs:
                result[i] = avg
        return result

    def reflect(vec, star_map):
        pv = apply_P(vec, star_map)
        return [2 * pv[i] - vec[i] for i in range(num_edges)]

    def step(vec):
        w = reflect(vec, y_star)   # (2P_Y - I) v
        return reflect(w, x_star)  # (2P_X - I) w

    v = [Fraction(0)] * num_edges
    v[e_idx] = Fraction(1)

    T = 30
    for _ in range(T):
        v = step(v)

    nonzero = [(i, v[i]) for i in range(num_edges) if v[i] != 0]

    print(f"\nComputed U^{T} applied to standard basis vector e, exactly, via Fraction arithmetic.")
    print(f"Nonzero coordinates of U^{T} e: {len(nonzero)}")
    for i, val in nonzero:
        print(f"  edge {edge_list[i]} (index {i}): amplitude {val}")

    print("\n--- Claim under test (not assumed, only checked) ---")
    print(f"Perfect state transfer from e to f at time T={T}, up to a unimodular phase.")

    success = (len(nonzero) == 1 and nonzero[0][0] == f_idx and abs(nonzero[0][1]) == 1)

    if success:
        print(f"RESULT (computed): CONFIRMED. U^{T} e = ({nonzero[0][1]}) * (indicator of f), "
              f"support is exactly {{f}}.")
        sys.exit(0)
    else:
        print("RESULT (computed): CLAIM NOT CONFIRMED by exact computation.")
        sys.exit(1)


if __name__ == "__main__":
    main()
