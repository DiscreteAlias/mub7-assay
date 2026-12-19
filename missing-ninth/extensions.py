"""Count every way to attach a ninth label to the punctured board.

Python 3.10+, standard library. Run with python3 extensions.py.
Graph rules from Yang, Liu, Li and Deng, arXiv:2612.23626v2, Theorem 3.3.
Keep (b)-(e) and (g), with a single direction per P pair. Allow UUU and
DPU. The starting board is the equality case in the Missing Ninth note.
This check assumes that board and does not prove the eight-point theorem.
"""
from collections import Counter
from itertools import combinations, product


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


# P+ means the smaller label points to the larger one. P- is the reverse.
STATES = ("U", "D", "P+", "P-")
OLD = range(1, 9)
PAIRS = list(combinations(OLD, 2))
TRIPLES = list(combinations(OLD, 3))


def board(flips):
    edges = {}
    for i, j in PAIRS:
        row = (i - 1) // 3
        if row == (j - 1) // 3:
            # Cycle the two full rows. The short row has just one arrow.
            forward = (j - i == 1) ^ flips[row]
            edges[i, j] = "P+" if forward else "P-"
        else:
            edges[i, j] = "D" if (j - i) % 3 == 0 else "U"
    return edges


def legal_triangle(ij, ik, jk):
    """Edges of i < j < k. Test the forbidden patterns directly."""
    colors = ij[0] + ik[0] + jk[0]
    if colors.count("D") == 2 or colors.count("P") == 2:
        return False
    if colors == "PPP":
        return ij == jk and ij != ik  # directed cycle
    return True


def check(flips):
    edges = board(flips)
    old = Counter()
    d_triples = []
    for i, j, k in TRIPLES:
        tri = (edges[i, j], edges[i, k], edges[j, k])
        require(legal_triangle(*tri), tri)
        old[tri] += 1
        if tri == ("D",) * 3:
            d_triples.append((i, j, k))
    for quad in combinations(OLD, 4):
        require(any(edges[p] != "D" for p in combinations(quad, 2)), quad)
    base = old[("U",) * 3]
    require(base == 4, base)

    # Index each possible new edge by its old endpoint. Each choice
    # is tested without first assuming that vertex 9 lies in the grid.
    accepted = {}
    for candidate in product(STATES, repeat=8):
        new = (None,) + candidate
        if any(new[i] == new[j] == new[k] == "D" for i, j, k in d_triples):
            continue
        added = []
        for i, j in PAIRS:
            if not legal_triangle(edges[i, j], new[i], new[j]):
                break
            if edges[i, j] == new[i] == new[j] == "U":
                added.append((i, j, 9))
        else:
            accepted[candidate] = (base + len(added), added)

    # Test the prediction only after all 4^8 assignments have been scanned.
    expected = {(True, True): 6, (True, False): 10,
                (False, True): 10, (False, False): 18}
    observed = {}
    for cand, (total, added) in accepted.items():
        p = {i for i in OLD if cand[i-1][0] == "P"}
        d = {i for i in OLD if cand[i-1] == "D"}
        require(p in (set(), {7, 8}) and d in (set(), {3, 6}), cand)
        key = bool(p), bool(d)
        require(key not in observed, ("duplicate attachment", key))
        observed[key] = total
        if total == 6:
            require(added == [(1, 5, 9), (2, 4, 9)], added)
            # Reverse either new arrow while holding the other edges fixed.
            # Both mutants must fail the cycle rule, despite identical U scores.
            for pos in (6, 7):
                mutant = list(cand)
                mutant[pos] = "P-" if mutant[pos] == "P+" else "P+"
                require(tuple(mutant) not in accepted, "accepted reversed arrow")
                require(not legal_triangle(edges[7, 8], *mutant[6:]), mutant)
    require(observed == expected, observed)
    return sorted(observed.values())


if __name__ == "__main__":
    for flips in product((False, True), repeat=3):
        scores = check(flips)
        print("Row reversals", tuple(map(int, flips)), "  UUU totals", scores)
    print("PASS: 8 orientations x 65,536 assignments = 524,288 cases.")
    print("Four legal extensions per orientation. Exactly one attains six.")
    print("Both single-arrow reversals failed for each optimum.")
