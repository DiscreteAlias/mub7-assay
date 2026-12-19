"""Second route. Exhaustive direct edge colouring with hereditary pruning.
Uses no partition code, bipartite reduction or assumption (f). The only
pruning tests are on triangles and all-D fours with all edges assigned.
"""
from collections import Counter
from itertools import combinations


def census(n, observe=None):
    order = [(a,b) for b in range(n) for a in range(b)]
    graph = [[None] * n for _ in range(n)]
    counts = Counter()
    # Enumerate new edges in increasing order of the larger endpoint b.
    # The last edge of i < a < b is (a,b).
    def extend(step, k4, mixed):
        if step == len(order):
            counts[k4, mixed] += 1
            if observe is not None:
                observe(k4, mixed, "".join(graph[a][b] for a,b in order))
            return
        a,b = order[step]
        for col in 'PDU':
            new_mixed = mixed
            for i in range(a):
                first, second = graph[i][a], graph[i][b]
                if first == second == col == 'U':       # a
                    break
                if (first,second,col).count('D') == 2:  # b
                    break
                if (first,second,col).count('P') == 2:  # d and e
                    break
                if first != col and second != col and first != second:
                    new_mixed = True                    # record f only
            else:
                add = 0
                if col != 'U':
                    paired = [i for i in range(a) if graph[i][a]==graph[i][b]==col]
                    add = sum(graph[i][j]==col for i,j in combinations(paired,2))
                    if col == 'D' and add:
                        continue                        # c
                graph[a][b] = col
                extend(step + 1, k4 + add, new_mixed)
                graph[a][b] = None
    extend(0, 0, False)
    return dict(counts)


if __name__ == "__main__":
    for n in (6,7,8):
        found = census(n)
        print(n, sum(found.values()), sorted(found.items()))
