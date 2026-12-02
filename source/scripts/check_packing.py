"""Independent exact checks using only the Python standard library.

The main checks construct forbidden distances from the literal tile. They do not
read Lean's gap rules or its certificate. --certificate regenerates that separate
six-state certificate for inspection.
"""
import argparse
from fractions import Fraction
from itertools import combinations, product


def distance_graph(h):
    tile = [0, *range(h + 2, 2 * h + 2), 3 * h + 3]
    distances = {b - a for a, b in combinations(tile, 2)}
    memory = (1 << max(distances)) - 1
    blocked = sum(1 << (d - 1) for d in distances)
    masks = [0]
    index = {0: 0}
    edges = []
    for mask in masks:
        candidates = [(mask * 2 & memory, 0)]
        if not mask & blocked:
            candidates.append(((mask * 2 & memory) + 1, 1))
        for successor, weight in candidates:
            if successor not in index:
                index[successor] = len(masks)
                masks.append(successor)
            edges.append((index[mask], index[successor], weight))
    return len(masks), edges


def advance(scores, edges):
    updated = [-1] * len(scores)
    for source, dest, weight in edges:
        if scores[source] >= 0:
            updated[dest] = max(updated[dest], scores[source] + weight)
    return updated


def maximum_density(size, edges):
    # With every starting state available, every terminal state is reachable.
    # The recurrence commutes with adding a constant to all entries.
    scores = [0] * size
    seen = {}
    length = 0
    while True:
        best = max(scores)
        normalized = tuple(score - best for score in scores)
        if normalized in seen:
            start, old_best = seen[normalized]
            return Fraction(best - old_best, length - start)
        seen[normalized] = (length, best)
        scores = advance(scores, edges)
        length += 1


def critical_lengths(limit):
    size, edges = distance_graph(4)
    # Diagonal entries after length L describe closed spatial words. Deleting
    # a selected residue preserves legality, so all smaller counts also occur.
    paths = [[0 if start == j else -1 for j in range(size)] for start in range(size)]
    minima = []
    length = 0
    while len(minima) < limit:
        length += 1
        paths = [advance(row, edges) for row in paths]
        maximum = max(row[start] for start, row in enumerate(paths))
        while len(minima) < min(maximum, limit):
            minima.append(length)
    return minima


def certificate():
    weights = [4, 5, 5, 10, 11, 12]
    edges = [[3, 5], [2, 4, 5], [4, 5], [0, 3, 4, 5],
             [1, 3, 4, 5], [0, 1, 3, 4, 5]]
    table = []
    for start in range(6):
        distance = [[None] * 6 for _ in range(6)]
        distance[start][0] = 0
        for _ in range(35):  # 36 vertices in the graph with a residue coordinate
            for v, r in product(range(6), repeat=2):
                if distance[v][r] is None:
                    continue
                for t in edges[v]:
                    nr = (r + 1) % 6
                    value = distance[v][r] + weights[v] - 7
                    if distance[t][nr] is None or value < distance[t][nr]:
                        distance[t][nr] = value
        for v, r in product(range(6), repeat=2):
            for t in edges[v]:
                assert distance[t][(r + 1) % 6] + 7 <= distance[v][r] + weights[v]
        table.append([[d + 12 for d in row] for row in distance])
    return table


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", action="store_true")
    args = parser.parse_args()
    if args.certificate:
        for start, row in enumerate(certificate()):
            print(f"start {start}: {row}")
        return
    print("h  states  independently computed density")
    for h in range(2, 13):
        size, edges = distance_graph(h)
        result = maximum_density(size, edges)
        assert result == max(Fraction(2, 3 * h + 2), Fraction(3, 4 * h + 5))
        print(f"{h:2} {size:6}  {result}")
    lengths = critical_lengths(18)
    for n, length in enumerate(lengths, 1):
        assert length == 7 * n + {1: 3, 5: 2}.get(n % 6, 0)
    print("L_4(1..18):", *lengths)


if __name__ == "__main__":
    main()
