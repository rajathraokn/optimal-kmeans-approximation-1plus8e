"""Finite tests of the statement and bit encoding. No execution of the existential machine."""

from fractions import Fraction
from itertools import combinations, product


def bits(n):
    """Computability.encodeNat uses the least significant bit first."""
    return bin(n)[2:][::-1] if n else ""


def frame(word):
    return "".join("1" + x for x in word) + "0"


def rational_word(twice_distance):
    q = Fraction(twice_distance, 2)
    return "0" + frame(bits(q.numerator)) + frame(bits(q.denominator))


def mask(n, points):
    return "".join(str(int(i in points)) for i in range(n))


def metrics(space):
    """Enumerate distances scaled by two. The resulting costs are scaled by four."""
    pairs = list(combinations(space, 2))
    for raw in product((1, 2, 3), repeat=len(pairs)):
        d = [[0] * len(space) for _ in space]
        for (i, j), v in zip(pairs, raw):
            d[i][j] = d[j][i] = v
        if all(d[i][j] <= d[i][p] + d[p][j] for i, j, p in product(space, repeat=3)):
            yield d


def check_cost(d, clients, centers):
    cost = sum(min(d[j][i] for i in centers) ** 2 for j in clients)
    assignment_cost = min(
        sum(d[j][i] ** 2 for j, i in zip(clients, assignment))
        for assignment in product(centers, repeat=len(clients))
    )
    assert cost == assignment_cost
    assert (cost == 0) == (set(clients) <= set(centers))
    return cost


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    nmetrics = instances = zero = empty = ties = compared = 0
    for n in range(1, 5):
        space = range(n)
        subsets = [s for k in range(n + 1) for s in combinations(space, k)]
        feasible = {
            (f, k): list(combinations(f, k))
            for f in subsets for k in range(1, len(f) + 1)
        }
        # The first framed integer distinguishes different dimensions.
        words = set()
        for d in metrics(space):
            nmetrics += 1
            table = "".join(rational_word(v) for row in d for v in row)
            for clients in subsets:
                costs = {s: check_cost(d, clients, s) for s in subsets if s}
                compared += len(costs)
                for (facilities, k), choices in feasible.items():
                    opt = min(costs[o] for o in choices)
                    assert (opt == 0) == (
                        set(clients) <= set(facilities) and len(clients) <= k
                    )
                    instances += 1
                    zero += opt == 0
                    empty += not clients
                    ties += sum(costs[o] == opt for o in choices) > 1
                    word = (
                        frame(bits(n)) + frame(bits(k))
                        + mask(n, clients) + mask(n, facilities) + table
                    )
                    assert word not in words
                    words.add(word)
        print(n, len(words), "distinct instance encodings")
    print("metrics", nmetrics, "instances", instances, "zero_opt", zero,
          "empty_clients", empty, "ties", ties, "assignment comparisons", compared)


if __name__ == "__main__":
    main()
