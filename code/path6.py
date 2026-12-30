# SPDX-FileCopyrightText: 2026 Sam Tonetto
# SPDX-License-Identifier: MIT

"""Reproduce the P_6 counts in Section 3. Run with python3 path6.py.

The initial order is 123456. Each of the five edges is available at each
of ten steps. We visit every sequence, including those with repeated swaps.
"""

from collections import Counter
from itertools import combinations, permutations


START = (1, 2, 3, 4, 5, 6)
STEPS = 10
EDGES = range(len(START) - 1)
PAIR_BITS = {pair: 1 << i for i, pair in enumerate(combinations(START, 2))}
ALL_PAIRS = sum(PAIR_BITS.values())


def meetings(order):
    """One bit per unordered pair of adjacent agents."""
    return sum(PAIR_BITS[min(a, b), max(a, b)] for a, b in zip(order, order[1:]))


def possible_moves(order):
    """For each edge, give the resulting order and the pairs then adjacent."""
    for i in EDGES:
        after = order[:i] + (order[i + 1], order[i]) + order[i + 2:]
        yield after, meetings(after)


def single_cycle(order):
    """Send each agent to the agent who should occupy its place in the reversal."""
    pi = dict(zip(order, reversed(START)))
    seen = set()
    agent = START[0]
    while agent not in seen:
        seen.add(agent)
        agent = pi[agent]
    return len(seen) == len(START)


def reverses_five(order):
    """Some five agents occur in reverse relative order, with gaps allowed."""
    return any(a > b > c > d > e for a, b, c, d, e in combinations(order, 5))


def enumerate_schedules(orders):
    """Count all ten-swap sequences and group the complete ones by final order.

    The five moves from an arrangement can be computed once. We still visit
    every history separately, even if two histories reach the same arrangement
    with exactly the same pairs having met.
    """
    moves = {order: list(possible_moves(order)) for order in orders}
    tested = 0
    endings = Counter()

    def visit(order, met, remaining):
        nonlocal tested
        if remaining == 0:
            tested += 1
            if met == ALL_PAIRS:
                endings[order] += 1
            return
        assert met != ALL_PAIRS, "A shorter complete schedule was found"
        for after, adjacent in moves[order]:
            visit(after, met | adjacent, remaining - 1)

    # The five pairs adjacent in the initial arrangement have already met.
    visit(START, meetings(START), STEPS)
    return tested, endings


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all assertions are checked.")

    orders = list(permutations(START))
    candidates = {order for order in orders if single_cycle(order)}
    tested, endings = enumerate_schedules(orders)
    complete = sum(endings.values())
    # Count schedules, so an ending reached in several ways contributes each time.
    reverse_five = sum(count for order, count in endings.items() if reverses_five(order))

    assert tested == len(EDGES) ** STEPS
    assert set(endings) <= candidates, "A shortest schedule violates the cycle condition"
    assert (len(candidates), complete, len(endings), reverse_five) == (120, 8484, 86, 24)

    print(f"Sequences tested: {tested:,}")
    print(f"Arrangements satisfying the single-cycle condition: {len(candidates)}")
    print(f"Shortest complete schedules: {complete:,}")
    print(f"Distinct final arrangements: {len(endings)}")
    print(f"Schedules leaving five agents in reverse order: {reverse_five}")


if __name__ == "__main__":
    main()
