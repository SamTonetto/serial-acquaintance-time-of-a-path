#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Sam Tonetto
# SPDX-License-Identifier: MIT

"""Supplementary checks for the path formula and the insertion arguments.

Agents and vertices are numbered from 0. At the start, agent i occupies
vertex i. A schedule lists edges, so a swap always exchanges the occupants
of its two vertices, even after earlier swaps have been inserted.
"""

from collections import defaultdict, deque
from itertools import combinations, permutations
from math import comb
from random import Random


def swap(order, edge):
    """Exchange the agents at the endpoints of an edge, in place."""
    u, v = edge
    order[u], order[v] = order[v], order[u]


def follow(n, schedule):
    """Return the final arrangement, indexed by vertex."""
    order = list(range(n))
    for edge in schedule:
        swap(order, edge)
    return order


def pair_at(order, edge):
    """Return the unordered pair of agents meeting across this edge."""
    u, v = edge
    a, b = order[u], order[v]
    return min(a, b), max(a, b)


def adjacent_pairs(order, edges):
    return {pair_at(order, edge) for edge in edges}


def meeting_history(n, edges, schedule):
    """Record all meetings, including those at the start and after the last swap.

    The time of a meeting is the number of swaps already performed. This is
    also the list index at which a new swap would be inserted.
    """
    order = list(range(n))
    meetings = defaultdict(list)
    for time in range(len(schedule) + 1):
        for edge in edges:
            meetings[pair_at(order, edge)].append((time, edge))
        if time < len(schedule):
            swap(order, schedule[time])
    return order, meetings


def choose_marks(meetings, rng):
    """Choose one meeting of each pair, uniformly among its meetings."""
    marks = []
    for pair, times in meetings.items():
        time, edge = rng.choice(times)
        marks.append((time, edge, pair))
    return marks


def same_cycle(pi, a, b):
    """Follow the arrows from a until we reach b or return to a."""
    agent = pi[a]
    while agent != a and agent != b:
        agent = pi[agent]
    return agent == b


def cycle_count(pi):
    """Count cycles of a permutation of 0, ..., n-1, including fixed points."""
    seen = set()
    count = 0
    for start in range(len(pi)):
        if start in seen:
            continue
        count += 1
        agent = start
        while agent not in seen:
            seen.add(agent)
            agent = pi[agent]
    return count


def random_connected_graph(n, rng):
    # Join each new vertex to an earlier one, then sample additional edges.
    tree = {(rng.randrange(v), v) for v in range(1, n)}
    extra = {edge for edge in combinations(range(n), 2) if rng.random() < 0.25}
    return sorted(tree | extra)


def random_complete_schedule(n, edges, rng):
    order = list(range(n))
    met = adjacent_pairs(order, edges)
    schedule = []
    while len(met) < comb(n, 2):
        edge = rng.choice(edges)
        schedule.append(edge)
        swap(order, edge)
        met.update(adjacent_pairs(order, edges))
    return schedule


# The path (Theorem 2) and the chronological version of the argument.

def path_edges(n):
    return [(i, i + 1) for i in range(n - 1)]


def minimum_on_path(n):
    """Breadth-first search over arrangements and sets of pairs that have met."""
    edges = path_edges(n)
    start = tuple(range(n))
    initial = (start, frozenset(adjacent_pairs(start, edges)))
    seen = {initial}
    queue = deque([(initial, 0)])

    while queue:
        (order, met), length = queue.popleft()
        if len(met) == comb(n, 2):
            return length
        for edge in edges:
            after = list(order)
            swap(after, edge)
            state = (tuple(after), met.union(adjacent_pairs(after, edges)))
            if state not in seen:
                seen.add(state)
                queue.append((state, length + 1))

    raise AssertionError("No complete schedule on a path")


def check_chronological(n, schedule, rng):
    """Check the earlier proof that processes marked meetings from first to last."""
    ending, meetings = meeting_history(n, path_edges(n), schedule)
    assert len(meetings) == comb(n, 2)
    marks = choose_marks(meetings, rng)
    rng.shuffle(marks)  # Break ties between meetings at the same time.
    marks.sort(key=lambda mark: mark[0])

    target = list(reversed(range(n)))
    pi = dict(zip(ending, target))
    chosen = []
    for time, edge, (a, b) in marks:
        if same_cycle(pi, a, b):
            # In the chronological argument we exchange the destinations
            # of the arrows pointing to a and b.
            exchange = {a: b, b: a}
            pi = {x: exchange.get(y, y) for x, y in pi.items()}
            chosen.append((time, edge))

    # Apply the choices from right to left to preserve the original indices.
    modified = schedule.copy()
    for time, edge in reversed(chosen):
        modified.insert(time, edge)
    assert follow(n, modified) == target
    assert len(chosen) <= n - 1
    assert len(modified) >= comb(n, 2)


def check_paths():
    rng = Random(5)
    for n in range(2, 7):
        assert minimum_on_path(n) == comb(n - 1, 2)
    print("minimum confirmed for 2 to 6 agents")

    for n in range(2, 41):
        # Section 3 keeps the leftmost agent fixed and reverses the rest.
        schedule = []
        for last in range(n - 2, 0, -1):
            schedule.extend((i, i + 1) for i in range(1, last + 1))
        assert len(schedule) == comb(n - 1, 2)
        check_chronological(n, schedule, rng)
    print("schedule works for 2 to 40 agents")

    trials = 4000
    for _ in range(trials):
        n = rng.randint(3, 9)
        schedule = random_complete_schedule(n, path_edges(n), rng)
        check_chronological(n, schedule, rng)
    print(
        f"{trials} random schedules, repeats included: "
        "at most n-1 extra swaps gave the full reversal every time"
    )


# The cycle argument and the backwards construction in Section 2.

def check_lemma(n, rng):
    """Test Lemma 4 with one shuffled list of pairs per permutation."""
    pairs = list(combinations(range(n), 2))
    identity = list(range(n))
    for target in permutations(identity):
        rng.shuffle(pairs)
        # Start with the inverse so the chosen transpositions have product target.
        pi = [target.index(agent) for agent in identity]
        chosen = []
        for a, b in pairs:
            if same_cycle(pi, a, b):
                pi[a], pi[b] = pi[b], pi[a]
                chosen.append((a, b))

        assert pi == identity
        assert len(chosen) == n - cycle_count(target)
        assert follow(n, chosen) == list(target)


def check_backwards(n, edges, rng):
    """Check the construction in Theorem 3 and the count in Theorem 5."""
    schedule = random_complete_schedule(n, edges, rng)
    ending, meetings = meeting_history(n, edges, schedule)
    target = list(range(n))
    rng.shuffle(target)

    # Choose one meeting per pair, then process from last to first.
    # A random second key orders simultaneous meetings.
    marks = choose_marks(meetings, rng)
    marks.sort(key=lambda mark: (-mark[0], rng.random()))

    # pi[x] is the agent who should occupy the final vertex of x.
    pi = dict(zip(ending, target))
    initial_cycles = cycle_count(pi)
    modified = schedule.copy()

    for time, edge, (a, b) in marks:
        # All earlier edges are untouched, even when several marks coincide.
        assert modified[:time] == schedule[:time]
        order = follow(n, modified[:time])
        u, v = edge
        assert {order[u], order[v]} == {a, b}

        if same_cycle(pi, a, b):
            # Inserting at the original index puts this swap before any
            # others at the same time. Only a and b exchange final places.
            modified.insert(time, edge)
            pi[a], pi[b] = pi[b], pi[a]
            assert dict(zip(follow(n, modified), target)) == pi

    assert follow(n, modified) == target
    assert len(modified) - len(schedule) == n - initial_cycles <= n - 1


def check_lower_bound(n, edges, rng):
    """Test the lower bound in Theorem 5 on arbitrary insertions.

    The counting argument works even if the original schedule is incomplete.
    """
    schedule = [rng.choice(edges) for _ in range(rng.randint(0, 12))]
    modified = schedule.copy()
    count = rng.randint(0, n)
    for _ in range(count):
        position = rng.randint(0, len(modified))
        modified.insert(position, rng.choice(edges))

    pi = dict(zip(follow(n, schedule), follow(n, modified)))
    assert count >= n - cycle_count(pi)


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all assertions are checked.")

    check_paths()
    rng = Random(6)
    for n in range(1, 8):
        check_lemma(n, rng)
    print(
        "Lemma 4 holds for every permutation of up to 7 elements, "
        "each with one random order of the pairs"
    )

    trials = 5000
    for _ in range(trials):
        n = rng.randint(1, 8)
        check_backwards(n, random_connected_graph(n, rng), rng)
    print(
        f"{trials} random connected graphs with up to 8 vertices: "
        "working backwards reached the target every time"
    )

    trials = 50000
    for _ in range(trials):
        n = rng.randint(2, 7)
        check_lower_bound(n, random_connected_graph(n, rng), rng)
    print(f"{trials} random insertions: never fewer than n-c swaps, as in Theorem 5")


if __name__ == "__main__":
    main()
