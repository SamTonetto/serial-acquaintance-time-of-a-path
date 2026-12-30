#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Sam Tonetto
# SPDX-License-Identifier: MIT

"""Generate the two TikZ panels of Figure 1. Use --2134 for the paper.

Figure 2 uses the same examples, arrangements and strand colours.
"""

import argparse
from typing import NamedTuple, Tuple


START = (1, 2, 3, 4)
COLOR = {1: "rust", 2: "sea", 3: "ink", 4: "plum"}


class Example(NamedTuple):
    # Each time slot specifies an edge. Edge i joins rows i and i+1.
    edges: Tuple[int, ...]
    # Zero-based slots of the extra swaps, in the order we insert them.
    insertions: Tuple[int, ...]
    # Agents around the cycle diagram, clockwise from the upper left.
    corners: Tuple[int, ...]

    def history(self, count):
        """Return the initial order and the order after each time slot.

        An unfilled insertion slot leaves the arrangement unchanged. Keeping
        these slots makes the original and modified schedules line up.
        """
        active = self.insertions[:count]
        order = list(START)
        rows = [START]
        for time, edge in enumerate(self.edges):
            if time not in self.insertions or time in active:
                upper, lower = edge - 1, edge
                order[upper], order[lower] = order[lower], order[upper]
            rows.append(tuple(order))
        return rows


PAPER = Example(edges=(3, 2, 1, 2, 3, 2), insertions=(5, 3, 1), corners=(1, 3, 2, 4))
ALTERNATIVE = Example(edges=(1, 2, 1, 3, 2, 1), insertions=(5, 2, 0), corners=(1, 4, 3, 2))


def choose_example():
    parser = argparse.ArgumentParser(description="Generate TikZ for the four-agent example.")
    parser.add_argument(
        "--2134",
        dest="paper",
        action="store_true",
        help="use the schedule ending at 2134 shown in the paper",
    )
    return PAPER if parser.parse_args().paper else ALTERNATIVE


def positions(history, agent):
    """The row occupied by this agent at each time, numbered from the top."""
    return [order.index(agent) + 1 for order in history]


def strand(rows):
    """Join successive positions, curving only where two agents swap."""
    pieces = [f"(0,{rows[0]})"]
    for time, (before, after) in enumerate(zip(rows, rows[1:]), start=1):
        if before == after:
            pieces.append(" -- ")
        else:
            pieces.append(" .. controls +(.5,0) and +(-.5,0) .. ")
        pieces.append(f"({time},{after})")
    return "".join(pieces)


def panel(example, modified):
    count = len(example.insertions) if modified else 0
    history = example.history(count)
    highlights = []
    links = []
    for time in sorted(example.insertions):
        edge = example.edges[time]
        x = time + 0.5
        highlights.append(
            rf"\fill[halo] ({x},{edge + 0.5}) circle[x radius=.34,y radius=.74];"
        )
        if not modified:
            links.append(rf"\draw[link] ({x},{edge}) -- ({x},{edge + 1});")

    # Draw the backgrounds first so they never hide the strands.
    lines = highlights + links
    for agent in START:
        path = strand(positions(history, agent))
        lines.append(rf"\draw[strand,{COLOR[agent]}] {path};")

    for side, offset, order in [("left", "-.05", START), ("right", "6.05", history[-1])]:
        for row, agent in enumerate(order, start=1):
            lines.append(
                r"\node[%s,%s] at (%s,%d) {\textbf{%d}};"
                % (side, COLOR[agent], offset, row, agent)
            )
    return "\n".join(lines), list(history[-1])


def main():
    example = choose_example()
    for modified in (False, True):
        drawing, ending = panel(example, modified)
        print("%% ends", ending)
        print(drawing)


if __name__ == "__main__":
    main()
