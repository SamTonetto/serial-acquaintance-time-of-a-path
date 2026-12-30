#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Sam Tonetto
# SPDX-License-Identifier: MIT

"""Generate Figure 2, adding one swap per panel from right to left.

Run with --2134 for the paper. The schedules and colours are in figure.py.
"""

from figure import COLOR, PAPER, START, choose_example, positions


# Dimensions in centimetres.
TIME_STEP = 0.41
ROW_HEIGHT = 0.37
PANEL_WIDTH = 4.20

HEADER = r"""\begin{tikzpicture}[x=1cm,y=1cm,strand/.style={line cap=round,line width=1.1pt},
 who/.style={circle,draw=#1,text=#1,line width=.9pt,inner sep=1.2pt,font=\footnotesize\bfseries,fill=white},
 go/.style={-{Stealth[length=4pt]},ink!75,line width=.7pt},cut/.style={-{Stealth[length=6pt]},ink,line width=1pt}]"""


def point(time, row):
    """Time increases to the right and row numbers increase downwards."""
    return f"({time * TIME_STEP:.3f},{-row * ROW_HEIGHT:.3f})"


def strand(rows, start=0):
    """Trace a route from the given time to the end of the panel."""
    pieces = [point(start, rows[start])]
    half = TIME_STEP / 2
    for time in range(start, len(rows) - 1):
        if rows[time] == rows[time + 1]:
            pieces.append(" -- ")
        else:
            pieces.append(f" .. controls +({half:.3f},0) and +(-{half:.3f},0) .. ")
        pieces.append(point(time + 1, rows[time + 1]))
    return "".join(pieces)


def pair_at(example, history, time):
    """The agents on the specified edge just before a potential insertion."""
    edge = example.edges[time]
    return history[time][edge - 1 : edge + 1]


def meeting_ring(time, edge):
    """Join two adjacent strands with a small open ring halfway between them."""
    x = time * TIME_STEP
    y = -(edge + 0.5) * ROW_HEIGHT
    yield rf"\draw[ink!75,line width=.6pt] ({x:.3f},{y-.16:.3f}) -- ({x:.3f},{y+.16:.3f});"
    yield rf"\draw[ink!95,fill=white,line width=.7pt] ({x:.3f},{y:.3f}) circle[radius=1.7pt];"


def draw_schedule(example, history, newest):
    """Highlight the most recent insertion and thicken the exchanged routes."""
    traded = ()
    if newest is not None:
        traded = pair_at(example, history, newest)
        center = point(newest + 0.5, example.edges[newest] + 0.5)
        yield rf"\fill[halo] {center} ellipse[x radius=.19,y radius=.33];"

    # Draw the two thickened strands last, on top of the others.
    for agent in sorted(START, key=lambda agent: agent in traded):
        rows = positions(history, agent)
        color = COLOR[agent]
        yield rf"\draw[strand,{color}] {strand(rows)};"
        if agent in traded:
            yield rf"\draw[strand,{color},line width=2.2pt] {strand(rows, newest)};"

    for row in range(1, len(START) + 1):
        for side, time in [("left", 0), ("right", len(example.edges))]:
            agent = history[time][row - 1]
            yield (
                r"\node[%s,%s,font=\footnotesize\bfseries,inner sep=2pt] at %s {%d};"
                % (side, COLOR[agent], point(time, row), agent)
            )


def draw_cycles(example, ending, highlighted=()):
    """Draw x -> y when agent x finishes where agent y should be in a reversal."""
    pi = dict(zip(ending, reversed(START)))
    # Each fixed point has a loop facing outwards from its corner.
    corners = [(0, 0.9, 135), (0.9, 0.9, 45), (0.9, 0, 315), (0, 0, 225)]
    loop_angle = {}
    center = len(example.edges) * TIME_STEP / 2
    yield r"\begin{scope}[shift={(%.3f,-3.12)}]" % (center - 0.45)
    for agent, (x, y, angle) in zip(example.corners, corners):
        loop_angle[agent] = angle
        style = "who=" + COLOR[agent]
        if agent in highlighted:
            style += ",fill=halo"
        yield r"\node[%s] (%d) at (%.2f,%.2f) {%d};" % (style, agent, x, y, agent)

    for agent, target in pi.items():
        if agent == target:
            angle = loop_angle[agent]
            style = f"out={angle - 32},in={angle + 32},looseness=6"
        else:
            bend = 10 if {agent, target} == {1, 3} else 18
            style = f"bend left={bend}"
        yield rf"\draw[go] ({agent}) to[{style}] ({target});"
    yield r"\end{scope}"


def next_arrow(example, history, count):
    """Label the arrow to the next panel with the pair about to swap."""
    time = example.insertions[count]
    a, b = sorted(pair_at(example, history, time))
    left = count * PANEL_WIDTH + len(example.edges) * TIME_STEP + 0.42
    right = (count + 1) * PANEL_WIDTH - 0.42
    y = -2.5 * ROW_HEIGHT
    return (
        r"\draw[cut] (%.2f,%.3f) -- node[above,font=\footnotesize,inner sep=3pt] "
        r"{$\{%d,%d\}$} (%.2f,%.3f);" % (left, y, a, b, right, y)
    )


def picture(example):
    yield HEADER
    for count in range(len(example.insertions) + 1):
        history = example.history(count)
        newest = example.insertions[count - 1] if count else None
        yield r"\begin{scope}[xshift=%.2fcm]" % (count * PANEL_WIDTH)
        # In the paper example the three initial meetings need no insertions.
        # Each later mark disappears when a crossing takes its place.
        if example == PAPER:
            for edge in range(1, len(START)):
                yield from meeting_ring(0, edge)
            for time in example.insertions[count:]:
                yield from meeting_ring(time + 0.5, example.edges[time])
        yield from draw_schedule(example, history, newest)
        pair = pair_at(example, history, newest) if newest is not None else ()
        yield from draw_cycles(example, history[-1], pair)
        yield r"\end{scope}"
        if count < len(example.insertions):
            yield next_arrow(example, history, count)
    yield r"\end{tikzpicture}"


if __name__ == "__main__":
    print("\n".join(picture(choose_example())))
