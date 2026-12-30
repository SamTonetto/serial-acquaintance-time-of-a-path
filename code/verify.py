# SPDX-FileCopyrightText: 2026 Sam Tonetto
# SPDX-License-Identifier: MIT

"""Reproduce the computations and check the diagrams against the LaTeX source."""

import os
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path


CODE = Path(__file__).resolve().parent
PAPER = CODE.parent / "serial-acquaintance-time-of-a-path.tex"

# For each order n, the number of connected graphs up to isomorphism
# and the number attaining equality in (1).
EXPECTED_GRAPHS = {
    2: (1, 1),
    3: (2, 2),
    4: (6, 5),
    5: (21, 13),
    6: (112, 57),
}


def run_python(script, *options, capture=False):
    """Use the current interpreter, with assertions enabled and no bytecode files."""
    command = [sys.executable, "-E", "-B", str(CODE / script), *options]
    if capture:
        return subprocess.check_output(command, text=True)
    subprocess.run(command, check=True)


def check_figures():
    """Match the two Figure 1 panels and the whole of Figure 2, in order."""
    source = PAPER.read_text(encoding="utf-8")
    first = run_python("figure.py", "--2134", capture=True)
    second = run_python("figure2.py", "--2134", capture=True)

    # The generator labels each panel with a comment giving its final order.
    # The paper includes the drawing below that comment, with its own heading.
    panels = first.split("%% ends ")[1:]
    if len(panels) != 2:
        raise ValueError("Expected two panels for Figure 1")

    position = 0
    for number, panel in enumerate(panels, start=1):
        drawing = panel.partition("\n")[2].strip()
        start = source.find(drawing, position)
        if not drawing or start == -1:
            raise ValueError(f"Figure 1, panel {number}, differs from the generated diagram")
        position = start + len(drawing)

    if not second.strip() or second.strip() not in source[position:]:
        raise ValueError("Figure 2 differs from the generated diagram")
    print("Both figures match the LaTeX source.", flush=True)


def check_graph_order(binary, n):
    """Count the detailed rows independently of the C++ program's summary."""
    output = subprocess.check_output([binary, str(n), "--all"], text=True)
    *rows, summary = output.splitlines()
    print(summary)

    total = len(rows)
    tight = sum(row.endswith(" TIGHT") for row in rows)
    if (total, tight) != EXPECTED_GRAPHS[n]:
        raise ValueError(f"Unexpected counts for n={n}: {tight} of {total} graphs")
    if not summary.startswith(f"n={n} graphs {total} violations 0 tight {tight} "):
        raise ValueError(f"Unexpected summary for n={n}: {summary}")
    return total, tight


def check_graphs():
    """Compile once, then run the enumeration separately for each graph order."""
    compiler = shlex.split(os.environ.get("CXX", "c++"))
    with tempfile.TemporaryDirectory() as directory:
        binary = str(Path(directory) / "graphs")
        flags = ["-std=c++17", "-O2", str(CODE / "graphs.cpp"), "-o", binary]
        subprocess.run(compiler + flags, check=True)

        total = tight = 0
        for n in EXPECTED_GRAPHS:
            count, equal = check_graph_order(binary, n)
            total += count
            tight += equal
    print(f"Equality in (1) holds for {tight} of {total} connected graphs.")


def main():
    check_figures()
    run_python("path6.py")
    run_python("check.py")
    check_graphs()


if __name__ == "__main__":
    main()
