# The serial acquaintance time of a path

**Sam Tonetto** · [DOI 10.5281/zenodo.25772187](https://doi.org/10.5281/zenodo.25772187)

[Read the paper](serial-acquaintance-time-of-a-path.pdf) · [LaTeX source](serial-acquaintance-time-of-a-path.tex) · [Lean proof](lean/SerialAcquaintance.lean)

The LaTeX source is self-contained, including both TikZ figures and the
bibliography. Run commands from the folder containing this README unless
otherwise indicated.

## Licenses

Copyright © 2026 Sam Tonetto.

- **[CC BY 4.0](LICENSES/CC-BY-4.0.txt)** covers the paper, its LaTeX
  source, the figures and this README. When sharing the paper or adapting
  a figure, credit Sam Tonetto, identify the work, link to the
  [license](https://creativecommons.org/licenses/by/4.0/) and indicate any changes.
- **[MIT](LICENSES/MIT.txt)** covers the Python and C++ programs in
  `code/`, including the figure generators, and the Lean formalization and
  project configuration in `lean/`. Retain the copyright and permission
  notices when distributing copies or substantial portions of the code.

Third-party dependencies retain their own licenses.

## Reproduce the computations and figures

With Python 3.8 or later and a C++17 compiler, run

```sh
python3 code/verify.py
```

The Python scripts use the standard library. The driver compiles the C++
program in a temporary directory using `c++` or the compiler named by `CXX`.
It checks the following results.

| Paper | Source | Expected result |
| --- | --- | --- |
| Section 3 | [path6.py](code/path6.py) | Of $5^{10}$ sequences on $P_6$, 8,484 are complete. They end in 86 of the 120 arrangements satisfying the single-cycle condition. Just 24 schedules reverse the relative order of five of the six agents. |
| Section 4 | [graphs.cpp](code/graphs.cpp) | Of the 142 connected graphs on 2 to 6 vertices up to isomorphism, 78 attain equality in (1). |
| Figures 1 and 2 | [figure.py](code/figure.py) and [figure2.py](code/figure2.py) | The generated panels and cycle diagrams match the TikZ in the paper. Both generators use the option `--2134` for this example. |

The driver also runs [check.py](code/check.py), which tests small cases and
uses seeded random trials to check the insertion arguments. These are
supplementary checks. The proofs are in the paper and the Lean file.

To run only the exhaustive enumeration on six agents, use
`python3 code/path6.py`. It requires no C++ compiler.

To inspect the TikZ, run `python3 code/figure.py --2134` or
`python3 code/figure2.py --2134`. Both scripts use the schedules defined in
`figure.py` and print their output to the terminal.

### Inspect individual graphs

To see one row for each of the 112 connected graphs on six vertices, run
the following command **from the `code/` directory**. It assumes a Unix-like
shell and a C++17 compiler such as GCC or Clang.

```sh
c++ -std=c++17 -O2 graphs.cpp -o graphs && ./graphs 6 --all
```

Use any order from 2 to 6. The edge `02` joins vertices 0 and 2. Each row
gives $\mathrm{SAC}(G)$, $D(G)$ and the bound $D(G)-(n-1)$. The label
`TIGHT` indicates equality. At order six, omitting `--all` lists only the
57 graphs that attain equality. The summary counts all 112 graphs either way.
The total of 78 in Section 4 includes 21 more graphs on 2 to 5 vertices.

The program runs two breadth-first searches. The first records the fewest
swaps to reach each arrangement. The second also tracks which pairs have met,
including at the start. For each distinct ending of a shortest complete
schedule, the program checks the insertion bound against every target arrangement.

## Check the formal proof

The [Lean project](lean/SerialAcquaintance.lean) processes meetings in
reverse chronological order, as in the paper. With Git and Elan installed,
run the following in a shell.

```sh
cd lean
lake exe cache get
lake env lean SerialAcquaintance.lean
cd ..
```

If `lake env lean SerialAcquaintance.lean` finishes silently, Lean has
accepted the proofs.

The first run needs internet access to fetch Lean and the Mathlib packages
unless they are already installed. The [toolchain](lean/lean-toolchain) pins
Lean 4.34.0-rc2. The [Lake manifest](lean/lake-manifest.json) records the
exact revisions of Mathlib and its dependencies.

| Statement | Declarations in the namespace `SerialAcquaintance` |
| --- | --- |
| Theorem 2, the path formula | `SAC_pathGraph` |
| Theorem 3, insertions and the lower bound | `insert_swaps`, `swapDist_complete_le`, `swapDiam_le_SAC` |
| Theorem 5, the minimum of $n-c$ insertions | `min_insertions` |

The formalization omits the discussion following the proof of Theorem 2
in Section 3 and the results of Section 4.
