# Replaying the companion

Run from a clean checkout with Python 3.10 or later. Keep temporary outputs outside the tree. The exact checks require no third-party Python packages. All project data are plain text.

## Quick check

```sh
python3 -B replay.py --quick
```

[replay.py](replay.py) compares the exact file set and [SHA-256 inventory](SHA256SUMS) before and after running, excluding the inventory itself, Git, Lake and Python cache directories. It also compares pinned Lean and Mathlib versions, rejects eight file mutations in temporary copies and runs [examples.py](checks/examples.py). This must reproduce [examples.log](records/examples.log). The mutations zero five different files, delete a module, add an extra module and duplicate a digest line. Optimization flags are rejected. The manifest detects accidental changes relative to a trusted copy. It does not authenticate itself.

## Compilation and kernel replay

Install elan and the toolchain in [lean-toolchain](lean-toolchain). Use the shipped [Lake configuration](lakefile.toml) and [manifest](lake-manifest.json) with Mathlib v4.34.1 at d13f23b723b8a846827a245b89c10fc7d3f11612 and eight pinned transitive packages. Provision them before offline use. On a machine with access to the dependencies, the setup command is

```sh
lake exe cache get
```

The one-command replay in that checkout is

```sh
lake env python3 -B replay.py
```

A prepared offline installation may instead supply the absolute dependency directories in LEAN_PATH and the corresponding toolchain on PATH, then run `python3 -B replay.py`. Use the pinned dependency artifacts only. No project objects belong in the dependency path. The recorded run used this offline mode on Linux x86-64, Python 3.12.11 and Lean commit 5045d0056413266e57c625dcd7c365b10e377c52. It used prebuilt libraries. The script checks the Lean executable version and the revision in the manifest. It does not independently reconstruct Mathlib from source or certify the provenance of prebuilt libraries.

The [kernel driver](checks/kernel.py) checks the complete [order of modules](modules.txt) against the source set. A source screen rejects placeholders, explicit axiom declarations and selected mechanisms for bypassing ordinary elaboration. It is a convenience check. The substantive checks are a fresh compilation of every source with warnings fatal, the endpoint audit, and a separate `leanchecker -v` replay of each of the 51 modules. The driver copies only the sources into a clean temporary tree. It removes the local project build directory from the dependency search path. Ensure adequate disk and memory for Mathlib. Compilation and replay are serial across modules. Setting `LENGTHS_JOBS` to a larger number runs that many modules at once, in an order that respects the imports. The output is the same. Each job loads Mathlib and can need several gigabytes of memory.

The [Lean record](records/kernel.log) includes the compiler version, each build, the audit and each kernel replay. The runner compares every output line after the platform-dependent version banner. It checks the Lean revision separately. The expected last line of a full run is `PASS complete replay`. Using only Lake's ordinary build omits the independent replay and examples.

## Interpreting the checks

[LengthsAudit.lean](LengthsAudit.lean) runs Lean's transitive axiom collection on 33 roots, permitting only propositional extensionality, classical choice and quotient soundness. It also follows the used constants in the project's Flow modules, checking 1179 reachable declarations in this version and requiring key links to occur in their union. The traversal does not count Mathlib declarations or prove that every lemma is used by every root. The two reports are distinct. The statements and residual written steps are in [PROOFS.md](PROOFS.md).

The diagnostic examples can also run directly with `python3 -B checks/examples.py`. Their 13 fault cases include an invalid row arity, a repeated column color, a wrong terminal count, a fractional or ineligible cell, violations of each of the three marginal equations, an unsatisfied input, a mismatched input length and three unsatisfiable fixed-length attempts. Altering the middle projection preserves the row totals. Altering the last projection preserves both earlier totals. All arithmetic is integral or rational. No test searches over protocols.
