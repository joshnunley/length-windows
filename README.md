# Feasible block lengths in three-pair undirected networks

Verification companion for the manuscript by Joshua Nunley. Release 2.0.0 accompanies version 2 of the paper. Version 1 of the paper cites [release 1.0.0](https://github.com/joshnunley/length-windows/tree/v1.0.0). The paper studies exact recovery at prescribed integer demands with arbitrary deterministic interaction on a fixed schedule. A shared unit edge has a product alphabet budget of 2^m over both directions. In the balanced layered class every successful protocol gives an integer table with margins scaled by m. A table gives a three-round routing.

Start with the [statement map](PROOFS.md) and [replay instructions](VERIFY.md). The entire development uses Lean 4.34.1 and Mathlib. Small independent examples use only Python's standard library.

```sh
python3 -B replay.py --quick
# After installing the pinned dependencies
lake env python3 -B replay.py
```

The numbered results are stated in the terms of the paper in [Statements.lean](Flow/Statements.lean) and in the modules it imports: feasibility under any fixed schedule on a simple undirected graph, with order, degrees, diameter, pathwidth and maximum rate. The [audit](LengthsAudit.lean) checks named dependencies and axioms. [Reference logs](records/) document the results. No numerical experiment supplies a theorem premise.

The Lean results cover Theorems 1, 3 and 4, Lemmas 5 and 6, Propositions 7 and 8, and the mathematical content of Theorem 2. Running times and the statements about complexity classes as such use the written proofs, as listed in the [statement map](PROOFS.md). The formalization concerns exact finite schedules. It gives no general statement about coding advantage at other rates.

OpenAI Codex developed the mathematics, verification and manuscript under the author's direction. Claude (Anthropic) formalized the numbered results in the terms of the paper in Lean (22 of 51 modules), working from written proofs by OpenAI Codex, which also wrote the remaining modules.
