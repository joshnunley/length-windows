import Lengths

/-! Audit the dependencies of the exact finite block length theorem and of the numbered
results in the terms of the paper. -/
open Lean

run_cmd do
  let env ← getEnv
  let roots := [``FullCuts.exact_protocol_iff, ``FullCuts.compile, ``FullCuts.generate,
      ``FullCuts.spectrum_iff, ``FullCuts.multiples, ``FullCuts.network_threshold, ``FullCuts.sat_window,
      ``FullCuts.single_exception, ``FullCuts.compare_lengths, ``FullCuts.same_spectrum, ``FullCuts.first_bound, ``FullCuts.regularity, ``FullCuts.tail_test,
      ``FullCuts.compress_patterns,
      ``FullCuts.boolean_windows, ``FullCuts.rotation_graph, ``FullCuts.compile_narrow,
      ``FullCuts.membership_certificate, ``FullCuts.tail_certificate, ``FullCuts.containment_certificate,
      ``FullCuts.single_length, ``FullCuts.comparison, ``FullCuts.window_answers,
      ``FullCuts.narrow_answers, ``FullCuts.narrow_single, ``FullCuts.families,
      ``FullCuts.all_spectra_graph, ``FullCuts.multiples_graph, ``FullCuts.list_size,
      ``FullCuts.representation_size, ``FullCuts.three_cuts, ``FullCuts.shift_and_tail,
      ``FullCuts.atoms]
  let mut todo := roots
  for root in roots do
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
    logInfo m!"{root} depends on axioms {axioms}"
  let mut seen : NameSet := {}
  let mut mods := #[]
  let mut count : Nat := 0
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx]!
    unless (`Flow).isPrefixOf mod do continue
    unless mods.contains mod do mods := mods.push mod
    count := count + 1
    let c ← getConstInfo n
    for dep in c.getUsedConstantsAsSet do
      todo := dep :: todo
  for n in [``FullCuts.exact_protocol_iff, ``FullCuts.cartesian, ``FullCuts.saturated,
      ``FullCuts.Schedule.simulate, ``FullCuts.Plan.achieves_iff, ``FullCuts.compile,
      ``FullCuts.build_mul, ``SmallGrids.short, ``SmallGrids.split_large, ``ExactThree.row_basis, ``FullCuts.window,
      ``FullCuts.match_counts, ``FullCuts.separate_weights, ``FullCuts.bounded_tables,
      ``FullCuts.threshold_iff, ``FullCuts.readBits_onto, ``FullCuts.Built.graph,
      ``FullCuts.feasible_iff_grid, ``FullCuts.routes_iff, ``FullCuts.unit_feasible,
      ``FullCuts.Feasible.add, ``FullCuts.narrow_shift, ``FullCuts.dense_size,
      ``FullCuts.count_bound, ``FullCuts.Realizes.projects, ``FullCuts.Guess.projects] do
    unless seen.contains n do throwError "missing expected dependency {n}"
  logInfo m!"Checked {count} project declarations in modules {mods}"
