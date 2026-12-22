import Rotation
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Rotation Layout
open Lean Elab Command

-- One disagreement, with three clean terminals on its left and two on its right.
private def exampleTree := node c (node (node c (node (node c d) c)) c)
example : price exampleTree = 11 := by decide +kernel
example : score exampleTree = 5 := by decide +kernel
example : Distance exampleTree 5 := by
  have e : score exampleTree = 5 := by decide +kernel
  rw [← e]
  exact exact_distance _
example : score (node (node c c) c) = 0 := by decide +kernel

-- Count compatible ordered transitions and witness substitutions.
example : ((List.finRange 19).map fun i =>
    ((List.finRange 19).filter fun j => r i == l j).length).sum = 265 := by decide +kernel
example : ((List.finRange 19).map fun i =>
    ((List.finRange 8).filter (useCol i)).length).sum = 115 := by decide +kernel

example : Finite.certs.length = 42 := by decide +kernel

-- Exactly the same snapshot layout has two different optimum prices
-- depending on the moves permitted.
example : Distance (Swap.test 3) 0 := Swap.ordered_test 3
example : Swap.Distance (Swap.test 3) 4 := Swap.test_exact 3
example : Swap.Distance (Swap.test 0) 0 := Swap.test_exact 0
example : front (Swap.test 19) = 21 := (Swap.test_data 19).2

run_cmd do
  for decl in [``exact_distance, ``exact_minimum, ``contract_eq, ``exactly_nineteen, ``smaller_fails,
      ``Free.exactly_seventeen, ``Free.no_decoder, ``Finite.lower, ``Finite.smaller_fails,
      ``Truncated.passes_eleven, ``Finite.structural_failure, ``Finite.structural_threshold,
      ``Coordinates.records, ``Coordinates.represented, ``Coordinates.transitions,
      ``Coordinates.symmetry, ``Coordinates.profiles, ``Coordinates.all_partners,
      ``Coordinates.normalized, ``Coordinates.distinct, ``Coordinates.transfer_rule,
      ``Coordinates.readings, ``Swap.ordered_test, ``Swap.probe_exact, ``Swap.test_exact,
      ``Swap.distance_iff, ``Swap.distinct_depths, ``Swap.count_messages,
      ``Swap.finite_obstruction, ``Swap.no_finite_bank] do
    let deps ← collectAxioms decl
    for dep in deps do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "unexpected axiom {dep} in {decl}"
    logInfo m!"{decl} checked with {deps}"

example : Free.small.value (contract exampleTree) = 5 := by decide +kernel
example : ((List.finRange 19).map fun i =>
    ((List.finRange 19).filter (Free.allowed i)).length).sum = 260 := by decide +kernel

-- Two size-12 witnesses from Section 5.2. Context words act left to right.
namespace CutoffExamples
private def x9 := node (node c d) c
private def x12 := node (node c x9) x9
private def lr := node (node c x12) c
private def lrpl := node c (node lr (node c d))
private def lrqr := node (node (node d c) lr) c

example : lab x12 true true = 12 := by decide +kernel

private abbrev Readings (x : Layout) : Prop :=
  score x = 13 ∧ front x = 12 ∧ contract x = x ∧
  machine.value x = 13 ∧ Free.small.value x = 13 ∧
  Truncated.eighteen.value x = 12 ∧ Truncated.sixteen.value x = 12

private theorem check (x : Layout) (h : Readings x) : Readings x ∧ Distance x 13 :=
  ⟨h, h.1 ▸ exact_distance x⟩

example : Readings lrpl ∧ Distance lrpl 13 := check _ (by decide +kernel)
example : Readings lrqr ∧ Distance lrqr 13 := check _ (by decide +kernel)
end CutoffExamples
