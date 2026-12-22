import Rotation.Probes
namespace Rotation
open Layout
variable {x y z t : Layout} {a b : Bool} {h : H}

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
theorem row : ∀ i, useCol i 0 ∧ first (sample i) ∧ last (sample i) ∧
    lab (sample i) (l i) (r i) = i ∧
    ∀ u, useCol i u → contract (test i u) = test i u ∧
      marks (probe (rim i) u) (sample i) = rim i ∧ score (test i u) = amount i u ∧
      front (test i u) ≤ 14 := by decide +kernel

theorem distinguish : ∀ i j, i ≠ j → rim i = rim j → ∃ u, useCol i u ∧ useCol j u ∧
    amount i 0 + amount j u ≠ amount j 0 + amount i u := by decide +kernel
end Rotation
