import Rotation.Certificates
import Rotation.Exchange

/-!
Small counterexamples to distance-only machines. There is no decoder
hypothesis. Both internal charges and the root adjustment are unrestricted
signed integers, and only labels occurring on legal inputs are counted.
-/
namespace Rotation.Finite
open Layout

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def targets : List Q := [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]

def covers (i j : Q) :=
  apart (start i) (start j) ||
  excluded (certs.map Prod.fst) (start i) (start j) ||
  (i == 2 && (j == 3 || j == 4))

theorem coverage : targets.Pairwise (fun i j => covers i j = true) := by decide +kernel

variable {α : Type} {M : Machine α} {bank : List α}

theorem lower (use : Uses M bank) (ok : Through M 14) : 17 ≤ bank.length := by
  classical
  by_cases h : 17 ≤ bank.length
  · exact h
  have small := Nat.lt_of_not_ge h
  have kn := rows_sound ok (by simp [Known]) use small checked
  rw [List.append_nil] at kn
  have nd : (targets.map (labelOf M)).Nodup := by
    apply List.pairwise_map.mpr
    apply coverage.imp
    intro i j e same
    obtain ⟨_,a⟩ := initial M i
    obtain ⟨_,b⟩ := initial M j
    rw [same] at a
    simp only [covers,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at e
    rcases e with (p | p) | ⟨rfl,rfl | rfl⟩
    · exact apart_sound ok p a b
    · exact excluded_sound kn p a b
    · exact h (opposite_lower (b := false) use ok same)
    · exact h (opposite_lower (b := true) use ok same)
  have size := length_bound (ys := bank) nd (by
    intro s m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,hit⟩ := initial M i
    exact hit.member use)
  simpa [targets] using size

theorem smaller_fails (use : Uses M bank) (small : bank.length < 17) :
    ∃ p n, contract (layout p) = layout p ∧ front (layout p) ≤ 14 ∧
      Minimum Sync refresh p n ∧ M.value (layout p) ≠ (n : Int) := by
  exact counterexample (fun h => Nat.not_le.mpr small (lower use h))

end Rotation.Finite
