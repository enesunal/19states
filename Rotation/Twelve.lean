import Rotation.Readout
import Rotation.Tests
import Rotation.Eleven
/-!
A twelve-terminal separation of the structural states. The levels and flag
give direct tests for the thirteen records. For a collision with the clean
terminal, exchange the two siblings. This forces the competitor to have
the same total in both orders, with no unknown offset.
-/
namespace Rotation.Finite
open Layout

set_option maxRecDepth 14000
set_option maxHeartbeats 8000000

variable {α : Type} {M : Machine α} {a b : Key} {s : α} {u v : Int} {N : Nat}

def swapped (N : Nat) (a b : Key) (p : Route) : Bool :=
  active a b && active b a &&
    match measured N (merged a b) (merged b a) p with
    | none => false
    | some z => z != (fee b.q a.q : Int) - fee a.q b.q

theorem swapped_sound (ok : Through M N) {p} (h : swapped N a b p) :
    Different M a b := by
  intro s u v x y
  obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a₁,a₂⟩ := Bool.and_eq_true_iff.mp f
  have t : Twin M (M.step s s).1 (merged a b) (merged b a)
      ((fee b.q a.q : Int) - fee a.q b.q) := ⟨_,_,x.joined y a₁,y.joined x a₂,by omega⟩
  split at g
  · contradiction
  · rename_i z e
    exact (bne_iff_ne.mp g) (t.measure ok e).symm

def quick (i j : Q) : Bool :=
  if i == 1 && j == 2 then separates 12 (start i) (start j) [R 4] [R 15,R 3]
  else if i == 3 && j == 4 then separates 12 (start i) (start j) [L 2] [L 17,L 1]
  else if i == 5 then swapped 12 (start i) (start j) (Coordinates.closeSwap j)
  else separates 12 (start i) (start j) Coordinates.base (Coordinates.contrast i j)

theorem quick_sound (ok : Through M 12) {i j : Q} (h : quick i j) :
    Different M (start i) (start j) := by
  unfold quick at h
  split at h
  · exact separates_sound ok h
  · split at h
    · exact separates_sound ok h
    · split at h
      · exact swapped_sound ok h
      · exact separates_sound ok h

theorem quick_table : ∀ i j : Q, rim i = rim j →
    i = j ∨ quick i j ∨ quick j i := by decide +kernel

theorem Hit.decode (lab : M.Labelled) (h : Hit M a s u) : M.decode s = rim a.q := by
  obtain ⟨x,p,rfl⟩ := h.occurs
  exact lab x _ p

theorem structural_distinct (lab : M.Labelled) (ok : Through M 12) :
    Function.Injective (labelOf M) := by
  intro i j same
  obtain ⟨_,x⟩ := initial M i
  obtain ⟨_,y⟩ := initial M j
  rw [same] at x
  have h := (x.decode lab).symm.trans (y.decode lab)
  rcases quick_table i j h with e | e | e
  · exact e
  · exact (quick_sound ok e x y).elim
  · exact (quick_sound ok e y x).elim

theorem structural_lower {bank : List α} (use : Uses M bank)
    (lab : M.Labelled) (ok : Through M 12) : 19 ≤ bank.length := by
  classical
  have nd : ((List.finRange 19).map (labelOf M)).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange 19).imp
      (fun h eq => h (structural_distinct lab ok eq)))
  have n := length_bound (ys := bank) nd (by
    intro s m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,x⟩ := initial M i
    exact x.member use)
  simpa using n

theorem structural_failure {bank : List α} (use : Uses M bank)
    (lab : M.Labelled) (small : bank.length < 19) :
    ∃ p n, contract (layout p) = layout p ∧ front (layout p) ≤ 12 ∧
      Minimum Sync refresh p n ∧ M.value (layout p) ≠ (n : Int) :=
  counterexample (fun ok => Nat.not_le.mpr small (structural_lower use lab ok))

/-- The least terminal cutoff forcing all nineteen structural labels. -/
theorem structural_threshold (n : Nat) :
    (∀ {β : Type} (A : Machine β) names, Uses A names → A.Labelled →
      Through A n → 19 ≤ names.length) ↔ 12 ≤ n := by
  constructor
  · intro h
    by_cases e : 12 ≤ n
    · exact e
    · obtain ⟨use,len,lab,ok,_⟩ := Truncated.passes_eleven
      have := h _ _ use lab (ok.restrict (by omega))
      omega
  · intro e _ _ _ use lab ok
    exact structural_lower use lab (ok.restrict e)

end Rotation.Finite
