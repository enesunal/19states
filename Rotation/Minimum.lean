import Rotation.Upper
namespace Rotation
open Layout
variable {x y z t : Layout} {a b : Bool} {h : H}

variable {α : Type} (M : Machine α)

def passes := ∀ i u, useCol i u → M.value (test i u) = (amount i u : Int)
def nameAt (i : Q) := M.label (sample i) (rim i)
def Uses (bank : List α) := ∀ x m, Occurs x m → M.label x m ∈ bank

theorem passes_of_accurate (acc : M.Accurate) : passes M := by
  intro i u use
  have ok := (row i).2.2.2.2 u use
  obtain ⟨n,d,v⟩ := acc _ ok.1
  rw [v,unique d (exact_distance _),ok.2.2.1]

theorem forced_same (pass : passes M) {i j} (marksEq : rim i = rim j)
    (same : nameAt M i = nameAt M j) : i = j := by
  by_cases ne : i = j
  · exact ne
  obtain ⟨u,si,sj,bad⟩ := distinguish i j ne marksEq
  have diff (k) (pi : useCol i k) (pj : useCol j k) :
      (amount i k : Int) - amount j k =
      (M.run (sample i) (rim i)).2 - (M.run (sample j) (rim j)).2 := by
    have a := ((row i).2.2.2.2 k pi).2.1
    have b := ((row j).2.2.2.2 k pj).2.1
    rw [← marksEq] at b
    have p := M.same_context (p := probe (rim i) k)
      ((row i).2.1.trans (row j).2.1.symm) ((row i).2.2.1.trans (row j).2.2.1.symm)
      (by rw [a,b]; unfold nameAt at same; rw [← marksEq] at same; exact same)
    rw [a,b] at p
    rw [← pass i k pi,← pass j k pj]
    unfold test
    rw [← marksEq]
    exact p
  have one := diff 0 (row i).1 (row j).1
  have two := diff u si sj
  omega

theorem forced (tags : M.Labelled) (pass : passes M) : Function.Injective (nameAt M) := by
  intro i j same
  have marksEq := (tags _ _ (occurs_probe i)).symm.trans
    ((congrArg M.decode same).trans (tags _ _ (occurs_probe j)))
  exact forced_same M pass marksEq same

theorem length_bound [DecidableEq α] {xs ys : List α} (nd : xs.Nodup)
    (incl : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨no,ok⟩ := List.nodup_cons.mp nd
    have mem := incl a (by simp)
    have h := ih (ys := ys.erase a) ok (by
      intro x hx
      have d : x ≠ a := fun e => no (e ▸ hx)
      exact (List.mem_erase_of_ne d).mpr (incl _ (by simp [hx])))
    rw [List.length_erase_of_mem mem] at h
    have pos := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

theorem lower (bank : List α) (uses : Uses M bank)
    (tags : M.Labelled) (pass : passes M) : 19 ≤ bank.length := by
  classical
  have nd : ((List.finRange 19).map (nameAt M)).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange 19).imp
      (fun h eq => h (forced M tags pass eq)))
  have res := length_bound (ys := bank) nd (by
    intro x mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact uses _ _ (occurs_probe i))
  simpa using res

theorem exactly_nineteen :
    machine.Correct ∧ Uses machine (List.finRange 19) ∧
    (∀ i, ∃ x m, Occurs x m ∧ machine.label x m = i) ∧
    (∀ {β : Type} (N : Machine β) bank,
      Uses N bank → N.Correct → 19 ≤ bank.length) :=
  ⟨upper,fun _ _ _ => List.mem_finRange _,reachable,
    fun N bank uses ok => lower N bank uses ok.1 (passes_of_accurate N ok.2)⟩

theorem smaller_fails (bank : List α) (uses : Uses M bank)
    (tags : M.Labelled) (small : bank.length < 19) :
    ∃ i u p n, useCol i u ∧ layout p = test i u ∧ contract (layout p) = layout p ∧
      front (layout p) ≤ 14 ∧ Minimum Sync refresh p n ∧ M.value (layout p) ≠ (n : Int) := by
  have fail : ¬ passes M := fun ok => Nat.not_le.mpr small (lower M bank uses tags ok)
  unfold passes at fail
  obtain ⟨i,bad⟩ := Decidable.not_forall.mp fail
  obtain ⟨u,wrong⟩ := Decidable.not_forall.mp bad
  have use : useCol i u := by
    cases e : useCol i u with
    | true => rfl
    | false => exact (wrong (by simp [e])).elim
  obtain ⟨p,layoutEq⟩ := realized (test i u)
  have ok := (row i).2.2.2.2 u use
  refine ⟨i,u,p,amount i u,use,layoutEq,?_,?_,?_,?_⟩
  · rw [layoutEq]; exact ok.1
  · rw [layoutEq]; exact ok.2.2.2
  · apply (distance_iff ..).mp
    rw [layoutEq,← ok.2.2.1]
    exact exact_distance _
  · rw [layoutEq]; exact fun e => wrong (fun _ => e)
end Rotation
