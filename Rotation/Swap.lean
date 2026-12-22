import Rotation.Twists

/-!
The twist obstruction on pairs of snapshots. The terminal gaps concern
the input, just as in the rotation-only problem. The minimum ranges over
all routes with synchronized rotations and twists, each of unit cost.
-/
namespace Rotation.Swap
open Layout

inductive SyncTwist : Input → Input → Prop where
  | root (u v) : SyncTwist (glue u v) (glue v u)
  | left {u v w} : SyncTwist u v → SyncTwist (glue u w) (glue v w)
  | right {u v w} : SyncTwist u v → SyncTwist (glue w u) (glue w v)

def Action (p q : Input) := Sync p q ∨ SyncTwist p q

variable {p q : Input} {x y : Layout} {n : Nat}

theorem SyncTwist.project (e : SyncTwist p q) : Twist (layout p) (layout q) := by
  induction e with
  | root => exact .root ..
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Twist.lift (e : Twist x y) (a : layout p = x) :
    ∃ q, SyncTwist p q ∧ layout q = y := by
  induction e generalizing p with
  | root =>
    obtain ⟨_,_,rfl,rfl,rfl⟩ := unpack a
    exact ⟨_,.root ..,rfl⟩
  | left _ ih =>
    obtain ⟨_,_,rfl,u,rfl⟩ := unpack a
    obtain ⟨_,s,rfl⟩ := ih u
    exact ⟨_,.left s,rfl⟩
  | right _ ih =>
    obtain ⟨_,_,rfl,rfl,v⟩ := unpack a
    obtain ⟨_,s,rfl⟩ := ih v
    exact ⟨_,.right s,rfl⟩

theorem Action.project (e : Action p q) : Move (layout p) (layout q) :=
  e.imp Sync.project SyncTwist.project

theorem Move.lift (e : Move x y) (a : layout p = x) : ∃ q, Action p q ∧ layout q = y := by
  rcases e with t | t
  · obtain ⟨q,h,b⟩ := t.lift a
    exact ⟨q,.inl h,b⟩
  · obtain ⟨q,h,b⟩ := t.lift a
    exact ⟨q,.inr h,b⟩

theorem project (s : Path Action p q n) : Path Move (layout p) (layout q) n := by
  induction s with
  | stop => exact .stop _
  | step e _ ih => exact .step e.project ih

theorem liftPath (s : Path Move x y n) (a : layout p = x) :
    ∃ q, Path Action p q n ∧ layout q = y := by
  induction s generalizing p with
  | stop => exact ⟨p,.stop _,a⟩
  | step e _ ih =>
    obtain ⟨_,u,v⟩ := e.lift a
    obtain ⟨_,s,rfl⟩ := ih v
    exact ⟨_,.step u s,rfl⟩

theorem best_iff (p) : Best Move price (layout p) ↔ Best Action refresh p := by
  constructor
  · exact fun low _ _ s => low _ _ (project s)
  · intro low _ _ s
    obtain ⟨_,u,rfl⟩ := liftPath s rfl
    exact low _ _ u

theorem distance_iff (p n) : Distance (layout p) n ↔ Minimum Action refresh p n := by
  constructor
  · rintro ⟨⟨_,s,e⟩,b⟩
    obtain ⟨_,u,rfl⟩ := liftPath s rfl
    exact ⟨⟨_,u,(best_iff _).mp e⟩, fun _ _ w f => b _ _ (project w) ((best_iff _).mpr f)⟩
  · rintro ⟨⟨_,s,e⟩,b⟩
    refine ⟨⟨_,project s,(best_iff _).mpr e⟩,?_⟩
    intro _ _ w f
    obtain ⟨_,u,rfl⟩ := liftPath w rfl
    exact b _ _ u ((best_iff _).mp f)

variable {α : Type} (M : Machine α)

def Accurate := ∀ x, contract x = x → ∃ n, Distance x n ∧ M.value x = (n : Int)
def Pass (i : Nat) := M.value (probe i) = 0 ∧ M.value (test i) = (answer i : Int)
def message (i : Nat) := M.label (probe i) outsideMarks

/-- When a probe is used alone its output is zero, so its accumulated
charge is the negative of its final adjustment. The same marks occur
inside the one fixed context. Its output now depends on the label alone. -/
theorem response (i : Nat) (e : M.value (probe i) = 0) :
    M.value (test i) =
      (M.run c outsideMarks).2 - M.finish (message M i) +
      (M.step (M.label c outsideMarks) (message M i)).2 +
      M.finish (M.step (M.label c outsideMarks) (message M i)).1 := by
  have gap0 : gap c (probe i) = false := by simp [gap,(probe_data i).2.1]
  have charge : (M.run (probe i) outsideMarks).2 = - M.finish (message M i) := by
    unfold Machine.value at e
    unfold message
    omega
  unfold test Machine.value Machine.label
  simp only [Machine.run,gap0,Machine.combine]
  change (M.run c outsideMarks).2 + (M.run (probe i) outsideMarks).2 + _ + _ = _
  rw [charge,Int.sub_eq_add_neg]
  rfl

theorem distinct_depths {i j} (a : Pass M i) (b : Pass M j)
    (same : message M i = message M j) : i = j := by
  have eq := a.2
  rw [response M i a.1,same,← response M j b.1,b.2] at eq
  unfold answer at eq
  split at eq <;> split at eq <;> omega

variable {M} {bank : List α}

theorem count_messages (use : Uses M bank) (k : Nat)
    (ok : ∀ i, i < k → Pass M i) : k ≤ bank.length := by
  classical
  let f : Fin k → α := fun i => message M i.val
  have inj : Function.Injective f := by
    intro i j h
    exact Fin.ext (distinct_depths M (ok i i.isLt) (ok j j.isLt) h)
  let names := (List.finRange k).map f
  have nd : names.Nodup := (List.nodup_finRange k).map _ (fun _ _ ne eq => ne (inj eq))
  have h := length_bound (ys := bank) nd (by
    intro x mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact use _ _ ⟨[],(probe_data i).1,rfl⟩)
  simpa [names] using h

theorem fails_pair (use : Uses M bank) : ∃ i, i ≤ bank.length ∧ ¬ Pass M i := by
  apply Classical.byContradiction
  intro h
  have ok : ∀ i, i < bank.length + 1 → Pass M i := by
    intro i hi
    apply Classical.byContradiction
    intro bad
    exact h ⟨i,by omega,bad⟩
  have := count_messages use _ ok
  omega

/-- The counterexample is a real snapshot pair. For b labels, the fixed
family has 2(b+1) tests, each with at most b+2 contracted terminals. -/
theorem finite_obstruction (use : Uses M bank) :
    ∃ i, i ≤ bank.length ∧ ∃ p n, (layout p = probe i ∨ layout p = test i) ∧
      contract (layout p) = layout p ∧ front (layout p) ≤ bank.length + 2 ∧
      Minimum Action refresh p n ∧ M.value (layout p) ≠ (n : Int) := by
  obtain ⟨i,hi,bad⟩ := fails_pair use
  refine ⟨i,hi,?_⟩
  by_cases zero : M.value (probe i) = 0
  · obtain ⟨p,h⟩ := realized (test i)
    refine ⟨p,answer i,.inr h,?_,?_,(distance_iff ..).mp ?_,?_⟩
    · rw [h]; exact (test_data i).1
    · rw [h,(test_data i).2]; omega
    · rw [h]; exact test_exact _
    · rw [h]; exact fun e => bad ⟨zero,e⟩
  · obtain ⟨p,h⟩ := realized (probe i)
    refine ⟨p,0,.inl h,?_,?_,(distance_iff ..).mp ?_,?_⟩
    · rw [h]; exact (probe_data i).1
    · rw [h,(probe_data i).2.2.2]; omega
    · rw [h]; exact probe_exact _
    · simpa [h] using zero

/-- There is no endpoint recovery hypothesis. Even distance alone
requires unboundedly many occurring labels in this additive interface. -/
theorem no_finite_bank (use : Uses M bank) : ¬ Accurate M := by
  intro ok
  obtain ⟨_,_,p,n,_,fixed,_,dist,bad⟩ := finite_obstruction use
  obtain ⟨_,other,e⟩ := ok _ fixed
  rw [unique other ((distance_iff ..).mpr dist)] at e
  exact bad e

end Rotation.Swap
