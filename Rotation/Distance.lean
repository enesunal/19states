import Rotation.Descent
namespace Rotation
open Layout
variable {x y z t : Layout} {a b : Bool} {h : H}

inductive Path {α : Type} (R : α → α → Prop) : α → α → Nat → Prop where
  | stop (u : α) : Path R u u 0
  | step {u v w : α} {n : Nat} : R u v → Path R v w n → Path R u w (n+1)
def Best {α : Type} (R : α → α → Prop) (P : α → Nat) (u : α) :=
  ∀ v n, Path R u v n → P u ≤ P v
def Minimum {α : Type} (R : α → α → Prop) (P : α → Nat) (u : α) (k : Nat) :=
  (∃ v, Path R u v k ∧ Best R P v) ∧ ∀ v n, Path R u v n → Best R P v → k ≤ n
abbrev Distance := Minimum Turn price

theorem path_bounds {k} (p : Path Turn x y k) :
    floorSize x = floorSize y ∧ score x ≤ score y + k := by
  induction p with
  | stop => exact ⟨rfl,Nat.le_refl _⟩
  | step e _ ih =>
    have h := (bound e (outside _) (root_v _)).1
    rw [root_w,root_w] at h
    exact ⟨e.floor.trans ih.1,by omega⟩

theorem attain (x) : ∃ y, Path Turn x y (score x) ∧ score y = 0 := by
  suffices ∀ n x, score x = n → ∃ y, Path Turn x y n ∧ score y = 0 from this _ x rfl
  intro n
  induction n with
  | zero => exact fun x h => ⟨x,.stop _,h⟩
  | succ n ih =>
    intro x h
    obtain ⟨z,e,k⟩ := decrease x (by omega)
    obtain ⟨y,p,v⟩ := ih z (by omega)
    exact ⟨y,.step e p,v⟩

theorem best_stop (x) : Best Turn price x ↔ score x = 0 := by
  rw [stop_iff]
  have := floor_bound x
  constructor
  · intro low
    obtain ⟨y,p,t⟩ := attain x
    have a := low y _ p
    unfold price at a
    have b := (path_bounds p).1
    have c := (stop_iff y).mp t
    omega
  · intro t y k p
    have b := (path_bounds p).1
    have c := floor_bound y
    unfold price
    omega

theorem exact_distance (x) : Distance x (score x) := by
  obtain ⟨y,p,s⟩ := attain x
  refine ⟨⟨y,p,(best_stop y).mpr s⟩,?_⟩
  intro z n q b
  have := (path_bounds q).2
  rw [(best_stop z).mp b] at this
  omega

theorem unique {α} {R : α → α → Prop} {P : α → Nat} {u i j}
    (a : Minimum R P u i) (b : Minimum R P u j) : i = j := by
  obtain ⟨⟨x,p,e⟩,l⟩ := a
  obtain ⟨⟨y,q,f⟩,r⟩ := b
  exact Nat.le_antisymm (l _ _ q f) (r _ _ p e)

theorem contract_eq (x) : first (contract x) = first x ∧ last (contract x) = last x ∧
    clean (contract x) = clean x ∧ contract (contract x) = contract x ∧
    ∀ a b, lab (contract x) a b = lab x a b ∧ cost (contract x) a b = cost x a b := by
  induction x with
  | c | d => exact ⟨rfl,rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩
  | node x y ih jh =>
    rw [contract]
    split
    · next e =>
      have k := ends (x := node x y) e
      exact ⟨k.1.symm,k.2.1.symm,e.symm,rfl,fun a b =>
        ⟨(pure_run (x := node x y) e a b).1.symm,(pure_run (x := node x y) e a b).2.symm⟩⟩
    · next e =>
      refine ⟨ih.1,jh.2.1,?_,?_,?_⟩
      · simp only [clean,ih.2.2.1,jh.2.2.1]
      · rw [contract,ih.2.2.1,jh.2.2.1,ite_eq_right e,ih.2.2.2.1,jh.2.2.2.1]
      · intro a b
        simp only [lab,cost,gap,ih.2.1,jh.1,(ih.2.2.2.2 _ _).1,(ih.2.2.2.2 _ _).2,
          (jh.2.2.2.2 _ _).1,(jh.2.2.2.2 _ _).2,and_self]
end Rotation
