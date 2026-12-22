import Rotation.Rules
namespace Rotation
inductive Layout where
  | c | d | node (x y : Layout)
  deriving DecidableEq, Repr
open Layout
def first : Layout → Bool
  | c => true
  | d => false
  | node x _ => first x
def last : Layout → Bool
  | c => true
  | d => false
  | node _ y => last y
def clean : Layout → Bool
  | c => true
  | d => false
  | node x y => clean x && clean y
def gap (x y : Layout) := last x && first y
def front : Layout → Nat
  | c | d => 1
  | node x y => if clean x && clean y then 1 else front x + front y
def price (x : Layout) := 2 * front x - 1
-- One more than the number of passive interior gaps.
def floorSize : Layout → Nat
  | c | d => 1
  | node x y => floorSize x + floorSize y - (gap x y).toNat
def contract : Layout → Layout
  | c => c
  | d => d
  | node x y => if clean x && clean y then c else node (contract x) (contract y)

variable {x y z : Layout} {a b : Bool}
theorem ends (e : clean x) : first x ∧ last x ∧ floorSize x = 1 ∧ front x = 1 := by
  induction x with
  | c => exact ⟨rfl,rfl,rfl,rfl⟩
  | d => cases e
  | node x y ih jh =>
    simp only [clean, Bool.and_eq_true] at e
    obtain ⟨p,q,u,_⟩ := ih e.1
    obtain ⟨s,t,v,_⟩ := jh e.2
    simp [first,last,floorSize,front,gap,p,q,s,t,u,v,e.1,e.2]

theorem floor_bound (x : Layout) : 1 ≤ floorSize x ∧ floorSize x ≤ front x := by
  induction x with
  | c | d => exact ⟨by decide,by decide⟩
  | node x y ih jh =>
    by_cases e : clean (node x y)
    · obtain ⟨_,_,p,q⟩ := ends e
      omega
    · simp only [clean] at e
      simp only [floorSize, front, ite_eq_right e]
      cases gap x y <;> simp [Bool.toNat] <;> omega

theorem packed (x y : Layout) :
    floorSize (node x y) = front (node x y) ↔ clean (node x y) ∨
    (gap x y = false ∧ floorSize x = front x ∧ floorSize y = front y) := by
  by_cases e : clean (node x y)
  · obtain ⟨_,_,p,q⟩ := ends e
    exact iff_of_true (p.trans q.symm) (.inl e)
  have l := floor_bound x
  have r := floor_bound y
  simp only [clean] at e
  simp only [clean,floorSize,front,e]
  cases gap x y <;> simp [Bool.toNat] <;> omega

inductive Turn : Layout → Layout → Prop where
  | fwd (x y z : Layout) : Turn (node (node x y) z) (node x (node y z))
  | bwd (x y z : Layout) : Turn (node x (node y z)) (node (node x y) z)
  | left {x y z : Layout} : Turn x y → Turn (node x z) (node y z)
  | right {x y z : Layout} : Turn y z → Turn (node x y) (node x z)

theorem Turn.ends (e : Turn x y) : first x = first y ∧ last x = last y := by
  induction e with
  | fwd | bwd => exact ⟨rfl,rfl⟩
  | left _ ih => exact ⟨ih.1,rfl⟩
  | right _ ih => exact ⟨rfl,ih.2⟩

theorem Turn.gl (e : Turn x y) (z) : gap x z = gap y z := by simp [gap,e.ends.2]
theorem Turn.gr (e : Turn x y) (z) : gap z x = gap z y := by simp [gap,e.ends.1]

theorem rotate_floor (x y z) : floorSize (node (node x y) z) = floorSize (node x (node y z)) := by
  have := floor_bound y
  simp only [floorSize, gap, first, last]
  cases last x && first y <;> cases last y && first z <;> simp [Bool.toNat] <;> omega

theorem Turn.floor (e : Turn x y) : floorSize x = floorSize y := by
  induction e with
  | fwd => exact rotate_floor ..
  | bwd => exact (rotate_floor ..).symm
  | left e ih => rw [floorSize,floorSize,e.gl,ih]
  | right e ih => rw [floorSize,floorSize,e.gr,ih]

structure Rim (x : Layout) (a b : Bool) : Prop where
  left : a → first x
  right : b → last x

theorem outside (x) : Rim x false false := ⟨by simp,by simp⟩
theorem Rim.parts (m : Rim (node x y) a b) : Rim x a (gap x y) ∧ Rim y (gap x y) b :=
  ⟨⟨m.left,fun h => (Bool.and_eq_true_iff.mp h).1⟩,⟨fun h => (Bool.and_eq_true_iff.mp h).2,m.right⟩⟩
theorem Turn.rim (e : Turn x y) (m : Rim x a b) : Rim y a b :=
  ⟨fun h => e.ends.1 ▸ m.left h, fun h => e.ends.2 ▸ m.right h⟩
end Rotation
