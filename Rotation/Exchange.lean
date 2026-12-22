import Rotation.Packing

/-!
The passive-active witness X = DC and either opposite witness Y = C or
Y = CD have alternating seams. Swap X and Y throughout a fixed bracketing.
If the two labels coincide, every internal transition is unchanged, and
the two sums of atom charges agree because the multiplicities agree.
Four bracketings produce four incompatible reference offsets.
-/
namespace Rotation.Finite
open Layout

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

inductive Pattern where
  | single
  | right
  | inside
  | double
  deriving DecidableEq

def bracket {β : Type} (f : β → β → β) (x y : β) : Pattern → β
  | .single => f x y
  | .right => f x (f y (f x y))
  | .inside => f x (f (f y x) y)
  | .double => f (f x y) (f x y)

def delta : Pattern → Int
  | .single => 0
  | .right => 1
  | .inside => -1
  | .double => 3

def opposite (b : Bool) : Q := if b then 4 else 3
def back (b : Bool) : Key := ⟨if b then 6 else 7,8⟩
def root : Key := ⟨0,8⟩

def forward (b : Bool) := bracket node (fragment 2) (fragment (opposite b))
def reverseOrder (b : Bool) := bracket node (fragment (opposite b)) (fragment 2)

local instance (a : Key) (z : Layout) : Decidable (Fits a z) := by
  have h : Fits a z ↔ (contract z = z ∧ front z ≤ a.n ∧
      (l a.q → first z) ∧ (r a.q → last z) ∧
      (clean z → idle a.q) ∧ lab z (l a.q) (r a.q) = a.q) :=
    ⟨fun ⟨hc,n,p,w,e⟩ => ⟨hc,n,p.left,p.right,w,e⟩,
     fun ⟨hc,n,f,g,w,e⟩ => ⟨hc,n,⟨f,g⟩,w,e⟩⟩
  exact decidable_of_iff _ h.symm

theorem swap_data (b : Bool) (k : Pattern) :
    Fits root (forward b k) ∧ Fits (back b) (reverseOrder b k) ∧
    (cost (reverseOrder b k) (l (back b).q) (r (back b).q) : Int) -
      cost (forward b k) (l root.q) (r root.q) = delta k := by
  cases b <;> cases k <;> decide +kernel

variable {α : Type} {M : Machine α} {b : Bool}

theorem balance (M : Machine α) (x y : α × Int) (e : x.1 = y.1) (k : Pattern) :
    bracket M.combine x y k = bracket M.combine y x k := by
  cases k <;> simp only [bracket,Machine.combine,e,Prod.mk.injEq] <;> exact ⟨trivial,by omega⟩

theorem swap_run (e : labelOf M 2 = labelOf M (opposite b)) (k : Pattern) :
    M.run (forward b k) (rim root.q) = M.run (reverseOrder b k) (rim (back b).q) := by
  have h := balance M (M.run (fragment 2) (rim 2))
    (M.run (fragment (opposite b)) (rim (opposite b))) e k
  cases b <;> cases k <;> exact h

def swapView (b : Bool) (k : Pattern) : View := ⟨back b,some (root,delta k)⟩

theorem swap_reach (e : labelOf M 2 = labelOf M (opposite b)) (k : Pattern) :
    ∃ s, Has M 0 s (swapView b k) := by
  obtain ⟨f,g,p⟩ := swap_data b k
  obtain ⟨a,z,h⟩ : ∃ a z, M.run (forward b k) (rim root.q) = (a,z) := ⟨_,_,rfl⟩

  have h' := (swap_run e k).symm.trans h
  refine ⟨a,z-cost (forward b k) (l root.q) (r root.q),
    z-cost (reverseOrder b k) (l (back b).q) (r (back b).q),
    ⟨_,f,?_⟩,⟨_,g,?_⟩,?_⟩
  · rw [h]; exact Prod.ext rfl (by simp; omega)
  · simp only [swapView]; rw [h']; exact Prod.ext rfl (by simp; omega)
  · omega

def swapSet (b : Bool) : List View :=
  [.single,.right,.inside,.double].map (swapView b) ++
    ([5,6,7,8,9,10,11,12,13,14,15,16,17,18].erase (back b).q).map plain

theorem swap_checked : ∀ b, (swapSet b).length == 17 && clique [] (swapSet b) := by
  decide +kernel

theorem opposite_lower {bank : List α} (use : Uses M bank) (ok : Through M 14)
    (e : labelOf M 2 = labelOf M (opposite b)) : 17 ≤ bank.length := by
  refine enough (d := 0) ok (by simp [Known]) use ?_ (swap_checked b)
  intro t m
  rcases List.mem_append.mp m with h | h
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    exact swap_reach e k
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨_,plain_reach M 0 i⟩

end Rotation.Finite
