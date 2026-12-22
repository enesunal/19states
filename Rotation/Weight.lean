import Rotation.Score
namespace Rotation
open Layout
variable {x y z t : Layout} {a b : Bool} {h : H}

def weight (x a b h) := cost x a b + extra (lab x a b) h
def base (x y z a b) := cost x a (gap x y) + cost y (gap x y) (gap y z) + cost z (gap y z) b

theorem before_w (x y z a b h) :
    weight (node (node x y) z) a b h = base x y z a b +
    old (lab x a (gap x y)) (lab y (gap x y) (gap y z)) (lab z (gap y z) b) h := by
  simp only [weight,base,old,localFee,cost,lab,gap,last]
  omega
theorem after_w (x y z a b h) :
    weight (node x (node y z)) a b h = base x y z a b +
    new (lab x a (gap x y)) (lab y (gap x y) (gap y z)) (lab z (gap y z) b) h := by
  simp only [weight,base,new,localFee,cost,lab,gap,first]
  omega

theorem Turn.stable (e : Turn x y) (m : Rim x a b) : kind (lab x a b) = kind (lab y a b) := by
  induction e generalizing a b with
  | fwd x y z => exact (flips _ _ (joint m.parts.1) _ (joint ((Turn.fwd x y z).rim m).parts.2)).1
  | bwd x y z => exact (flips _ _ (joint ((Turn.bwd x y z).rim m).parts.1) _ (joint m.parts.2)).1.symm
  | left e ih => rw [lab,lab,← e.gl,kinds,kinds (lab _ _ _) _, ih m.parts.1]
  | right e ih => rw [lab,lab,← e.gr,kinds,kinds (lab _ _ _) _, ih m.parts.2]

theorem wLeft (m : Rim (node x y) a b) (v : valid (lab (node x y) a b) h) :
    let d := dl (lab x a (gap x y)) (lab y (gap x y) b) h
    valid (lab x a (gap x y)) d.1 ∧
      weight (node x y) a b h = weight x a (gap x y) d.1 + (cost y (gap x y) b + d.2) := by
  have f := transfer _ _ (joint m) h v
  refine ⟨f.1,?_⟩
  have eq := f.2.2.1
  unfold localFee at eq
  simp only [weight,cost,lab]
  omega

theorem wRight (m : Rim (node x y) a b) (v : valid (lab (node x y) a b) h) :
    let d := dr (lab x a (gap x y)) (lab y (gap x y) b) h
    valid (lab y (gap x y) b) d.1 ∧
      weight (node x y) a b h = weight y (gap x y) b d.1 + (cost x a (gap x y) + d.2) := by
  have f := transfer _ _ (joint m) h v
  refine ⟨f.2.1,?_⟩
  have eq := f.2.2.2
  unfold localFee at eq
  simp only [weight,cost,lab]
  omega

def Close (u v : Nat) := u ≤ v + 1 ∧ v ≤ u + 1
def Drop (u v : Nat) := u = v + 1
def Carries (P : Nat → Nat → Prop) := ∀ u v k, P u v → P (u+k) (v+k)

theorem liftL {P} (add : Carries P) (m : Rim (node x y) a b)
    (v : valid (lab (node x y) a b) h) (e : Turn x z)
    (child : let d := dl (lab x a (gap x y)) (lab y (gap x y) b) h
             P (weight x a (gap x y) d.1) (weight z a (gap x y) d.1)) :
    P (weight (node x y) a b h) (weight (node z y) a b h) := by
  have move := Turn.left (z := y) e
  have valid' : valid (lab (node z y) a b) h := by unfold valid at *; rw [← move.stable m]; exact v
  have right := (wLeft (move.rim m) valid').2
  have eq := e.stable m.parts.1
  simp only [← e.gl y,dl,← eq] at right
  rw [(wLeft m v).2,right]
  exact add _ _ _ child

theorem liftR {P} (add : Carries P) (m : Rim (node x y) a b)
    (v : valid (lab (node x y) a b) h) (e : Turn y z)
    (child : let d := dr (lab x a (gap x y)) (lab y (gap x y) b) h
             P (weight y (gap x y) b d.1) (weight z (gap x y) b d.1)) :
    P (weight (node x y) a b h) (weight (node x z) a b h) := by
  have move := Turn.right (x := x) e
  have valid' : valid (lab (node x z) a b) h := by unfold valid at *; rw [← move.stable m]; exact v
  have right := (wRight (move.rim m) valid').2
  have eq := e.stable m.parts.2
  simp only [← e.gr x,dr,← eq] at right
  rw [(wRight m v).2,right]
  exact add _ _ _ child
end Rotation
