import Rotation.Rules
namespace Rotation
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
def old (i j k : Q) (h : H) := fee i j + localFee (join i j) k h
def new (i j k : Q) (h : H) := fee j k + localFee i (join j k) h
theorem flips : ∀ i j, legal i j → ∀ k, legal j k →
    kind (join (join i j) k) = kind (join i (join j k)) ∧
    ∀ h, valid (join (join i j) k) h →
      old i j k h ≤ new i j k h + 1 ∧ new i j k h ≤ old i j k h + 1 := by decide +kernel
def fwd (p : Option (Q × Q)) (k : Q) (h : H) : Bool :=
  match p with
  | none => false
  | some (i,j) => old i j k h == new i j k h + 1
def bwd (i : Q) (p : Option (Q × Q)) (h : H) : Bool :=
  match p with
  | none => false
  | some (j,k) => new i j k h == old i j k h + 1
def keep (i j : Q) (h : H) : Bool :=
  (remaining (join i j) h).contains (some (i,j)) &&
    (!idle (join i j) || (fee i j == 0 && idle i && idle j))
theorem descent : ∀ i j, legal i j → ∀ h, valid (join i j) h →
    (remaining i (dl i j h).1).all (fun p =>
      (remaining j (dr i j h).1).all (fun q =>
        keep i j h || fwd p j h || bwd i q h)) = true := by decide +kernel
end Rotation
