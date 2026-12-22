import Rotation.Table
namespace Rotation
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
def l (i : Q) : Bool := decide (i.val ≥ 3)
def r (i : Q) : Bool := decide (i.val = 1 ∨ i.val = 2 ∨ i.val ≥ 5)
def tip (a b : Bool) : Q := if a then (if b then 5 else 3) else if b then 1 else 0
def idle (i : Q) := i == tip (l i) (r i)
def join (i j : Q) := (table i j).1
def fee (i j : Q) := (table i j).2
def legal (i j : Q) : Bool := r i == l j && !(i == 3 && j == 1)
def kind (i : Q) : Q := if i.val < 6 then i else 6
def valid (i : Q) (h : H) : Bool := kind i == 6 || h == 0

theorem closure : ∀ i j : Q, r i = l j →
    l (join i j) = l i ∧ r (join i j) = r j ∧
    (idle (join i j) → ((l i || r j) = true → r i ∧ idle i ∧ idle j) ∧
      (fee i j = 0 → idle i ∧ idle j)) := by decide +kernel

theorem kinds : ∀ i j, kind (join i j) = kind (join (kind i) (kind j)) := by decide +kernel

def localFee (i j : Q) (h : H) := fee i j + extra (join i j) h
def dl (i j : Q) (h : H) : H × Nat :=
  if kind i == 6 then toLeft j h else (0,localFee (kind i) j h)
def dr (i j : Q) (h : H) : H × Nat :=
  if kind j == 6 then toRight i h else (0,localFee i (kind j) h)
theorem transfer : ∀ i j, legal i j → ∀ h, valid (join i j) h →
    valid i (dl i j h).1 ∧ valid j (dr i j h).1 ∧
    localFee i j h = extra i (dl i j h).1 + (dl i j h).2 ∧
    localFee i j h = extra j (dr i j h).1 + (dr i j h).2 := by decide +kernel
end Rotation
