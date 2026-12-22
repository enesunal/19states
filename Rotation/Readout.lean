import Rotation.Coordinates
import Rotation.Tests

/-! Closed contexts reading the endpoint levels and retained side. The
charges below are *additional join charges*. Every sibling used in these
probes has internal charge zero. -/
namespace Rotation.Coordinates
open Finite
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def base : Route := [R 4,L 1]
def lr : Route := [L 1,R 3]
def rl : Route := [R 3,L 1]
def lpl : Route := L 5 :: base
def rpl : Route := R 5 :: base
def lrpl : Route := L 5 :: rpl
def rlpl : Route := R 5 :: lpl
def lrl : Route := L 5 :: rl
def rlr : Route := R 5 :: lr

def probeCost (i : Q) (p : Route) (n : Int) : Bool :=
  match follow (start i) p with
  | some (a,z) => a.q == 0 && z == n
  | none => false

theorem readings : ∀ i : Q, i.val ≥ 6 → let t := read i
    probeCost i base 3 ∧
    probeCost i lr (if t.x == 2 then 1 else 2) ∧
    probeCost i rl (if t.y == 2 then 1 else 2) ∧
    probeCost i lpl (if t.x == 0 then 5 else 4) ∧
    probeCost i rpl (if t.y == 0 then 5 else 4) ∧
    (t.x = 2 → t.y = 1 → probeCost i lrpl (if t.flag == .left then 5 else 6)) ∧
    (t.y = 2 → t.x = 1 → probeCost i rlpl (if t.flag == .right then 5 else 6)) ∧
    (t.x = 2 → t.y = 2 → probeCost i lrl (if t.flag == .left then 2 else 3) ∧
      probeCost i rlr (if t.flag == .right then 2 else 3)) := by decide +kernel

/-- The choice of second probe after the common baseline. -/
def contrast (i j : Q) : Route :=
  let a := read i
  let b := read j
  if a.x != b.x then (if a.x == 2 || b.x == 2 then lr else lpl)
  else if a.y != b.y then (if a.y == 2 || b.y == 2 then rl else rpl)
  else if a.flag == .left || b.flag == .left then (if a.y == 2 then lrl else lrpl)
  else if a.x == 2 then rlr else rlpl

/-- The closure applied to both sibling orders when one sibling is state 5. -/
def closeSwap (i : Q) : Route :=
  match i.val with
  | 9 | 10 | 13 | 17 | 18 => rl
  | 11 => lrl
  | _ => lr

end Rotation.Coordinates
