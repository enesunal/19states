import Rotation.Rules

/-!
An endpoint description of the transition and profile tables.

At an active-active interval containing a passive gap, the two levels are
in {0,1,2}. A flag may retain the opposite level after an extension at
a level-2 endpoint. Nine unflagged and four flagged records are possible.
The formulas below reconstruct the tables, without using them as input.
-/
namespace Rotation.Coordinates

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

abbrev Level := Fin 3
inductive Flag where
  | clear | left | right
  deriving DecidableEq, Repr

structure Face where
  x : Level
  y : Level
  flag : Flag
  deriving DecidableEq, Repr

def ordinary (x y : Level) : Face := ⟨x,y,.clear⟩

def admissible (s : Face) : Bool :=
  match s.flag with
  | .clear => true
  | .left => s.x == 2 && s.y != 0
  | .right => s.y == 2 && s.x != 0

def read (i : Q) : Face :=
  match i.val with
  | 7 => ordinary 1 0
  | 8 => ordinary 2 0
  | 9 => ordinary 0 1
  | 10 => ordinary 0 2
  | 11 => ordinary 1 1
  | 12 => ordinary 2 1
  | 13 => ordinary 1 2
  | 14 => ordinary 2 2
  | 15 => ⟨2,1,.left⟩
  | 16 => ⟨2,2,.left⟩
  | 17 => ⟨1,2,.right⟩
  | 18 => ⟨2,2,.right⟩
  | _ => ordinary 0 0

def name (s : Face) : Q :=
  match s.flag with
  | .left => if s.y == 1 then 15 else 16
  | .right => if s.x == 1 then 17 else 18
  | .clear =>
    match s.x.val, s.y.val with
    | 0,0 => 6
    | 1,0 => 7
    | 2,0 => 8
    | 0,1 => 9
    | 0,2 => 10
    | 1,1 => 11
    | 2,1 => 12
    | 1,2 => 13
    | _,_ => 14

theorem records : ∀ i : Q, i.val ≥ 6 → admissible (read i) ∧ name (read i) = i :=
  by decide +kernel

theorem represented (s : Face) (h : admissible s) :
    (name s).val ≥ 6 ∧ read (name s) = s := by
  obtain ⟨x,y,f⟩ := s
  have a : ∀ u v : Level, ∀ w : Fin 3,
      let z : Face := ⟨u,v,if w = 0 then .clear else if w = 1 then .left else .right⟩
      admissible z → (name z).val ≥ 6 ∧ read (name z) = z := by decide +kernel
  cases f
  · exact a x y 0 h
  · exact a x y 1 h
  · exact a x y 2 h

def reflect (i : Q) : Q :=
  match i.val with
  | 0 => 0
  | 1 => 3
  | 2 => 4
  | 3 => 1
  | 4 => 2
  | 5 => 5
  | _ =>
    let s := read i
    name ⟨s.y,s.x,match s.flag with
            | .clear => .clear
            | .left => .right
            | .right => .left⟩

def blocker (i : Q) : Bool := i == 2 || i == 4 || i.val ≥ 6

def outer (a b interior : Bool) : Q :=
  if a then (if b then 5 else if interior then 4 else 3)
  else (if b then (if interior then 2 else 1) else 0)

/-- Put a left sibling in state 1, 2, or 5 next to a two-level record. -/
def extend (i j : Q) : Q × Nat :=
  let s := read j
  if i == 1 then (2,if s.x == 2 then 0 else 1)
  else if i == 2 then (2,2)
  else if s.x == 0 then (name ⟨2,s.y,if s.y == 0 then .clear else .left⟩,2)
  else if s.flag == .left then (j,1)
  else (name (ordinary s.x 0),1)

/-- For a passive seam, two active outer endpoints start a new record.
At an active seam, two records cancel the extra unit when the levels
meeting there sum to at least three. -/
def rule (i j : Q) : Q × Nat :=
  let p := blocker i
  let q := blocker j
  if !(r i) && l i && r j then
    (name (ordinary (if p then 0 else 1) (if q then 0 else 1)),p.toNat + q.toNat)
  else if i.val ≥ 6 && j.val ≥ 6 then
    if (read i).y.val + (read j).x.val ≥ 3 then (6,2)
    else (name (ordinary (read i).x (read j).y),3)
  else if j.val ≥ 6 then extend i j
  else if i.val ≥ 6 then
    let z := extend (reflect j) (reflect i)
    (reflect z.1,z.2)
  else (outer (l i) (r j) (p || q || !(r i)),p.toNat + q.toNat)

theorem transitions : ∀ i j : Q, r i = l j → rule i j = table i j := by decide +kernel

theorem symmetry : ∀ i j : Q, r i = l j →
    reflect (reflect i) = i ∧ rule (reflect j) (reflect i) =
      (reflect (rule i j).1,(rule i j).2) := by decide +kernel

/-- Both records are written in the same endpoint order. -/
def rebate (s t : Face) : Nat :=
  let a := decide (s.x.val + t.x.val ≥ 3)
  let b := decide (s.y.val + t.y.val ≥ 3)
  (a || b).toNat + (a && b && s.flag != .clear && s.flag == t.flag).toNat

def peak (s : Face) : Nat :=
  if s.flag != .clear then 2 else if s.x == 0 && s.y == 0 then 0 else 1

def adjustment (i j : Q) : Nat :=
  if i.val < 6 then 0 else peak (read j) - rebate (read i) (read j)

/-- The implementation numbers profiles in a different order. -/
def partner (h : H) : Q :=
  match h.val with
  | 0 => 6 | 1 => 14 | 2 => 12 | 3 => 8 | 4 => 13
  | 5 => 11 | 6 => 7 | 7 => 10 | 8 => 9
  | 9 => 16 | 10 => 18 | 11 => 15 | _ => 17

theorem profiles : ∀ i h, extra i h = adjustment i (partner h) := by decide +kernel

theorem all_partners : ∀ j : Q, j.val ≥ 6 ↔ ∃ h, partner h = j := by decide +kernel

theorem normalized : ∀ h : H,
    (∀ i : Q, i.val ≥ 6 → rebate (read i) (read (partner h)) ≤ peak (read (partner h))) ∧
    ∃ j : Q, j.val ≥ 6 ∧ adjustment j (partner h) = 0 := by decide +kernel

theorem distinct : ∀ h g : H, h ≠ g → ∃ i : Q,
    i.val ≥ 6 ∧ adjustment i (partner h) ≠ adjustment i (partner g) := by decide +kernel

/-- For a two-level child, the transferred profile is computed by
the same rule, joining the parent partner and the reflected sibling. -/
def leftPartner (j : Q) (h : H) : Q :=
  (rule (if r j then partner h else 4) (reflect j)).1

def rightPartner (i : Q) (h : H) : Q :=
  (rule (reflect i) (if l i then partner h else 2)).1

theorem transfer_rule : ∀ i j : Q, legal i j → ∀ h, valid (join i j) h →
    (i.val ≥ 6 → partner (dl i j h).1 = leftPartner j h) ∧
    (j.val ≥ 6 → partner (dr i j h).1 = rightPartner i h) := by decide +kernel

end Rotation.Coordinates
