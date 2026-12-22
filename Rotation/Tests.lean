import Rotation.Fragment
namespace Rotation.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 30000000

def L (i : Q) : Act := (true,i)
def R (i : Q) : Act := (false,i)

/-- A separation certificate. The number bounds the extra terminals used by
both of the indicated contexts. Zero is the unused code. -/
def screen : Nat → Nat × Route × Route
  | 1 => (5,[L 2],[L 17,L 1])
  | 2 => (5,[L 2,R 3],[R 7,L 1,R 3])
  | 3 => (5,[L 2,R 3],[R 7,R 3,L 1])
  | 4 => (5,[L 2,R 3],[R 9,L 1,R 3])
  | 5 => (6,[L 2,R 3],[R 15,L 1,R 3])
  | 6 => (3,[L 1,R 3],[L 5,R 3,L 1])
  | 7 => (2,[L 1,R 3],[R 3,L 1])
  | 8 => (3,[L 1,R 3],[R 5,L 1,R 3])
  | 9 => (3,[L 1,R 3],[L 2,R 3])
  | 10 => (4,[L 1,R 3],[R 5,L 2,R 3])
  | 11 => (4,[L 1,R 3],[L 5,L 2,R 3])
  | 12 => (5,[L 1,R 3],[L 5,R 5,L 2,R 3])
  | 13 => (5,[L 1,R 3],[R 5,L 5,L 2,R 3])
  | _ => (99,[],[])

def code (i j : Q) : Nat :=
  match i.val with
  | 3 => match j.val with
    | 4 => 1
    | _ => 0
  | 5 => match j.val with
    | 6 | 7 | 9 | 11 => 2
    | 8 | 12 | 15 => 3
    | 10 | 13 | 17 => 4
    | 14 | 16 | 18 => 5
    | _ => 0
  | 6 => match j.val with
    | 7 => 6
    | 8 | 10 | 12 | 13 | 15 | 17 => 7
    | 9 | 11 => 8
    | 14 | 16 | 18 => 9
    | _ => 0
  | 7 => match j.val with
    | 8 | 10 | 12 | 13 | 15 | 17 => 7
    | 9 => 6
    | 11 => 8
    | 14 | 16 | 18 => 9
    | _ => 0
  | 8 => match j.val with
    | 9 | 10 | 11 | 13 | 14 | 16 | 17 | 18 => 7
    | 12 | 15 => 10
    | _ => 0
  | 9 => match j.val with
    | 10 | 12 | 13 | 15 | 17 => 7
    | 11 => 6
    | 14 | 16 | 18 => 9
    | _ => 0
  | 10 => match j.val with
    | 11 | 12 | 14 | 15 | 16 | 18 => 7
    | 13 | 17 => 11
    | _ => 0
  | 11 => match j.val with
    | 12 | 13 | 15 | 17 => 7
    | 14 | 16 | 18 => 9
    | _ => 0
  | 12 => match j.val with
    | 13 | 14 | 16 | 17 | 18 => 7
    | 15 => 12
    | _ => 0
  | 13 => match j.val with
    | 14 | 15 | 16 | 18 => 7
    | 17 => 13
    | _ => 0
  | 14 => match j.val with
    | 15 | 17 => 7
    | 16 => 6
    | 18 => 8
    | _ => 0
  | 15 => match j.val with
    | 16 | 17 | 18 => 7
    | _ => 0
  | 16 => match j.val with
    | 17 => 7
    | 18 => 6
    | _ => 0
  | 17 => match j.val with
    | 18 => 7
    | _ => 0
  | _ => 0

def cutoff (i j : Q) : Nat := (screen (code i j)).1

def limit (i j : Q) : Key := ⟨i,14 - cutoff i j⟩

theorem screen_correct :
    ∀ i j : Q, cutoff i j ≤ 14 →
      separates 14 (limit i j) ⟨j,14 - cutoff i j⟩
        (screen (code i j)).2.1 (screen (code i j)).2.2 := by decide +kernel

def short (a b : Key) : Bool :=
  a.n + cutoff a.q b.q ≤ 14 && b.n + cutoff a.q b.q ≤ 14

def apart (a b : Key) : Bool := short a b || short b a

variable {α : Type} {M : Machine α} {a b : Key} {s : α} {u v : Int}

theorem short_sound (ok : Through M 14) (e : short a b) : Different M a b := by
  simp only [short,Bool.and_eq_true,decide_eq_true_eq] at e
  have bound : cutoff a.q b.q ≤ 14 := by omega
  refine Different.weaken (a' := a) (b' := b) (separates_sound ok (screen_correct a.q b.q bound)) rfl ?_ rfl ?_
  all_goals simp only [limit]; omega

theorem apart_sound (ok : Through M 14) (e : apart a b) : Different M a b := by
  rcases Bool.or_eq_true_iff.mp e with h | h
  · exact short_sound ok h
  · exact Different.symm (short_sound ok h)

def finish : Q → Nat × Route
  | 0 => (0,[])
  | 1 => (2,[R 4])
  | 2 => (1,[R 3])
  | 3 => (2,[L 2])
  | 4 => (1,[L 1])
  | 5 => (3,[L 2,R 3])
  | _ => (2,[L 1,R 3])

def cap (i : Q) : Key := ⟨i,14 - (finish i).1⟩

theorem finish_correct : ∀ i : Q,
    measured 14 (cap i) (cap i) (finish i).2 = some 0 := by decide +kernel

def comparable (a b : Key) : Bool :=
  a.q == b.q && a.n ≤ (cap a.q).n && b.n ≤ (cap a.q).n

theorem offset_unique (ok : Through M 14)
    (x : Hit M a s u) (y : Hit M b s v) (e : comparable a b) : u = v := by
  simp [comparable] at e
  have t : Twin M s (cap a.q) (cap a.q) (u-v) :=
    ⟨_,_,x.weaken rfl e.1.2,y.weaken e.1.1.symm e.2,rfl⟩
  have := t.measure ok (finish_correct a.q)
  omega

end Rotation.Finite
