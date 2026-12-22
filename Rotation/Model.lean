import Rotation.Snapshots
namespace Rotation
open Layout
variable {x y z t : Layout} {a b : Bool} {h : H}

abbrev Marks := Bool × Bool
def outsideMarks : Marks := (false,false)
inductive Frame where
  | left (y : Layout)
  | right (x : Layout)
abbrev Context := List Frame
def wrap : Frame → Layout → Layout
  | .left y,x => node x y
  | .right y,x => node y x
def inward : Frame → Layout → Marks → Marks
  | .left y,x,m => (m.1,gap x y)
  | .right y,x,m => (gap y x,m.2)
def fill : Context → Layout → Layout
  | [],x => x
  | f::p,x => fill p (wrap f x)
def marks : Context → Layout → Marks
  | [],_ => outsideMarks
  | f::p,x => inward f x (marks p (wrap f x))

def OpenAt (p : Context) (x : Layout) (m : Marks) :=
  contract (fill p x) = fill p x ∧ marks p x = m
def Occurs (x : Layout) (m : Marks) := ∃ p, OpenAt p x m

/-- Arbitrary signed charges. Only the labels flow into a transition. -/
structure Machine (α : Type) where
  atom : Bool → Marks → α × Int
  step : α → α → α × Int
  finish : α → Int
  decode : α → Marks

namespace Machine
variable {α : Type} (M : Machine α)

def combine (x y : α × Int) : α × Int :=
  let d := M.step x.1 y.1
  (d.1,x.2 + y.2 + d.2)
def run : Layout → Marks → α × Int
  | c,m => M.atom true m
  | d,m => M.atom false m
  | node x y,m => M.combine (run x (m.1,gap x y)) (run y (gap x y,m.2))
def label (x m) := (M.run x m).1
def value (x) := (M.run x outsideMarks).2 + M.finish (M.label x outsideMarks)
def Labelled := ∀ x m, Occurs x m → M.decode (M.label x m) = m
def Accurate := ∀ x, contract x = x → ∃ n, Distance x n ∧ M.value x = (n : Int)
def Correct := M.Labelled ∧ M.Accurate

theorem same_context {p : Context} (f : first x = first y) (g : last x = last y)
    (e : M.label x (marks p x) = M.label y (marks p y)) :
    M.value (fill p x) - M.value (fill p y) =
    (M.run x (marks p x)).2 - (M.run y (marks p y)).2 := by
  induction p generalizing x y with
  | nil =>
    simp only [fill,marks] at *
    unfold value
    rw [e]
    omega
  | cons frame p ih =>
    have u : first (wrap frame x) = first (wrap frame y) := by cases frame <;> simp [wrap,first,f]
    have v : last (wrap frame x) = last (wrap frame y) := by cases frame <;> simp [wrap,last,g]
    have me : marks p (wrap frame x) = marks p (wrap frame y) := by
      generalize wrap frame x = i, wrap frame y = j at *
      clear e ih
      induction p generalizing i j with
      | nil => rfl
      | cons s t rec =>
        have e := rec (i := wrap s i) (j := wrap s j)
          (by cases s <;> simp [wrap,first,u]) (by cases s <;> simp [wrap,last,v])
        rw [marks,marks,e]
        cases s <;> simp [inward,gap,u,v]
    rw [fill,fill]
    refine Eq.trans (ih u v ?_) ?_
    all_goals
      rw [marks,marks,me] at e
      unfold label at e
      cases frame <;> simp only [wrap] at me <;> simp only [marks,me,wrap,inward,run,label,combine,gap,g,f] at e ⊢
      all_goals rw [e] <;> try omega
end Machine
end Rotation
