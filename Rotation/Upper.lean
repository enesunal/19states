import Rotation.Checks
namespace Rotation
open Layout
variable {x y z t : Layout} {a b : Bool} {h : H}

def machine : Machine Q where
  atom _ m := (tip m.1 m.2,0)
  step i j := (join i j,fee i j)
  finish _ := 0
  decode := rim

theorem run_eq (x m) : machine.run x m =
    (lab x m.1 m.2,(cost x m.1 m.2 : Int)) := by
  induction x generalizing m with
  | c | d => rfl
  | node x y ih jh =>
    rw [Machine.run,ih,jh]
    simp [Machine.combine,machine,lab,cost]

theorem actual_marks (p : Context) (x) : Rim x (marks p x).1 (marks p x).2 := by
  induction p generalizing x with
  | nil => exact outside _
  | cons f p ih =>
    cases f with
    | left y => exact (ih (node x y)).parts.1
    | right y => exact (ih (node y x)).parts.2

theorem upper : machine.Correct := by
  constructor
  · rintro x _ ⟨p,_,rfl⟩
    obtain ⟨u,v,_⟩ := sound (actual_marks p x)
    unfold Machine.label
    rw [run_eq]
    exact Prod.ext u v
  · intro x _
    refine ⟨_,exact_distance x,?_⟩
    unfold Machine.value
    rw [run_eq]
    exact Int.add_zero _

theorem occurs_probe (i) : Occurs (sample i) (rim i) := by
  have ok := (row i).2.2.2.2 _ (row i).1
  exact ⟨probe (rim i) 0,ok.1,ok.2.1⟩

theorem reachable (i : Q) : ∃ x m, Occurs x m ∧ machine.label x m = i := by
  refine ⟨_,_,occurs_probe i,?_⟩
  unfold Machine.label
  rw [run_eq]
  exact (row i).2.2.2.1
end Rotation
