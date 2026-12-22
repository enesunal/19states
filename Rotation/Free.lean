import Rotation.Minimum
import Rotation.Table17
namespace Rotation.Free
open Layout
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

-- Identify 0 with 5 and 1 with 3. The remaining labels stay separate.
def pack (i : Q) : Fin 17 :=
  match i.val with
  | 0 => 3
  | 1 | 3 => 1
  | 2 => 2
  | 4 => 0
  | _ => ⟨i.val - 2,by omega⟩

theorem leaves : ∀ a b, leaf (a,b) = pack (tip a b) := by decide +kernel

def allowed (i j : Q) := legal i j && !(idle i && idle j && r i)
theorem transitions : ∀ i j, allowed i j →
    step (pack i) (pack j) = (pack (join i j),(fee i j : Int)) := by decide +kernel

-- The unused decoder is constant. Only Accurate is required.
def small : Machine (Fin 17) where
  atom _ m := (leaf m,0)
  step := step
  finish _ := 0
  decode _ := outsideMarks

theorem allowed_at {x y : Layout} {a b : Bool} (m : Rim (node x y) a b)
    (h : ¬ (clean x && clean y) = true) :
    allowed (lab x a (gap x y)) (lab y (gap x y) b) := by
  simp only [allowed,joint m,Bool.true_and,Bool.not_eq_true']
  have p := sound m.parts.1
  have q := sound m.parts.2
  rw [p.2.1]
  cases g : gap x y
  · simp
  · simp only [Bool.and_true]
    apply Bool.eq_false_iff.mpr
    intro both
    rw [Bool.and_eq_true] at both
    rw [g] at p q
    apply h
    rw [Bool.and_eq_true]
    exact ⟨p.2.2 both.1 (by simp),q.2.2 both.2 (by simp)⟩

theorem simulate (x : Layout) (a b) (m : Rim x a b) (e : contract x = x) :
    small.run x (a,b) = (pack (lab x a b),(cost x a b : Int)) := by
  induction x generalizing a b with
  | c | d => exact congrArg (fun k => (k,(0 : Int))) (leaves a b)
  | node x y ih jh =>
    have h : ¬ (clean x && clean y) = true := by
      intro h
      simp [contract,h] at e
    simp only [contract,ite_eq_right h, Layout.node.injEq] at e
    have adm := allowed_at m h
    rw [Machine.run,ih _ _ m.parts.1 e.1,jh _ _ m.parts.2 e.2]
    simp [Machine.combine,small,transitions _ _ adm,lab,cost]

theorem sufficient : small.Accurate := by
  intro x e
  refine ⟨_,exact_distance x,?_⟩
  unfold Machine.value outsideMarks
  rw [simulate _ _ _ (outside x) e]
  exact Int.add_zero _
end Rotation.Free
