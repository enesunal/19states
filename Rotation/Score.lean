import Rotation.Layout
import Rotation.Local
namespace Rotation
open Layout
variable {x y z t : Layout} {a b : Bool} {h : H}

def lab : Layout → Bool → Bool → Q
  | node x y,a,b => join (lab x a (gap x y)) (lab y (gap x y) b)
  | _,a,b => tip a b
def cost : Layout → Bool → Bool → Nat
  | node x y,a,b => cost x a (gap x y) + cost y (gap x y) b +
      fee (lab x a (gap x y)) (lab y (gap x y) b)
  | _,_,_ => 0
def score (x) := cost x false false

theorem tips : ∀ a b, l (tip a b) = a ∧ r (tip a b) = b ∧
    join (tip a true) (tip true b) = tip a b ∧ fee (tip a true) (tip true b) = 0 := by decide +kernel

theorem pure_run (e : clean x) (a b) : lab x a b = tip a b ∧ cost x a b = 0 := by
  induction x generalizing a b with
  | c => exact ⟨rfl,rfl⟩
  | d => cases e
  | node x y ih jh =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
    have g : gap x y = true := by simp [gap,(ends p).2.1,(ends q).1]
    rw [lab,cost,g,(ih p a true).1,(ih p a true).2,(jh q true b).1,(jh q true b).2]
    simpa using (tips a b).2.2

theorem sound (m : Rim x a b) :
    l (lab x a b) = a ∧ r (lab x a b) = b ∧
    (idle (lab x a b) → (a || b) = true → clean x) := by
  induction x generalizing a b with
  | c => exact ⟨(tips a b).1,(tips a b).2.1,fun _ _ => rfl⟩
  | d =>
    refine ⟨(tips a b).1,(tips a b).2.1,?_⟩
    intro _ e
    rcases Bool.or_eq_true_iff.mp e with p|p
    · exact m.left p
    · exact m.right p
  | node x y ih jh =>
    obtain ⟨u,v,f⟩ := ih m.parts.1
    obtain ⟨w,k,g⟩ := jh m.parts.2
    obtain ⟨p,q,t⟩ := closure _ _ (v.trans w.symm)
    refine ⟨p.trans u,q.trans k,?_⟩
    intro eq act
    rw [← u,← k] at act
    obtain ⟨h,i,j⟩ := (t eq).1 act
    have gapOn := v.symm.trans h
    exact Bool.and_eq_true_iff.mpr ⟨f i (by simp [gapOn]),g j (by simp [gapOn])⟩

theorem joint (m : Rim (node x y) a b) :
    legal (lab x a (gap x y)) (lab y (gap x y) b) := by
  obtain ⟨u,v,f⟩ := sound m.parts.1
  obtain ⟨w,k,g⟩ := sound m.parts.2
  simp only [legal,v,w,beq_self_eq_true,Bool.true_and,Bool.not_eq_true',Bool.and_eq_false_imp]
  intro p
  simp only [beq_iff_eq] at p
  apply Bool.eq_false_iff.mpr
  intro b'
  have q := beq_iff_eq.mp b'
  rw [p] at u v f
  rw [q] at k g
  have ha : a = true := u.symm
  have hb : b = true := k.symm
  have o := f rfl (by simp [ha])
  have d := g rfl (by simp [hb])
  have seam : gap x y = true := by simp [gap,(ends o).2.1,(ends d).1]
  rw [seam] at v
  cases v

theorem root_idle (x) : idle (lab x false false) := by
  have check : ∀ i, l i = false → r i = false → idle i := by decide +kernel
  exact check _ (sound (outside x)).1 (sound (outside x)).2.1

theorem stopped (m : Rim x a b) (e : idle (lab x a b)) (s : cost x a b = 0) :
    floorSize x = front x := by
  induction x generalizing a b with
  | c | d => rfl
  | node x y ih jh =>
    rw [cost] at s
    obtain ⟨_,v,f⟩ := sound m.parts.1
    obtain ⟨w,_,g⟩ := sound m.parts.2
    obtain ⟨i,j⟩ := ((closure _ _ (v.trans w.symm)).2.2 e).2 (by omega)
    apply (packed ..).mpr
    cases k : gap x y with
    | false => exact .inr ⟨rfl,ih m.parts.1 i (by omega),jh m.parts.2 j (by omega)⟩
    | true => exact .inl (Bool.and_eq_true_iff.mpr ⟨f i (by simp [k]),g j (by simp [k])⟩)

theorem stop_iff (x) : score x = 0 ↔ floorSize x = front x := by
  refine ⟨stopped (outside _) (root_idle _),?_⟩
  induction x with
  | c | d => exact fun _ => rfl
  | node x y ih jh =>
    intro e
    rcases (packed ..).mp e with p|⟨g,u,v⟩
    · exact (pure_run p false false).2
    change cost _ _ _ = _
    rw [cost,g]
    change score x + score y + _ = _
    rw [ih u,jh v]
    have eq : ∀ i j, idle i → idle j → r i = false → l j = false → fee i j = 0 := by decide +kernel
    simpa using eq _ _ (root_idle _) (root_idle _) (sound (outside x)).2.1 (sound (outside y)).1
end Rotation
