import Rotation.Weight
namespace Rotation
open Layout
variable {x y z t : Layout} {a b : Bool} {h : H}

theorem close_add : Carries Close := by unfold Carries Close; intros; omega
theorem drop_add : Carries Drop := by unfold Carries Drop; intros; omega
theorem bound (e : Turn x y) (m : Rim x a b) (v : valid (lab x a b) h) :
    Close (weight x a b h) (weight y a b h) := by
  induction e generalizing a b h with
  | fwd x y z =>
    have cert := (flips _ _ (joint m.parts.1) _ (joint ((Turn.fwd x y z).rim m).parts.2)).2 h v
    rw [before_w,after_w]
    rw [Nat.add_comm (base ..),Nat.add_comm (base ..)]
    exact close_add _ _ _ cert
  | bwd x y z =>
    have k := flips _ _ (joint ((Turn.bwd x y z).rim m).parts.1) _ (joint m.parts.2)
    have v' := k.2 h (by unfold valid; rw [k.1]; exact v)
    rw [after_w,before_w]
    rw [Nat.add_comm (base ..),Nat.add_comm (base ..)]
    exact close_add _ _ _ ⟨v'.2,v'.1⟩
  | left e ih => exact liftL close_add m v e (ih m.parts.1 (wLeft m v).1)
  | right e ih => exact liftR close_add m v e (ih m.parts.2 (wRight m v).1)

def top : Layout → Bool → Bool → Option (Q × Q)
  | node x y,a,b => some (lab x a (gap x y),lab y (gap x y) b)
  | _,_,_ => none
def Falls (x a b h) := ∃ y, Turn x y ∧ Drop (weight x a b h) (weight y a b h)
def Remains (x a b h) := top x a b ∈ remaining (lab x a b) h ∧
  (idle (lab x a b) → cost x a b = 0)

theorem lowerTurn (v : fwd (top x a (gap x y)) (lab y (gap x y) b) h) :
    Falls (node x y) a b h := by
  cases x with
  | c | d => cases v
  | node i j =>
    refine ⟨_,.fwd ..,?_⟩
    rw [before_w,after_w]
    rw [Nat.add_comm (base ..),Nat.add_comm (base ..)]
    exact drop_add _ _ _ (beq_iff_eq.mp v)

theorem upperTurn (v : bwd (lab x a (gap x y)) (top y (gap x y) b) h) :
    Falls (node x y) a b h := by
  cases y with
  | c | d => cases v
  | node i j =>
    refine ⟨_,.bwd ..,?_⟩
    rw [before_w,after_w]
    rw [Nat.add_comm (base ..),Nat.add_comm (base ..)]
    exact drop_add _ _ _ (beq_iff_eq.mp v)

theorem walkDown (m : Rim x a b) (v : valid (lab x a b) h) :
    Falls x a b h ∨ Remains x a b h := by
  induction x generalizing a b h with
  | c | d =>
    have check : ∀ a b h, valid (tip a b) h → none ∈ remaining (tip a b) h := by decide +kernel
    exact .inr ⟨check a b h v,fun _ => rfl⟩
  | node x y ih jh =>
    rcases ih m.parts.1 (wLeft m v).1 with ⟨_,e,drop⟩|⟨p,i⟩
    · exact .inl ⟨_,.left e,liftL drop_add m v e drop⟩
    rcases jh m.parts.2 (wRight m v).1 with ⟨_,e,drop⟩|⟨q,j⟩
    · exact .inl ⟨_,.right e,liftR drop_add m v e drop⟩
    have ok := List.all_eq_true.mp (List.all_eq_true.mp (descent _ _ (joint m) h v) _ p) _ q
    simp only [Bool.or_eq_true] at ok
    rcases ok with (ok|go)|go
    · simp only [keep,Bool.and_eq_true,List.contains_iff_mem,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
      refine .inr ⟨ok.1,?_⟩
      intro idle'
      rw [lab] at idle'
      rcases ok.2 with k|⟨⟨k,a⟩,b⟩
      · simp [idle'] at k
      · rw [cost,k,i a,j b]
    · exact .inl (lowerTurn go)
    · exact .inl (upperTurn go)

theorem root_w (x) : weight x false false 0 = score x := by
  have k : ∀ i, extra i 0 = 0 := by decide +kernel
  simp [weight,score,k]
theorem root_v (i) : valid i 0 := by simp [valid]
theorem decrease (x) (pos : score x ≠ 0) : ∃ y, Turn x y ∧ score x = score y + 1 := by
  rcases walkDown (outside x) (root_v _) with ⟨y,e,d⟩|⟨_,s⟩
  · exact ⟨y,e,by simpa [Drop,root_w] using d⟩
  · exact (pos (s (root_idle x))).elim
end Rotation
