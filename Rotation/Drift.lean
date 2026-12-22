import Rotation.Free
namespace Rotation.Free
open Layout
variable {α : Type} {M : Machine α} {s t : α} {u v : Int} {i j : Q}
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def pureTag (i : Q) := idle i && i != 0

/-- A fragment seen simultaneously by the reference evaluator and a competitor.
The offset is the competitor's accumulated charge minus the reference charge. -/
def Seen (z : Bool) (M : Machine α) (i : Q) (s : α) (u : Int) : Prop :=
  ∃ x : Layout, last x = z ∧ contract x = x ∧ first x = l i ∧ (r i → last x) ∧
    (clean x → pureTag i) ∧ lab x (l i) (r i) = i ∧
    M.run x (rim i) = (s,(cost x (l i) (r i) : Int) + u)

def Piece (M : Machine α) (i : Q) (s : α) (u : Int) := ∃ z, Seen z M i s u

def delta (M : Machine α) (s t : α) (i j : Q) (u v : Int) :=
  u + v + (M.step s t).2 - (fee i j : Int)

theorem Piece.cat (a : Piece M i s u) (b : Piece M j t v)
    (seam : r i = l j) (dirty : pureTag i = false ∨ pureTag j = false) :
    Piece M (join i j) (M.step s t).1 (delta M s t i j u v) := by
  obtain ⟨_,x,_,cx,fx,lx,dx,hx,ex⟩ := a
  obtain ⟨_,y,_,cy,fy,ly,dy,hy,ey⟩ := b
  have g : gap x y = r i := by
    simp only [gap,fy,← seam]
    cases e : r i
    · simp
    · simp [lx e]
  have d : (clean x && clean y) = false := by
    apply Bool.eq_false_iff.mpr
    simp only [ne_eq,Bool.and_eq_true]
    rintro ⟨p,q⟩
    simp [dx p,dy q] at dirty
  obtain ⟨left,right,_⟩ := closure i j seam
  unfold rim at *
  refine ⟨_,node x y,rfl, by simp [contract,d,cx,cy], fx.trans left.symm,
    fun h => ly (right ▸ h),by simp [clean,d],?_,?_⟩
  · simp only [lab,left,right,g,hx]
    rw [seam,hy]
  · simp only [rim,Machine.run,left,right,g,ex,cost,hx]
    rw [seam,ey,hy]
    simp only [Machine.combine,delta,Prod.mk.injEq]
    constructor
    · trivial
    · omega

def closeAt (a b : Bool) : Context :=
  (if b then [Frame.left (node c d)] else []) ++
  (if a then [Frame.right (node d c)] else [])

theorem closes {x : Layout} (cx : contract x = x) (fx : first x = l i)
    (lx : r i → last x) : OpenAt (closeAt (l i) (r i)) x (rim i) := by
  unfold OpenAt rim closeAt
  cases h : l i <;> cases k : r i <;>
    simp [h,k] at fx lx <;>
    simp [outsideMarks,fill,marks,wrap,inward,gap,clean,first,last,contract,cx,fx,lx]

theorem correctValue (ok : M.Accurate) {x} (e : contract x = x) :
    M.value x = machine.value x := by
  obtain ⟨_,d,h⟩ := ok x e
  obtain ⟨_,g,k⟩ := upper.2 x e
  rw [h,k,unique d g]

theorem offset_unique (ok : M.Accurate) {z} (a : Seen z M i s u) (b : Seen z M i s v) :
    u = v := by
  obtain ⟨x,zx,cx,fx,lx,_,hx,ex⟩ := a
  obtain ⟨y,zy,cy,fy,ly,_,hy,ey⟩ := b
  obtain ⟨dx,mx⟩ := closes cx fx lx
  obtain ⟨dy,my⟩ := closes cy fy ly
  have f := fx.trans fy.symm
  have g := zx.trans zy.symm
  have p := M.same_context (p := closeAt (l i) (r i)) f g (by
    unfold Machine.label
    rw [mx,my,ex,ey])
  have q := machine.same_context (p := closeAt (l i) (r i)) f g (by
    unfold Machine.label
    rw [mx,my,run_eq,run_eq]
    exact hx.trans hy.symm)
  rw [correctValue ok dx,correctValue ok dy,q,mx,my,ex,ey,run_eq,run_eq] at p
  simp only [rim] at p
  omega

theorem in_bank {bank} (use : Uses M bank) (a : Piece M i s u) : s ∈ bank := by
  obtain ⟨_,x,_,cx,fx,lx,_,_,ex⟩ := a
  have h := use x (rim i) ⟨_,closes cx fx lx⟩
  rwa [Machine.label,ex] at h

private theorem bounded {β : Type} (xs : List β) (P : β → Int → Prop)
    (uniq : ∀ x a b, P x a → P x b → a = b) :
    ∃ n : Int, ∀ x ∈ xs, ∀ a, P x a → -n ≤ a ∧ a ≤ n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨n,h⟩ := ih
    by_cases e : ∃ a, P x a
    · obtain ⟨a,p⟩ := e
      refine ⟨max n (max a (-a)),?_⟩
      intro y mem b q
      rcases List.mem_cons.mp mem with rfl|m
      · have := uniq _ _ _ p q
        omega
      · have := h _ m _ q
        omega
    · refine ⟨n,?_⟩
      intro y mem b q
      rcases List.mem_cons.mp mem with rfl|m
      · exact (e ⟨_,q⟩).elim
      · exact h _ m _ q

def Bounded (M : Machine α) :=
  ∃ n : Int, ∀ i s u, Piece M i s u → -n ≤ u ∧ u ≤ n

theorem bounded_offsets {bank} (use : Uses M bank) (ok : M.Accurate) : Bounded M := by
  obtain ⟨n,h⟩ := bounded ((List.finRange 19).flatMap fun i => bank.flatMap fun s => [(i,s,true),(i,s,false)])
    (fun x => Seen x.2.2 M x.1 x.2.1) (fun _ _ _ => offset_unique ok)
  refine ⟨n,?_⟩
  intro i s u a
  have mem := in_bank use a
  obtain ⟨z,p⟩ := a
  exact h (i,s,z) (by simp only [List.mem_flatMap]; exact ⟨i,by simp,s,mem,by cases z <;> simp⟩) u p

-- A collision with a persistent charge difference cannot stay bounded.
theorem drift (bd : Bounded M) (P : Q → Q → Prop)
    (a : Piece M i s u) (b : Piece M j s v) (start : P i j)
    (next : ∀ i j s u v, Piece M i s u → Piece M j s v → P i j →
      ∃ k h t w z, Piece M k t w ∧ Piece M h t z ∧ P k h ∧ u - v < w - z) : False := by
  obtain ⟨n,h⟩ := bd
  have many (m : Nat) : ∃ k l t w z, Piece M k t w ∧ Piece M l t z ∧ P k l ∧
      u - v + m ≤ w - z := by
    induction m with
    | zero => exact ⟨_,_,_,_,_,a,b,start,by omega⟩
    | succ m ih =>
      obtain ⟨_,_,_,_,_,c,d,p,e⟩ := ih
      obtain ⟨_,_,_,_,_,f,g,q,r⟩ := next _ _ _ _ _ c d p
      exact ⟨_,_,_,_,_,f,g,q,by omega⟩
  obtain ⟨_,_,_,_,_,c,d,_,e⟩ := many (2*n-u+v+1).toNat
  have := h _ _ _ c
  have := h _ _ _ d
  omega

private theorem rightFacts : ∀ i : Q, 5 ≤ i.val →
    r i ∧ 6 ≤ (join i 6).val ∧ (6 ≤ i.val → fee i 6 = 3) := by decide +kernel
private theorem leftFacts : ∀ i : Q, 5 ≤ i.val →
    l i ∧ 6 ≤ (join 6 i).val ∧ (6 ≤ i.val → fee 6 i = 3) := by decide +kernel

theorem noPA (bd : Bounded M) (six : Piece M 6 t v)
    (p : Piece M 2 s u) {w} (q : Piece M i s w) (hi : 5 ≤ i.val) : False := by
  obtain ⟨g,h,_⟩ := rightFacts i hi
  apply drift bd (fun x y => x = 2 ∧ 6 ≤ y.val)
    (p.cat six rfl (by decide)) (q.cat six g (Or.inr rfl)) ⟨rfl,h⟩
  rintro _ j s a b c d ⟨rfl,hj⟩
  obtain ⟨e,f,k⟩ := rightFacts j (by omega)
  refine ⟨_,_,_,_,_,c.cat six rfl (by decide),d.cat six e (Or.inr rfl),⟨rfl,f⟩,?_⟩
  unfold delta
  rw [k hj,show fee 2 6 = 2 from rfl]
  omega

theorem noAP (bd : Bounded M) (six : Piece M 6 t v)
    (p : Piece M j s u) (hj : j = 3 ∨ j = 4) {w} (q : Piece M i s w)
    (hi : 5 ≤ i.val) : False := by
  obtain ⟨g,h,_⟩ := leftFacts i hi
  have e : r 6 = l j := by rcases hj with rfl|rfl <;> rfl
  have f : join 6 j = 4 := by rcases hj with rfl|rfl <;> rfl
  apply drift bd (fun x y => x = 4 ∧ 6 ≤ y.val)
    (six.cat p e (Or.inl rfl)) (six.cat q g.symm (Or.inl rfl)) ⟨f,h⟩
  rintro _ k s a b c d ⟨rfl,hk⟩
  obtain ⟨z,y,kf⟩ := leftFacts k (by omega)
  refine ⟨_,_,_,_,_,six.cat c rfl (by decide),six.cat d z.symm (Or.inl rfl),⟨rfl,y⟩,?_⟩
  unfold delta
  rw [kf hk, show fee 6 4 = 2 from rfl]
  omega

-- Swapping two equal competitor labels leaves the competitor's charge unchanged.
-- Both reference orders also cost the same. Repeating the resulting pieces
-- charges 0 on one side and 3 on the other.
theorem noSwap (bd : Bounded M) (p : Piece M 2 s u) (q : Piece M j s v)
    (hj : j = 3 ∨ j = 4) : False := by
  have rules : ∀ k : Q, k = 3 ∨ k = 4 →
      r 2 = l k ∧ r k = l 2 ∧ join 2 k = 0 ∧ fee 2 k = fee k 2 ∧
      let a := join k 2
      r a = l a ∧ pureTag a = false ∧ join a a = a ∧ fee a a = 3 := by decide +kernel
  obtain ⟨e,f,g,h,a,b,c,d⟩ := rules j hj
  have left := p.cat q e (Or.inl rfl)
  have right := q.cat p f (Or.inr rfl)
  rw [g] at left
  apply drift bd (fun i k => i = 0 ∧ k = join j 2) left right ⟨rfl,rfl⟩
  rintro _ _ t x y s₁ s₂ ⟨rfl,rfl⟩
  refine ⟨_,_,_,_,_,s₁.cat left rfl (Or.inl rfl),s₂.cat right a (Or.inl b),⟨rfl,c⟩,?_⟩
  unfold delta
  rw [h,d,show fee 0 0 = 0 from rfl]
  omega

end Rotation.Free
