import Rotation.Fragment
/-!
Truncated competitors. Redirect state 12 to 15 after each join, leaving the
charge untouched. Do the same to its packed name in the distance evaluator.
A small product invariant checks both calculations through size eleven.
The 18-state machine recovers the marks even on larger inputs.
-/
namespace Rotation.Truncated
open Layout Finite

set_option maxRecDepth 14000
set_option maxHeartbeats 14000000

def redirect (q : Q) : Q := if q == 12 then 15 else q
def packedRedirect (q : Fin 17) := if q == Free.pack 12 then Free.pack 15 else q

def eighteen : Machine Q where
  atom := machine.atom
  step i j := (redirect (join i j),fee i j)
  finish _ := 0
  decode := rim

def sixteen : Machine (Fin 17) where
  atom := Free.small.atom
  step i j := let p := Free.step i j; (packedRedirect p.1,p.2)
  finish _ := 0
  decode _ := outsideMarks

def names18 := (List.finRange 19).erase 12
def names16 := (List.finRange 17).erase (Free.pack 12)

theorem labels18 : Uses eighteen names18 := by
  have e : ∀ i, redirect i ∈ names18 := by decide +kernel
  have t : ∀ a b, tip a b ∈ names18 := by decide +kernel
  intro x m _
  cases x with
  | c | d => exact t _ _
  | node x y => exact e _

theorem labels16 : Uses sixteen names16 := by
  have e : ∀ i, packedRedirect i ∈ names16 := by decide +kernel
  have t : ∀ a b, Free.leaf (a,b) ∈ names16 := by decide +kernel
  intro x m _
  cases x with
  | c | d => exact t _ _
  | node x y => exact e _

theorem boundary (x : Layout) (a b : Bool) :
    l (eighteen.label x (a,b)) = a ∧ r (eighteen.label x (a,b)) = b := by
  induction x generalizing a b with
  | c | d => exact ⟨(tips _ _).1,(tips _ _).2.1⟩
  | node x y ih jh =>
    obtain ⟨f,g⟩ := ih a (gap x y)
    obtain ⟨p,q⟩ := jh (gap x y) b
    obtain ⟨u,v,_⟩ := closure _ _ (g.trans p.symm)
    have red : ∀ i, l (redirect i) = l i ∧ r (redirect i) = r i := by decide +kernel
    exact ⟨(red _).1.trans (u.trans f),(red _).2.trans (v.trans q)⟩

theorem labelled : eighteen.Labelled := by
  intro x m _
  exact Prod.ext (boundary x m.1 m.2).1 (boundary x m.1 m.2).2

structure Cell where
  original : Q
  altered : Q
  diff : Int
  size : Nat

/-- Lower bounds on the sizes of fragments reaching each combination of
reference state, redirected state, and redirected minus reference charge.
The 19 default entries include the redirection at 12. -/
def cell (i : Fin 24) : Cell :=
  match i.val with
  | 19 => ⟨8,15,0,8⟩
  | 20 => ⟨18,9,-1,9⟩
  | 21 => ⟨2,2,-1,11⟩
  | 22 => ⟨4,4,-1,11⟩
  | 23 => ⟨7,11,0,11⟩
  | n => let j : Q := ⟨n % 19,Nat.mod_lt _ (by decide)⟩
         ⟨j,redirect j,0,(start j).n⟩

theorem cell_tip : ∀ a b, ∃ i, (cell i).original = tip a b ∧
    (cell i).altered = tip a b ∧ (cell i).diff = 0 ∧ (cell i).size ≤ 1 :=
  by decide +kernel

theorem cell_parent : ∀ i j, let s := cell i; let t := cell j
    Free.allowed s.original t.original → s.size + t.size ≤ 11 →
    Free.allowed s.altered t.altered ∧
    ∃ k, let u := cell k
      u.original = join s.original t.original ∧
      u.altered = redirect (join s.altered t.altered) ∧
      u.diff = s.diff + t.diff + fee s.altered t.altered - fee s.original t.original ∧
      u.size ≤ s.size + t.size := by decide +kernel

theorem cell_root : ∀ i, (cell i).original = 0 → (cell i).diff = 0 := by decide +kernel

theorem redirect_pack : ∀ i, packedRedirect (Free.pack i) = Free.pack (redirect i) :=
  by decide +kernel


theorem product (x : Layout) (a b) (m : Rim x a b)
    (cx : contract x = x) (n : front x ≤ 11) :
    ∃ i, let s := cell i
      s.original = lab x a b ∧ s.size ≤ front x ∧
      eighteen.run x (a,b) = (s.altered,(cost x a b : Int) + s.diff) ∧
      sixteen.run x (a,b) = (Free.pack s.altered,(cost x a b : Int) + s.diff) := by
  induction x generalizing a b with
  | c | d =>
    obtain ⟨i,o,t,w,h⟩ := cell_tip a b
    refine ⟨i,o,h,?_,?_⟩ <;>
      simp [eighteen,machine,sixteen,Free.small,Machine.run,cost,t,w,Free.leaves]
  | node x y ih jh =>
    have dirty : ¬ (clean x && clean y) = true := by
      intro p
      simp [contract,p] at cx
    have f : front (node x y) = front x + front y := by simp [front,dirty]
    rw [f] at n
    simp only [contract,ite_eq_right dirty,Layout.node.injEq] at cx
    obtain ⟨i,o,u,e,p⟩ := ih _ _ m.parts.1 cx.1 (by omega)
    obtain ⟨j,q,v,g,t⟩ := jh _ _ m.parts.2 cx.2 (by omega)
    have ad := Free.allowed_at m dirty
    rw [← o,← q] at ad
    obtain ⟨adm,k,ori,alt,dif,sz⟩ := cell_parent i j ad (by omega)
    refine ⟨k,by simp only [lab,ori,o,q],by omega,?_,?_⟩
    · rw [Machine.run,e,g,cost,← o,← q,alt,dif]
      simp only [Machine.combine,eighteen,Prod.mk.injEq]
      exact ⟨trivial,by omega⟩
    · rw [Machine.run,p,t,cost,← o,← q,alt,dif]
      simp only [Machine.combine,sixteen,Free.transitions _ _ adm,redirect_pack,
        Prod.mk.injEq]
      exact ⟨trivial,by omega⟩

theorem answers (x : Layout) (cx : contract x = x) (n : front x ≤ 11) :
    eighteen.value x = (score x : Int) ∧ sixteen.value x = (score x : Int) := by
  obtain ⟨i,o,_,p,q⟩ := product _ _ _ (outside x) cx n
  have marks := sound (outside x)
  have zero : lab x false false = 0 := by
    apply (show ∀ j : Q, l j = false → r j = false → j = 0 from by decide +kernel)
    · exact marks.1
    · exact marks.2.1
  have d := cell_root i (o.trans zero)
  rw [d,Int.add_zero] at p q
  simp only [Machine.value,outsideMarks,p,q,score]
  exact ⟨Int.add_zero _,Int.add_zero _⟩

theorem passes_eleven :
    Uses eighteen names18 ∧ names18.length = 18 ∧ eighteen.Labelled ∧ Through eighteen 11 ∧
    Uses sixteen names16 ∧ names16.length = 16 ∧ Through sixteen 11 :=
  ⟨labels18,by decide +kernel,labelled,fun x h n => (answers x h n).1,
    labels16,by decide +kernel,fun x h n => (answers x h n).2⟩

end Rotation.Truncated
