import Rotation.Seventeen

/-!
Finite observations of a competitor. The size parameter is an upper bound
on the number of terminals already present. It excludes any future context.
All charges are integers. Only the final result on a closed input is tested.
-/
namespace Rotation.Finite
open Layout

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure Key where
  q : Q
  n : Nat
  deriving DecidableEq, Repr

def Through (M : Machine α) (N : Nat) :=
  ∀ x, contract x = x → front x ≤ N → M.value x = (score x : Int)

def Fits (a : Key) (x : Layout) : Prop :=
  contract x = x ∧ front x ≤ a.n ∧ Rim x (l a.q) (r a.q) ∧
  (clean x → idle a.q) ∧ lab x (l a.q) (r a.q) = a.q

def Hit (M : Machine α) (a : Key) (s : α) (u : Int) :=
  ∃ x, Fits a x ∧ M.run x (rim a.q) = (s,(cost x (l a.q) (r a.q) : Int) + u)

def fragment (i : Q) : Layout :=
  if i = 0 then d else if i = 2 then node d c else if i = 4 then node c d else sample i

def start (i : Q) : Key := ⟨i,front (fragment i)⟩

def labelOf (M : Machine α) (i : Q) := M.label (fragment i) (rim i)

variable {α : Type} {M : Machine α} {a b : Key} {s t : α} {u v : Int} {N : Nat}

theorem fragment_fits (i : Q) : Fits (start i) (fragment i) := by
  have h : ∀ k : Q, let x := fragment k
      contract x = x ∧ (l k → first x) ∧ (r k → last x) ∧
      (clean x → idle k) ∧ lab x (l k) (r k) = k := by decide +kernel
  obtain ⟨e,f,g,p,q⟩ := h i
  exact ⟨e,Nat.le_refl _,⟨f,g⟩,p,q⟩

theorem initial (M : Machine α) (i : Q) : ∃ u, Hit M (start i) (labelOf M i) u := by
  refine ⟨(M.run (fragment i) (rim i)).2 - cost (fragment i) (l i) (r i),
    _,fragment_fits i,?_⟩
  refine Prod.ext rfl ?_
  simp [start]
  omega

theorem Hit.weaken (h : Hit M a s u) (q : a.q = b.q) (n : a.n ≤ b.n) : Hit M b s u := by
  obtain ⟨x,⟨cx,hx,fx,p,e⟩,r⟩ := h
  refine ⟨x,⟨cx,Nat.le_trans hx n,?_,?_,?_⟩,?_⟩ <;> rw [← q] <;> assumption

theorem Hit.occurs (h : Hit M a s u) :
    ∃ x, Occurs x (rim a.q) ∧ M.label x (rim a.q) = s := by
  obtain ⟨x,⟨cx,_,⟨fx,lx⟩,_,_⟩,run⟩ := h
  have occur : Occurs x (rim a.q) := by
    refine ⟨Free.closeAt (l a.q) (r a.q),?_⟩
    unfold OpenAt rim Free.closeAt
    cases p : l a.q <;> cases q : r a.q <;>
      simp [p,q] at fx lx <;>
      simp [outsideMarks,fill,marks,wrap,inward,gap,clean,first,last,contract,cx,fx,lx]
  exact ⟨x,occur,by rw [Machine.label,run]⟩

theorem Hit.member {bank} (use : Uses M bank) (h : Hit M a s u) : s ∈ bank := by
  obtain ⟨x,p,rfl⟩ := h.occurs
  exact use x _ p

theorem Hit.closed (h : Hit M a s u) (ok : Through M N) (root : a.q = 0) (n : a.n ≤ N) :
    u + M.finish s = 0 := by
  obtain ⟨x,⟨cx,hx,_⟩,e⟩ := h
  have answer := ok x cx (Nat.le_trans hx n)
  rw [root] at e
  change M.run x outsideMarks = (s, (score x : Int) + u) at e
  simp only [Machine.value,Machine.label,e] at answer
  omega

def merged (a b : Key) : Key := ⟨join a.q b.q, a.n + b.n⟩
def active (a b : Key) : Bool :=
  r a.q && l b.q && !(idle a.q && idle b.q)

theorem Hit.joined (ha : Hit M a s u) (hb : Hit M b t v) (e : active a b) :
    Hit M (merged a b) (M.step s t).1 (u + v + (M.step s t).2 - fee a.q b.q) := by
  obtain ⟨x,⟨cx,nx,rx,dx,hx⟩,ex⟩ := ha
  obtain ⟨y,⟨cy,ny,ry,dy,hy⟩,ey⟩ := hb
  simp only [active,Bool.and_eq_true,Bool.not_eq_true'] at e
  obtain ⟨⟨right,left⟩,dirty⟩ := e
  have g : gap x y = true := by simp [gap,rx.right right,ry.left left]
  have d : (clean x && clean y) = false := by
    apply Bool.eq_false_iff.mpr
    simp only [ne_eq,Bool.and_eq_true]
    rintro ⟨p,q⟩
    simp [dx p,dy q] at dirty
  obtain ⟨f,k,_⟩ := closure _ _ (right.trans left.symm)
  refine ⟨node x y,⟨by simp [contract,d,cx,cy],?_,?_,by simp [clean,d],?_⟩,?_⟩
  · simp only [front,d,merged,Bool.false_eq_true,↓reduceIte]
    exact Nat.add_le_add nx ny
  · simp only [merged,f,k]
    exact ⟨rx.left,ry.right⟩
  · rw [right] at hx
    rw [left] at hy
    simp only [merged,lab,f,k,g,hx,hy]
  · unfold rim at ex ey
    rw [right] at ex hx
    rw [left] at ey hy
    simp only [merged,rim,Machine.run,f,k,g,ex,ey,cost,hx,hy,Machine.combine,Prod.mk.injEq]
    exact ⟨trivial,by omega⟩

/-- A collision observed from two runs. The difference is left offset
minus right offset. A common sibling cancels its own offset and the charge
of the competitor's join. -/
def Twin (M : Machine α) (s : α) (a b : Key) (d : Int) :=
  ∃ u v, Hit M a s u ∧ Hit M b s v ∧ u - v = d

abbrev Act := Bool × Q
abbrev Route := List Act

def advance (a : Key) (op : Act) : Option (Key × Int) :=
  let x := if op.1 then start op.2 else a
  let y := if op.1 then a else start op.2
  if active x y then some (merged x y,fee x.q y.q) else none

def follow (a : Key) : Route → Option (Key × Int)
  | [] => some (a,0)
  | op :: rest => do
    let (x,i) ← advance a op
    let (y,j) ← follow x rest
    return (y,i+j)

variable {d : Int} {a' b' : Key} {p q : Int}

theorem Twin.step (twin : Twin M s a b d) {op : Act}
    (h : advance a op = some (a',p)) (k : advance b op = some (b',q)) :
    ∃ t, Twin M t a' b' (d - p + q) := by
  obtain ⟨u,v,ha,hb,rfl⟩ := twin
  obtain ⟨f,i⟩ := op
  obtain ⟨z,x⟩ := initial M i
  cases f <;> simp [advance] at h k <;>
    obtain ⟨h1,rfl,rfl⟩ := h <;> obtain ⟨h2,rfl,rfl⟩ := k
  · exact ⟨_,_,_,ha.joined x h1,hb.joined x h2,by omega⟩
  · exact ⟨_,_,_,x.joined ha h1,x.joined hb h2,by omega⟩

theorem Twin.extend (twin : Twin M s a b d) {path : Route}
    (h : follow a path = some (a',p)) (k : follow b path = some (b',q)) :
    ∃ t, Twin M t a' b' (d - p + q) := by
  induction path generalizing a b s d p q with
  | nil =>
    simp [follow] at h k
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨rfl,rfl⟩ := k
    exact ⟨_,by simpa using twin⟩
  | cons op rest ih =>
    cases e : advance a op with
    | none => simp [follow,e] at h
    | some ap =>
      cases f : advance b op with
      | none => simp [follow,f] at k
      | some bq =>
        obtain ⟨x,i⟩ := ap
        obtain ⟨y,j⟩ := bq
        obtain ⟨t,t'⟩ := twin.step e f
        cases l : follow x rest with
        | none => simp [follow,e,l] at h
        | some xp =>
          cases r : follow y rest with
          | none => simp [follow,f,r] at k
          | some yq =>
            obtain ⟨x',i'⟩ := xp
            obtain ⟨y',j'⟩ := yq
            simp [follow,e,l] at h
            simp [follow,f,r] at k
            obtain ⟨rfl,rfl⟩ := h
            obtain ⟨rfl,rfl⟩ := k
            obtain ⟨z,vz⟩ := ih t' l r
            rw [show d - (i + i') + (j + j') = d - i + j - i' + j' by omega]
            exact ⟨z,vz⟩

def measured (N : Nat) (a b : Key) (path : Route) : Option Int :=
  match follow a path, follow b path with
  | some (x,i), some (y,j) =>
      if x.q == 0 && y.q == 0 && x.n ≤ N && y.n ≤ N then some (i-j) else none
  | _,_ => none

theorem Twin.measure (twin : Twin M s a b d) (ok : Through M N) {path : Route}
    {z : Int} (h : measured N a b path = some z) : d = z := by
  unfold measured at h
  split at h
  · rename_i x i y j hx hy
    simp at h
    obtain ⟨⟨⟨⟨r,r'⟩,n⟩,n'⟩,rfl⟩ := h
    obtain ⟨_,_,_,f,g,e⟩ := twin.extend hx hy
    have := f.closed ok r n
    have := g.closed ok r' n'
    omega
  · contradiction

def Different (M : Machine α) (a b : Key) :=
  ∀ ⦃s u v⦄, Hit M a s u → Hit M b s v → False

theorem Different.symm (h : Different M a b) : Different M b a :=
  fun _ _ _ x y => h y x

theorem Different.weaken (h : Different M a b)
    (ha : a'.q = a.q) (na : a'.n ≤ a.n)
    (hb : b'.q = b.q) (nb : b'.n ≤ b.n) : Different M a' b' :=
  fun _ _ _ x y => h (x.weaken ha na) (y.weaken hb nb)

def separates (N : Nat) (a b : Key) (p q : Route) : Bool :=
  match measured N a b p, measured N a b q with
  | some i, some j => i != j
  | _,_ => false

theorem separates_sound (ok : Through M N) {p q : Route} (h : separates N a b p q) :
    Different M a b := by
  intro s u v x y
  have twin : Twin M s a b (u-v) := ⟨_,_,x,y,rfl⟩
  unfold separates at h
  split at h
  · rename_i i j f g
    have hi := twin.measure ok f
    have hj := twin.measure ok g
    simp [← hi,← hj] at h
  · contradiction

theorem Through.restrict (h : Through M N) {n} (le : n ≤ N) : Through M n :=
  fun x e p => h x e (Nat.le_trans p le)

theorem counterexample (fail : ¬ Through M N) :
    ∃ p n, contract (layout p) = layout p ∧ front (layout p) ≤ N ∧
      Minimum Sync refresh p n ∧ M.value (layout p) ≠ (n : Int) := by
  unfold Through at fail
  obtain ⟨x,bad⟩ := Classical.not_forall.mp fail
  have cx : contract x = x := by
    by_cases h : contract x = x
    · exact h
    · exact (bad fun p => (h p).elim).elim
  have n : front x ≤ N := by
    by_cases h : front x ≤ N
    · exact h
    · exact (bad fun _ p => (h p).elim).elim
  obtain ⟨p,e⟩ := realized x
  refine ⟨p,score x,by rwa [e],by rwa [e],?_,?_⟩
  · apply (distance_iff ..).mp
    rw [e]
    exact exact_distance _
  · rw [e]
    exact fun f => bad fun _ _ => f

end Rotation.Finite
