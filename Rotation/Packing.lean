import Rotation.Tests

/-!
Short proofs of non-collision. A vertex denotes either one run, or two runs
with a common state. The latter carry a difference of offsets relative to
the same, possibly unknown, constant d. Adjacent vertices cannot be assigned
the same state. An explicit list of 17 pairwise adjacent vertices therefore
exceeds a budget of 16 states. The check permits earlier non-collisions to
be used as lemmas, in order.
-/
namespace Rotation.Finite
open Layout
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

structure Block where
  x : Key
  y : Key
  deriving Repr

def Block.Holds (b : Block) (M : Machine α) := Different M b.x b.y

def Known (M : Machine α) (bs : List Block) := ∀ b ∈ bs, b.Holds M

def within (a b : Key) : Bool := a.q == b.q && a.n ≤ b.n

def excluded (bs : List Block) (x y : Key) : Bool :=
  bs.any fun b => within x b.x && within y b.y

variable {α : Type} {M : Machine α} {bs : List Block} {x y : Key} {s : α} {d : Int}

theorem excluded_sound (kn : Known M bs) (e : excluded bs x y) : Different M x y := by
  obtain ⟨b,mem,p⟩ := List.any_eq_true.mp e
  simp [within] at p
  exact Different.weaken (kn b mem) p.1.1 p.1.2 p.2.1 p.2.2

structure View where
  y : Key
  other : Option (Key × Int)
  deriving Repr

def Has (M : Machine α) (d : Int) (s : α) (t : View) :=
  match t.other with
  | none => ∃ v, Hit M t.y s v
  | some (x,e) => Twin M s x t.y (d + e)

variable {t w : View}

theorem Has.one (ht : Has M d s t) : ∃ v, Hit M t.y s v := by
  unfold Has at ht
  split at ht
  · exact ht
  · obtain ⟨_,_,_,p,_⟩ := ht
    exact ⟨_,p⟩

def clashes (bs : List Block) (t w : View) : Bool :=
  apart t.y w.y ||
  match t.other, w.other with
  | some (x,e), some (z,f) => comparable x z && comparable t.y w.y && e != f
  | some (x,_), none => excluded bs x w.y
  | none, some (z,_) => excluded bs z t.y
  | none, none => false

theorem clashes_sound (ok : Through M 14) (kn : Known M bs)
    (ht : Has M d s t) (hw : Has M d s w) (e : clashes bs t w) : False := by
  rcases Bool.or_eq_true_iff.mp e with h | h
  · obtain ⟨_,p⟩ := ht.one
    obtain ⟨_,q⟩ := hw.one
    exact apart_sound ok h p q
  · unfold Has at ht hw
    split at h
    · rename_i x i z j f g
      rw [f] at ht
      rw [g] at hw
      obtain ⟨_,_,p,q,r⟩ := ht
      obtain ⟨_,_,u,v,w⟩ := hw
      simp only [Bool.and_eq_true,bne_iff_ne] at h
      have := offset_unique ok p u h.1.1
      have := offset_unique ok q v h.1.2
      omega
    · rename_i x _ f g
      rw [f] at ht
      rw [g] at hw
      obtain ⟨_,_,p,_⟩ := ht
      obtain ⟨_,q⟩ := hw
      exact excluded_sound kn h p q
    · rename_i z _ f g
      rw [f] at ht
      rw [g] at hw
      obtain ⟨_,p⟩ := ht
      obtain ⟨_,_,q,_⟩ := hw
      exact excluded_sound kn h q p
    · contradiction

def clique (bs : List Block) : List View → Bool
  | [] => true
  | t :: rest => rest.all (clashes bs t) && clique bs rest

theorem fit (ok : Through M 14) (kn : Known M bs) {vs : List View} {names : List α}
    (reach : ∀ t ∈ vs, ∃ s ∈ names, Has M d s t)
    (e : clique bs vs) : vs.length ≤ names.length := by
  classical
  induction vs generalizing names with
  | nil => simp
  | cons t rest ih =>
    obtain ⟨s,mem,h⟩ := reach t (by simp)
    obtain ⟨pairs,tail⟩ := Bool.and_eq_true_iff.mp e
    have b := ih (names := names.erase s) (by
      intro w m
      obtain ⟨a,p,q⟩ := reach w (by simp [m])
      have ne : a ≠ s := by
        rintro rfl
        exact clashes_sound ok kn h q (List.all_eq_true.mp pairs w m)
      exact ⟨_,(List.mem_erase_of_ne ne).mpr p,q⟩) tail
    rw [List.length_erase_of_mem mem] at b
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

variable {bank : List α}

theorem enough (ok : Through M 14) (kn : Known M bs) (use : Uses M bank)
    {vs : List View} (reach : ∀ t ∈ vs, ∃ s, Has M d s t)
    (e : vs.length == 17 && clique bs vs) : 17 ≤ bank.length := by
  simp only [Bool.and_eq_true,beq_iff_eq] at e
  rw [← e.1]
  apply fit (d := d) ok kn _ e.2
  intro t ht
  obtain ⟨s,h⟩ := reach t ht
  obtain ⟨_,p⟩ := h.one
  exact ⟨s,p.member use,h⟩

inductive Ticket where
  | base : Q → Ticket
  | both : Route → Ticket
  deriving Repr

def plain (i : Q) : View := ⟨start i,none⟩

theorem plain_reach (M : Machine α) (d : Int) (i : Q) :
    Has M d (labelOf M i) (plain i) := initial M i

def describe (b : Block) : Ticket → Option View
  | .base i => some (plain i)
  | .both path => do
    let (x,i) ← follow b.x path
    let (y,j) ← follow b.y path
    return ⟨y,some (x,j-i)⟩

variable {b : Block}

theorem describe_sound (twin : Twin M s b.x b.y d) {k : Ticket}
    (h : describe b k = some t) : ∃ a, Has M d a t := by
  cases k with
  | base i =>
    simp [describe] at h
    exact h ▸ ⟨_,plain_reach M d i⟩
  | both path =>
    cases p : follow b.x path with
    | none => simp [describe,p] at h
    | some xi =>
      cases q : follow b.y path with
      | none => simp [describe,p,q] at h
      | some yj =>
        obtain ⟨x,i⟩ := xi
        obtain ⟨y,j⟩ := yj
        simp [describe,p,q] at h
        subst t
        obtain ⟨a,e⟩ := twin.extend p q
        refine ⟨a,?_⟩
        change Twin M a x y (d+(j-i))
        rwa [show d+(j-i) = d-i+j by omega]

def showAll (b : Block) : List Ticket → Option (List View)
  | [] => some []
  | k :: ks => do
    let t ← describe b k
    let ts ← showAll b ks
    return t :: ts

theorem showAll_sound (twin : Twin M s b.x b.y d) {ks : List Ticket} {vs : List View}
    (h : showAll b ks = some vs) : ∀ t ∈ vs, ∃ a, Has M d a t := by
  induction ks generalizing vs with
  | nil => simp [showAll] at h; subst vs; simp
  | cons k ks ih =>
    cases p : describe b k with
    | none => simp [showAll,p] at h
    | some t =>
      cases q : showAll b ks with
      | none => simp [showAll,p,q] at h
      | some ts =>
        simp [showAll,p,q] at h
        subst vs
        intro w hw
        rcases List.mem_cons.mp hw with rfl | mem
        · exact describe_sound twin p
        · exact ih q _ mem

def certificate (bs : List Block) (b : Block) (ks : List Ticket) : Bool :=
  match showAll b ks with
  | some vs => vs.length == 17 && clique bs vs
  | none => false

theorem certificate_sound (ok : Through M 14) (kn : Known M bs) (use : Uses M bank)
    (small : bank.length < 17) {ks} (e : certificate bs b ks) : b.Holds M := by
  intro s u v hx hy
  have p : Twin M s b.x b.y (u-v) := ⟨_,_,hx,hy,rfl⟩
  unfold certificate at e
  split at e
  · rename_i vs h
    exact Nat.not_le.mpr small (enough ok kn use (showAll_sound p h) e)
  · contradiction

def rows (bs : List Block) : List (Block × List Ticket) → Bool
  | [] => true
  | (b,ks) :: more => certificate bs b ks && rows (b :: bs) more

theorem rows_sound (ok : Through M 14) (kn : Known M bs) (use : Uses M bank)
    (small : bank.length < 17) {rs} (e : rows bs rs) : Known M (rs.map Prod.fst ++ bs) := by
  induction rs generalizing bs with
  | nil => exact kn
  | cons h rest ih =>
    obtain ⟨b,ks⟩ := h
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp e
    have one := certificate_sound ok kn use small head
    have next : Known M (b :: bs) := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | mem
      · exact one
      · exact kn _ mem
    intro w hw
    apply ih next tail
    simp at hw ⊢
    rcases hw with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)

end Rotation.Finite
