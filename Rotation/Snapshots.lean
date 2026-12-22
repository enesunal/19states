import Rotation.Distance
namespace Rotation
open Layout
variable {x y z t : Layout} {a b : Bool} {h : H}

inductive Snapshot where
  | leaf
  | pair (x y : Snapshot)
  deriving DecidableEq
open Snapshot
abbrev Input := Snapshot × Snapshot

def align : Snapshot → Snapshot → Layout
  | leaf,leaf => c
  | pair x y,pair u v => node (align x u) (align y v)
  | _,_ => d

def layout (p : Input) := align p.1 p.2
def refresh (p : Input) := price (layout p)
def glue (p q : Input) : Input := (pair p.1 q.1,pair p.2 q.2)
theorem aligned (p q) : layout (glue p q) = node (layout p) (layout q) := rfl
theorem realized (x) : ∃ p, layout p = x := by
  induction x with
  | c => exact ⟨(leaf,leaf),rfl⟩
  | d => exact ⟨(leaf,pair leaf leaf),rfl⟩
  | node _ _ ih jh =>
    obtain ⟨p,rfl⟩ := ih
    obtain ⟨q,rfl⟩ := jh
    exact ⟨glue p q,rfl⟩

variable {p q : Input} {n : Nat}
theorem unpack (e : layout p = node x y) :
    ∃ u v, p = glue u v ∧ layout u = x ∧ layout v = y := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> simp [layout,align] at e
  next u v w z => exact ⟨(u,w),(v,z),rfl,e⟩

theorem equality (u v) : clean (align u v) ↔ u = v := by
  induction u generalizing v with
  | leaf => cases v <;> simp [align,clean]
  | pair x y ih jh => cases v <;> simp [align,clean,ih,jh]

inductive Sync : Input → Input → Prop where
  | fwd (u v w) : Sync (glue (glue u v) w) (glue u (glue v w))
  | bwd (u v w) : Sync (glue u (glue v w)) (glue (glue u v) w)
  | left {u v w} : Sync u v → Sync (glue u w) (glue v w)
  | right {u v w} : Sync u v → Sync (glue w u) (glue w v)

theorem Sync.project (e : Sync p q) : Turn (layout p) (layout q) := by
  induction e with
  | fwd => exact .fwd ..
  | bwd => exact .bwd ..
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Turn.lift (e : Turn x y) (a : layout p = x) : ∃ q, Sync p q ∧ layout q = y := by
  induction e generalizing p with
  | fwd =>
    obtain ⟨_,_,rfl,u,rfl⟩ := unpack a
    obtain ⟨_,_,rfl,rfl,rfl⟩ := unpack u
    exact ⟨_,.fwd ..,rfl⟩
  | bwd =>
    obtain ⟨_,_,rfl,rfl,v⟩ := unpack a
    obtain ⟨_,_,rfl,rfl,rfl⟩ := unpack v
    exact ⟨_,.bwd ..,rfl⟩
  | left _ ih =>
    obtain ⟨_,_,rfl,u,rfl⟩ := unpack a
    obtain ⟨_,s,rfl⟩ := ih u
    exact ⟨_,.left s,rfl⟩
  | right _ ih =>
    obtain ⟨_,_,rfl,rfl,v⟩ := unpack a
    obtain ⟨_,s,rfl⟩ := ih v
    exact ⟨_,.right s,rfl⟩

theorem project (s : Path Sync p q n) : Path Turn (layout p) (layout q) n := by
  induction s with
  | stop => exact .stop _
  | step e _ ih => exact .step e.project ih

theorem liftPath (s : Path Turn x y n) (a : layout p = x) :
    ∃ q, Path Sync p q n ∧ layout q = y := by
  induction s generalizing p with
  | stop => exact ⟨p,.stop _,a⟩
  | step e _ ih =>
    obtain ⟨_,u,v⟩ := e.lift a
    obtain ⟨_,s,rfl⟩ := ih v
    exact ⟨_,.step u s,rfl⟩

theorem best_iff (p) : Best Turn price (layout p) ↔ Best Sync refresh p := by
  constructor
  · exact fun low _ _ s => low _ _ (project s)
  · intro low _ _ s
    obtain ⟨_,u,rfl⟩ := liftPath s rfl
    exact low _ _ u

theorem distance_iff (p n) : Distance (layout p) n ↔ Minimum Sync refresh p n := by
  constructor
  · rintro ⟨⟨_,s,e⟩,b⟩
    obtain ⟨_,u,rfl⟩ := liftPath s rfl
    exact ⟨⟨_,u,(best_iff _).mp e⟩, fun _ _ w f => b _ _ (project w) ((best_iff _).mpr f)⟩
  · rintro ⟨⟨_,s,e⟩,b⟩
    refine ⟨⟨_,project s,(best_iff _).mpr e⟩,?_⟩
    intro _ _ w f
    obtain ⟨_,u,rfl⟩ := liftPath w rfl
    exact b _ _ u ((best_iff _).mp f)

theorem exact_minimum (p) : Minimum Sync refresh p (score (contract (layout p))) := by
  have k : score (contract (layout p)) = score (layout p) :=
    ((contract_eq _).2.2.2.2 false false).2
  rw [k]
  exact (distance_iff ..).mp (exact_distance _)
end Rotation
