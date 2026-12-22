import Rotation.Minimum

/-!
Synchronized exchanges of the two children at a fork, also called twists.
The input marks and the additive interface stay fixed. Only the distance
objective changes. A turn can remove at most one separating cluster and
a twist preserves their number. Changing the word also requires a twist.
-/
namespace Rotation.Swap
open Layout

inductive Twist : Layout → Layout → Prop where
  | root (x y) : Twist (node x y) (node y x)
  | left {x y z} : Twist x y → Twist (node x z) (node y z)
  | right {x y z} : Twist x y → Twist (node z x) (node z y)

def Move (x y : Layout) := Turn x y ∨ Twist x y
abbrev Distance := Minimum Move price

variable {x y z : Layout} {n k : Nat}

theorem turn_symm (e : Turn x y) : Turn y x := by
  induction e with
  | fwd => exact .bwd ..
  | bwd => exact .fwd ..
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Twist.symm (e : Twist x y) : Twist y x := by
  induction e with
  | root => exact .root ..
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Move.symm (e : Move x y) : Move y x := e.imp turn_symm Twist.symm

theorem follow_back (p : Path Move x y n) (q : Path Move x z k) :
    ∃ r, Path Move y z r := by
  induction p generalizing k with
  | stop => exact ⟨_,q⟩
  | step e _ ih => exact ih (.step e.symm q)

def matchesCount : Layout → Nat
  | c => 1
  | d => 0
  | node x y => matchesCount x + matchesCount y

def clashes : Layout → Nat
  | c => 0
  | d => 1
  | node x y => clashes x + clashes y

def single (n : Nat) := if n = 1 then 1 else 0

def separation : Layout → Nat
  | c | d => 0
  | node x y => separation x + separation y + single (matchesCount x + matchesCount y)

theorem cost_turn (e : Turn x y) :
    matchesCount x = matchesCount y ∧ clashes x = clashes y ∧
      separation x ≤ separation y + 1 := by
  induction e with
  | fwd | bwd =>
    simp only [separation,clashes,matchesCount,Nat.add_assoc,single]
    grind
  | left _ ih | right _ ih =>
    simp only [separation,matchesCount,clashes,ih.1,ih.2.1]
    exact ⟨trivial,trivial,by omega⟩

theorem cost_twist (e : Twist x y) :
    matchesCount x = matchesCount y ∧ clashes x = clashes y ∧
      separation x = separation y := by
  induction e with
  | root => simp [separation,matchesCount,clashes,Nat.add_comm]
  | left _ ih | right _ ih =>
    simp [separation,matchesCount,clashes,ih.1,ih.2.1,ih.2.2]

theorem path_bound (p : Path Move x y n) :
    matchesCount x = matchesCount y ∧ clashes x = clashes y ∧
      separation x ≤ separation y + n ∧
      (floorSize x ≠ floorSize y → separation x + 1 ≤ separation y + n) := by
  induction p with
  | stop => simp
  | step e _ ih =>
    rcases e with t | t
    · obtain ⟨a,b,cost⟩ := cost_turn t
      exact ⟨a.trans ih.1,b.trans ih.2.1,by omega,fun h => by
        have := ih.2.2.2 (t.floor ▸ h)
        omega⟩
    · obtain ⟨a,b,cost⟩ := cost_twist t
      exact ⟨a.trans ih.1,b.trans ih.2.1,by omega,fun _ => by omega⟩

theorem clean_counts (e : clean x) :
    1 ≤ matchesCount x ∧ clashes x = 0 ∧ separation x = 0 := by
  induction x with
  | c => decide
  | d => contradiction
  | node x y ih jh =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp e
    have := ih u
    have := jh v
    simp only [separation,clashes,matchesCount,single]
    split <;> omega

/-- At least one clean piece remains if any matches are present. When
there are two matches, attaining that bound leaves no separating fork. -/
theorem count_bound (x : Layout) :
    clashes x + (if matchesCount x = 0 then 0 else 1) ≤ front x ∧
    (matchesCount x = 0 → separation x = 0) ∧
    (matchesCount x = 2 → front x ≤ clashes x + 1 → separation x = 0) := by
  induction x with
  | c | d => decide
  | node x y ih jh =>
    by_cases h : clean (node x y)
    · have := clean_counts h
      have := (ends h).2.2.2
      split <;> omega
    · simp only [clean] at h
      simp only [front,ite_eq_right h,separation,clashes,matchesCount,single]
      grind


theorem optimal (h : front x = clashes x + (if matchesCount x = 0 then 0 else 1)) :
    Best Move price x := by
  intro y k p
  obtain ⟨a,b,_⟩ := path_bound p
  rw [a,b] at h
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (by rw [h]; exact (count_bound y).1)) 1

theorem optimal_zero (h : front x = clashes x + (if matchesCount x = 0 then 0 else 1)) :
    Distance x 0 := ⟨⟨_,.stop _,optimal h⟩,fun _ _ _ _ => Nat.zero_le _⟩

def chain : Nat → Layout → Layout
  | 0,z => z
  | n+1,z => node d (chain n z)

/-- At depth zero use the single disagreement. It gives a further
distinguishable fragment without increasing the size of the largest test. -/
def probe : Nat → Layout
  | 0 => d
  | n+1 => chain (n+1) c

def test (n : Nat) := node c (probe n)
def answer (n : Nat) := if n = 0 then 0 else n+1

theorem chain_data (n : Nat) (z : Layout) :
    matchesCount (chain n z) = matchesCount z ∧
    clashes (chain n z) = n + clashes z ∧
    separation (chain n z) = separation z + n * single (matchesCount z) ∧
    front (chain n z) = n + front z ∧
    floorSize (chain n z) = n + floorSize z := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    obtain ⟨a,b,e,f,g⟩ := ih
    simp [chain,matchesCount,clashes,separation,front,floorSize,clean,gap,last,
      a,b,e,f,g,Nat.succ_mul] <;> omega

theorem probe_data (n : Nat) :
    contract (probe n) = probe n ∧ first (probe n) = false ∧
    clean (probe n) = false ∧ front (probe n) = n+1 := by
  have fixed (i : Nat) : contract (chain i c) = chain i c := by
    induction i with
    | zero => rfl
    | succ i ih => simp [chain,contract,clean,ih]
  cases n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n => exact ⟨fixed _,rfl,rfl,(chain_data _ _).2.2.2.1⟩

theorem test_data (n : Nat) : contract (test n) = test n ∧ front (test n) = n+2 := by
  obtain ⟨h,_,g,k⟩ := probe_data n
  simp [test,contract,clean,h,g,front,k]
  omega

-- The starting layout already attains the ordered optimum. The target
-- price drops once exchanges are allowed at common forks.
theorem ordered_test (n : Nat) : Rotation.Distance (test n) 0 := by
  have h : score (test n) = 0 := by
    apply (stop_iff _).mpr
    cases n with
    | zero => rfl
    | succ n =>
      rw [(test_data _).2]
      have g0 : gap c (chain (n+1) c) = false := rfl
      simp [test,probe,floorSize,g0,(chain_data (n+1) c).2.2.2.2]
      omega
  rw [← h]
  exact exact_distance _

theorem probe_exact (n : Nat) : Distance (probe n) 0 := by
  apply optimal_zero
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨a,b,_,f,_⟩ := chain_data (n+1) c
    rw [probe,f,a,b]
    simp [clashes,matchesCount,front]

theorem descend_right (p : Path Move x y n) (z : Layout) :
    Path Move (node z x) (node z y) n := by
  induction p with
  | stop => exact .stop _
  | step e _ ih =>
    apply Path.step _ ih
    exact e.imp Turn.right Twist.right

theorem join_clean (n : Nat) :
    Path Move (node (chain n c) c) (chain n (node c c)) n := by
  induction n with
  | zero => exact .stop _
  | succ n ih => exact .step (.inl (.fwd ..)) (descend_right ih _)

theorem test_exact (n : Nat) : Distance (test n) (answer n) := by
  cases n with
  | zero => exact optimal_zero (x := test 0) rfl
  | succ n =>
    let goal := chain (n+1) (node c c)
    have route : Path Move (test (n+1)) goal (n+1+1) :=
      .step (.inr (.root ..)) (join_clean _)
    have g : front goal = n+1+1 := (chain_data _ _).2.2.2.1
    have best : Best Move price goal := by
      apply optimal
      obtain ⟨a,b,_,f,_⟩ := chain_data (n+1) (node c c)
      unfold goal
      rw [f,a,b]
      simp [clashes,matchesCount,front,clean]
    refine ⟨⟨_,route,best⟩,?_⟩
    intro z k p bz
    obtain ⟨_,go⟩ := follow_back p route
    have optimalPrice := bz _ _ go
    have fz := (floor_bound z).2
    unfold price at optimalPrice
    obtain ⟨a,b,_,low⟩ := path_bound p
    obtain ⟨u,v,w,_,t⟩ := chain_data (n+1) c
    have g0 : gap c (chain (n+1) c) = false := rfl
    simp only [test,probe,matchesCount,clashes,separation,floorSize,g0,
      u,v,w,t] at a b low
    simp [single,Bool.toNat] at a b low
    have se : separation z = 0 := (count_bound z).2.2 (by omega) (by omega)
    simp [answer]
    omega

end Rotation.Swap
