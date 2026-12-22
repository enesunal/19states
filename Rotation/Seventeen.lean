import Rotation.Drift
namespace Rotation.Free
open Layout
variable {α : Type} {M : Machine α} {s : α} {u v : Int} {i j : Q}
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def exampleAt (i : Q) := if i == 2 then node d c else sample i
def witness (M : Machine α) (i : Q) := M.label (exampleAt i) (rim i)

private theorem examples : ∀ i : Q, 2 ≤ i.val →
    contract (exampleAt i) = exampleAt i ∧ first (exampleAt i) = l i ∧
    (r i → last (exampleAt i)) ∧ (clean (exampleAt i) → pureTag i) ∧
    lab (exampleAt i) (l i) (r i) = i := by decide +kernel

theorem seenWitness (M : Machine α) (h : 2 ≤ i.val) : ∃ u, Piece M i (witness M i) u := by
  obtain ⟨a,b,c,d,e⟩ := examples i h
  refine ⟨(M.run (exampleAt i) (rim i)).2 - cost (exampleAt i) (l i) (r i),
    _,exampleAt i,rfl,a,b,c,d,e,?_⟩
  refine Prod.ext rfl ?_; simp; omega

private theorem apart (bd : Bounded M) (p : Piece M i s u) (q : Piece M j s v)
    (lo : 2 ≤ i.val) (ord : i.val < j.val) (ne : rim i ≠ rim j) : False := by
  obtain ⟨_,six⟩ := seenWitness M (i := 6) (by decide)
  by_cases h : i = 2
  · subst i
    by_cases a : j = 3
    · subst j; exact noSwap bd p q (Or.inl rfl)
    by_cases b : j = 4
    · subst j; exact noSwap bd p q (Or.inr rfl)
    exact noPA bd six p q ((show ∀ j : Q, (2 : Q).val < j.val → j ≠ 3 → j ≠ 4 → 5 ≤ j.val by decide +kernel) j ord a b)
  have z : ∀ x y : Q, 3 ≤ x.val → x.val < y.val → rim x ≠ rim y →
      (x = 3 ∨ x = 4) ∧ 5 ≤ y.val := by decide +kernel
  obtain ⟨e,f⟩ := z i j ((show ∀ i : Q, 2 ≤ i.val → i ≠ 2 → 3 ≤ i.val by decide +kernel) i lo h) ord ne
  exact noAP bd six p e q f

theorem distinct (bd : Bounded M) (ok : M.Accurate)
    (a : 2 ≤ i.val) (b : 2 ≤ j.val) (e : witness M i = witness M j) : i = j := by
  obtain ⟨_,p⟩ := seenWitness M a
  obtain ⟨_,q⟩ := seenWitness M b
  rw [e] at p
  by_cases h : rim i = rim j
  · by_cases x : i = 2 ∨ j = 2
    · have f : ∀ i j : Q, rim i = rim j → 2 ≤ i.val → 2 ≤ j.val →
          i = 2 ∨ j = 2 → i = j := by decide +kernel
      exact f i j h a b x
    have hi : (i == 2) = false := by simp [show i ≠ 2 from fun e => x (.inl e)]
    have hj : (j == 2) = false := by simp [show j ≠ 2 from fun e => x (.inr e)]
    apply forced_same M (passes_of_accurate M ok) h
    simpa [witness,exampleAt,hi,hj,nameAt] using e
  by_cases lt : i.val < j.val
  · exact (apart bd p q a lt h).elim
  by_cases gt : j.val < i.val
  · exact (apart bd q p b gt (Ne.symm h)).elim
  apply Fin.ext; omega

def index (k : Fin 17) : Q := ⟨k.val+2,by omega⟩

theorem necessary {bank} (use : Uses M bank) (ok : M.Accurate) : 17 ≤ bank.length := by
  classical
  have inj : Function.Injective (fun k => witness M (index k)) := by
    intro i j e
    have h := distinct (bounded_offsets use ok) ok (i := index i) (j := index j)
      (by simp [index]) (by simp [index]) e
    simp [index] at h
    omega
  let d := (List.finRange 17).map (fun k => witness M (index k))
  have nodup : d.Nodup := (List.nodup_finRange 17).map _ (fun _ _ ne eq => ne (inj eq))
  have h := length_bound (ys := bank) nodup (by
    intro x mem
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,p⟩ := seenWitness M (i := index k) (by simp [index])
    exact in_bank use p)
  simpa [d] using h

/-- Dropping endpoint recovery changes the minimum to 17. The terminal input
    still includes both marks, and joins still see only the two child labels. -/
theorem exactly_seventeen :
    small.Accurate ∧ Uses small (List.finRange 17) ∧
    (∀ {β : Type} (N : Machine β) bank, Uses N bank → N.Accurate → 17 ≤ bank.length) :=
  ⟨sufficient,fun _ _ _ => by simp,fun _ _ use ok => necessary use ok⟩

theorem no_decoder (decode : Fin 17 → Marks) :
    ¬ ({ small with decode := decode } : Machine (Fin 17)).Labelled := by
  intro tags
  have a := tags _ _ (occurs_probe 0)
  have b := tags _ _ (occurs_probe 5)
  change decode 3 = (false,false) at a
  change decode 3 = (true,true) at b
  rw [a] at b
  contradiction
end Rotation.Free
