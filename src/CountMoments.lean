import OpeningCount
import ReachedRounds
import FiniteSupport

namespace KMeansCountLaw
open KMeansHistory KMeansOpeningCount
open scoped BigOperators
variable {E : Type*} [DecidableEq E]

def chi (H S : Finset E) : ℝ := if H ⊆ S then 1 else 0

theorem chi_union (H K S : Finset E) : chi (H ∪ K) S = chi H S * chi K S := by
  by_cases a : H ⊆ S <;> by_cases b : K ⊆ S <;> simp [chi,Finset.union_subset_iff,a,b]

theorem chi_insert (H S : Finset E) (i : E) : chi H (insert i S) = chi (H.erase i) S := by
  have eq : H ⊆ insert i S ↔ H.erase i ⊆ S := by
    constructor
    · intro sub j hj
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
      exact (Finset.mem_insert.mp (sub mem)).resolve_left ne
    · intro sub j hj
      by_cases ne : j=i
      · simp [ne]
      · exact Finset.mem_insert_of_mem (sub (Finset.mem_erase.mpr ⟨ne,hj⟩))
  simp only [chi,eq]

theorem avg_insert (p : E → ℝ) (f : Finset E → ℝ) (xs : List E) (j : E) (S : Finset E) :
    avg p f xs (insert j S) = avg p (fun u => f (insert j u)) xs S := by
  induction xs generalizing S with
  | nil => rfl
  | cons i xs ih => simp only [avg,Finset.insert_comm i j,ih]

theorem independent_moment (p : E → ℝ) (xs : List E) (nd : xs.Nodup) (H : Finset E) :
    avg p (chi H) xs ∅ = if H ⊆ xs.toFinset then ∏ j ∈ H, p j else 0 := by
  induction xs generalizing H with
  | nil =>
    by_cases h : H = ∅ <;> simp [chi,avg,h]
  | cons i xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rw [avg,avg_insert]
    simp_rw [chi_insert]
    rw [ih nd,ih nd]
    simp only [List.toFinset_cons]
    by_cases hi : i ∈ H
    · have outside : ¬ H ⊆ xs.toFinset := fun sub => fresh (List.mem_toFinset.mp (sub hi))
      have truth : H ⊆ insert i xs.toFinset ↔ H.erase i ⊆ xs.toFinset := by
        constructor
        · intro sub j hj
          obtain ⟨ne,m⟩ := Finset.mem_erase.mp hj
          exact (Finset.mem_insert.mp (sub m)).resolve_left ne
        · intro sub j hj
          by_cases eq : j=i
          · simp [eq]
          · exact Finset.mem_insert_of_mem (sub (Finset.mem_erase.mpr ⟨eq,hj⟩))
      by_cases good : H.erase i ⊆ xs.toFinset <;> simp [outside,truth,good,Finset.mul_prod_erase _ _ hi]
    · have same : H ⊆ insert i xs.toFinset ↔ H ⊆ xs.toFinset :=
        ⟨fun h j hj => (Finset.mem_insert.mp (h hj)).resolve_left (fun eq => hi (eq ▸ hj)),
         fun h j m => Finset.mem_insert_of_mem (h m)⟩
      simp only [Finset.erase_eq_of_notMem hi,same]
      ring

theorem avg_plus (p : E → ℝ) (f g : Finset E → ℝ) (xs : List E) (S : Finset E) :
    avg p (fun s => f s+g s) xs S = avg p f xs S+avg p g xs S := by
  induction xs generalizing S with
  | nil => rfl
  | cons e xs ih => simp only [avg,ih]; ring

theorem avg_scale (p : E → ℝ) (r : ℝ) (f : Finset E → ℝ) (xs : List E) (S : Finset E) :
    avg p (fun s => r*f s) xs S = r*avg p f xs S := by
  induction xs generalizing S with
  | nil => rfl
  | cons e xs ih => simp only [avg,ih]; ring

inductive Span (U : Finset E) (k : ℕ) : (Finset E → ℝ) → Prop
  | atom (H : Finset E) (sub : H ⊆ U) (deg : H.card≤k) : Span U k (chi H)
  | plus {f g} : Span U k f → Span U k g → Span U k (fun s => f s+g s)
  | scale (r : ℝ) {f} : Span U k f → Span U k (fun s => r*f s)

theorem Span.zero (U : Finset E) (k : ℕ) : Span U k (fun _ => 0) := by
  simpa using (Span.atom (U:=U) (k:=k) ∅ (Finset.empty_subset _) (by simp)).scale 0

theorem Span.finSum (U : Finset E) (k : ℕ) (D : Finset I) (f : I → Finset E → ℝ)
    (h : ∀ i ∈ D, Span U k (f i)) : Span U k (fun s => ∑ i ∈ D, f i s) := by
  classical
  induction D using Finset.induction_on with
  | empty => simpa using Span.zero U k
  | insert j xs fresh ih =>
    simpa [fresh] using (h j (by simp)).plus (ih (fun i hi => h i (by simp [hi])))

theorem Span.prod {U : Finset E} {k d : ℕ} {f g : Finset E → ℝ} (hf : Span U k f)
    (hg : Span U d g) : Span U (k+d) (fun s => f s*g s) := by
  induction hf with
  | atom H sub deg =>
    induction hg with
    | atom K subK dK =>
      rw [show (fun s => chi H s*chi K s) = chi (H ∪ K) from funext (fun s => (chi_union H K s).symm)]
      exact Span.atom (H ∪ K) (Finset.union_subset sub subK)
        (Finset.card_union_le _ _ |>.trans (Nat.add_le_add deg dK))
    | plus h t ih ih' => simpa only [mul_add] using ih.plus ih'
    | scale r h ih => simpa only [mul_left_comm (chi H _) r] using ih.scale r
  | plus a b ih ih' => simpa only [add_mul] using ih.plus ih'
  | scale r a ih => simpa only [mul_assoc] using ih.scale r

theorem transfer {U : Finset E} {k : ℕ} (p : E → ℝ) (l : KMeansHistory.Law (Finset E))
    (mom : ∀ H ⊆ U, H.card≤k → expect l (chi H)=∏ j ∈ H, p j)
    {f : Finset E → ℝ} (poly : Span U k f) :
    expect l f = avg p f U.toList ∅ := by
  induction poly with
  | atom H s d => rw [mom H s d,independent_moment _ _ U.nodup_toList]; simp [s]
  | plus a b ha hb => rw [exp_add,avg_plus,ha,hb]
  | scale r a ha => rw [exp_mul,avg_scale,ha]

end KMeansCountLaw
