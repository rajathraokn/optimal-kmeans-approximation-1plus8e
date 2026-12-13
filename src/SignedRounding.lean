import Stars
import StageA

/-! The three signed blocks of GP.15 and the pre-clipping bound GP.22. -/
namespace KMeansSignedGrid
open KMeansLinkedGrid KMeansStageA KMeansChordObjective KMeansStarPlan
open scoped BigOperators
variable {ι : Type*} [LinearOrder ι]

def plusSet (E : Finset ι) (u : Point ι) := E.filter (fun i => 0<u i)
def freeSet (E : Finset ι) (u : Point ι) := E.filter (fun i => u i=0)
def minusSet (E : Finset ι) (u : Point ι) := E.filter (fun i => u i<0)
def weight (u : Point ι) (i : ι) := if u i<0 then -u i else 1

theorem partition (E : Finset ι) (u : Point ι) :
    let A := plusSet E u
    let B := freeSet E u
    let N := minusSet E u
    Disjoint A B ∧ Disjoint A N ∧ Disjoint B N ∧ A∪B∪N=E := by
  refine ⟨?_,?_,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ l r => (Finset.mem_filter.mp l).2.ne' (Finset.mem_filter.mp r).2
  · apply Finset.disjoint_left.mpr
    intro i l r
    have left : 0<u i := (Finset.mem_filter.mp l).2
    have right : u i<0 := (Finset.mem_filter.mp r).2
    exact lt_asymm left right
  · exact Finset.disjoint_left.mpr fun _ l r => (Finset.mem_filter.mp r).2.ne (Finset.mem_filter.mp l).2
  · ext i
    simp only [plusSet,freeSet,minusSet,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro ((h|h)|h) <;> exact h.1
    · intro hi
      rcases lt_trichotomy (u i) 0 with l|z|r
      · exact Or.inr ⟨hi,l⟩
      · exact Or.inl (Or.inr ⟨hi,z⟩)
      · exact Or.inl (Or.inl ⟨hi,r⟩)

omit [LinearOrder ι] in
theorem signed_sum (E : Finset ι) (u x : Point ι) (unit : ∀ i ∈ E,0<u i → u i=1) :
    (∑ i ∈ E,u i*x i)=(∑ i ∈ plusSet E u,x i)-∑ i ∈ minusSet E u,weight u i*x i := by
  rw [plusSet,minusSet,Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rcases lt_trichotomy (u i) 0 with l|z|r
  · simp only [if_pos l,if_neg (not_lt.mpr l.le),weight,neg_mul,zero_sub,neg_neg]
  · simp [z]
  · rw [if_pos r,if_neg (not_lt.mpr r.le),unit i hi r,one_mul,sub_zero]

def planned (E : Finset ι) (u q : Point ι) (base : Quadratic ι) (ts : List (Term ι)) :=
  let β := weight u
  let box := width β q
  raw β q (rounded (aggregate box base ts) (plusSet E u) (freeSet E u) (minusSet E u) box (start β q))

theorem signed_change (E : Finset ι) (u q : Point ι) (base : Quadratic ι) (ts : List (Term ι))
    (unit : ∀ i ∈ E,0<u i → u i=1) (pos : ∀ i ∈ E,0≤q i)
    (baseOk : ∀ S ∈ [plusSet E u,freeSet E u,minusSet E u],base.admissible S)
    (terms : ∀ t ∈ ts, 0≤t.weight ∧ t.indices.Nodup ∧ ∀ i ∈ t.indices,∀ j ∈ t.indices,0≤t.coeff i*t.coeff j) :
    (∑ i ∈ E,u i*planned E u q base ts i)<(∑ i ∈ E,u i*q i)+1 := by
  let A := plusSet E u
  let B := freeSet E u
  let N := minusSet E u
  obtain ⟨ab,an,bn,all⟩ := partition E u
  have positive (i : ι) (_ : i ∈ A∪B∪N) : 0<weight u i := by
    unfold weight
    split <;> rename_i h
    · exact neg_pos.mpr h
    · norm_num
  have ones (i : ι) (h : i ∈ A∪B) : weight u i=1 := by
    rcases Finset.mem_union.mp h with l|z
    · exact if_neg (not_lt.mpr (show 0<u i from (Finset.mem_filter.mp l).2).le)
    · exact if_neg (not_lt.mpr (Finset.mem_filter.mp z).2.ge)
  have init (i : ι) (h : i ∈ A∪B∪N) : 0≤q i := pos i (all ▸ h)
  obtain ⟨_,err,neg,_,_⟩ := weighted base ts A B N (weight u) q ab an bn positive ones init baseOk terms
  let X := planned E u q base ts
  change |(∑ i ∈ A,X i)-(∑ i ∈ A,q i)|<1 at err
  change (∑ i ∈ N,weight u i*X i)=(∑ i ∈ N,weight u i*q i) at neg
  rw [signed_sum E u _ unit,signed_sum E u q unit]
  change (∑ i ∈ A,X i)-(∑ i ∈ N,weight u i*X i) < (∑ i ∈ A,q i)-(∑ i ∈ N,weight u i*q i)+1
  linarith only [(abs_lt.mp err).2,neg]

omit [LinearOrder ι] in
/-- Every nonspecial contribution equals its planned signed count; the
single special settlement has discrepancy less than two. The global
raw mass therefore exceeds its initial signed plan by less than three
grid units. This also covers runs with no fractional star. -/
theorem raw_bound (E : Finset ι) (signed q X realized : Point ι)
    (g initial reserve : ℚ) (hg : 0 < g) (reference : initial=reserve+g*(∑ i ∈ E,signed i*q i))
    (rounding : (∑ i ∈ E,signed i*X i)<(∑ i ∈ E,signed i*q i)+1)
    (settled : (∀ i ∈ E,realized i=signed i*X i) ∨ ∃ e ∈ E,
      realized e-signed e*X e<2 ∧ ∀ i ∈ E,i≠e → realized i=signed i*X i) :
    reserve+g*(∑ i ∈ E,realized i) < initial+3*g := by
  have discrepancy : (∑ i ∈ E,realized i)-(∑ i ∈ E,signed i*X i)<2 := by
    rcases settled with all|⟨e,he,extra,other⟩
    · rw [Finset.sum_congr rfl all,sub_self]; norm_num
    · rw [← Finset.sum_sub_distrib,Finset.sum_eq_single e]
      · exact extra
      · intro i hi different
        rw [other i hi different,sub_self]
      · exact fun h => False.elim (h he)
  have gap : (∑ i ∈ E,realized i)<(∑ i ∈ E,signed i*q i)+3 := by linarith
  nlinarith only [reference,mul_lt_mul_of_pos_left gap hg]

theorem star_unit {κ T : Type*} [DecidableEq κ] [DecidableEq T] (S : Finset κ)
    (assignment : κ → Finset T) (owner : T → Option κ) (e : Id T κ) :
    0 < flag e-((targets S assignment owner e).card:ℚ) →
      flag e-((targets S assignment owner e).card:ℚ)=1 := by
  cases e with
  | direct i =>
    change 0<1-((S.filter _).card:ℚ) → 1-((S.filter _).card:ℚ)=1
    intro pos
    have low : ((S.filter (fun s => i ∈ outside assignment owner s)).card:ℚ)<1 := by linarith
    have zero : (S.filter (fun s => i ∈ outside assignment owner s)).card=0 := by
      have h : (S.filter (fun s => i ∈ outside assignment owner s)).card < 1 := by exact_mod_cast low
      omega
    simp [zero]
  | transport s t => simp [flag,targets]
  | extra s => simp [flag,targets]

#print axioms signed_change
#print axioms raw_bound
end KMeansSignedGrid
