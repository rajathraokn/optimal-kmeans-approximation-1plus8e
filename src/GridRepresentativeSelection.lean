import GridOrdinalGeometry
import RepresentativeBundles
import OAI.Combinatorics.KMedian.Optimization.LPMinimumSelection
import OAI.Combinatorics.KMedian.Preparation.RationalRepresentatives

namespace KMeansLP.GridGeometry
open KMeansNearestPieces KMeansGridBundles
open OAI.MetricKMedian Preparation
noncomputable section

private theorem first_eq {n : ℕ} (a : Fin n) (l : List (Fin n)) (V : Fin n → ℚ)
    (ord : (a::l).Pairwise (earlier V)) (hn : (a::l).toFinset.Nonempty) :
    firstNearest (a::l).toFinset V hn = a := by
  let c := firstNearest (a::l).toFinset V hn
  have ha : a ∈ (a::l).toFinset := List.mem_toFinset.mpr List.mem_cons_self
  have hc := firstNearest_spec (a::l).toFinset V hn
  rcases List.mem_cons.mp (List.mem_toFinset.mp hc.1) with e | e
  · exact e
  · have early := (List.pairwise_cons.mp ord).1 _ e
    have le := hc.2 a ha
    rcases early with h | ⟨eq,h⟩
    · exact False.elim ((not_lt_of_ge le) h)
    · exact False.elim ((not_lt_of_ge (LPBinary.firstNearest_le _ V hn a ha eq)) h)

theorem choose_select {n : ℕ} (d : Fin n → Fin n → ℚ) (V : Fin n → ℚ) (K : ℚ)
    (refl : ∀ i, d i i ≤ K*V i) (fuel : ℕ) (xs : List (Fin n)) (ord : xs.Pairwise (earlier V)) :
    (choose (fun i j => decide (d i j ≤ K*V j)) fuel xs).toFinset =
      RationalRepresentatives.select (fun i j => d j i) V K fuel xs.toFinset := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => simp [choose,RationalRepresentatives.select]
    | cons a xs =>
      let S := (a::xs).toFinset
      have hn : S.Nonempty := ⟨a,List.mem_toFinset.mpr List.mem_cons_self⟩
      have fst := first_eq a xs V ord hn
      let rest := xs.filter (fun j => !(decide (d a j ≤ K*V j)))
      have eq : rest.toFinset = S.filter (fun j => K*V j < d a j) := by
        ext j
        simp only [rest,List.mem_toFinset,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not,
          not_le,Finset.mem_filter,S,List.mem_cons]
        by_cases e : j=a
        · subst j; simp [not_lt_of_ge (refl a)]
        · simp [e]
      rw [choose,List.toFinset_cons]
      change insert a (choose _ k rest).toFinset = _
      have sorted : rest.Pairwise (earlier V) := (List.pairwise_cons.mp ord).2.filter _
      rw [RationalRepresentatives.select,dite_eq_left hn,fst,ih rest sorted,eq]

private theorem choose_map {X Y : Type} (f : X → Y) (near : Y → Y → Bool) (k : ℕ) (l : List X) :
    choose near k (l.map f) = (choose (fun i j => near (f i) (f j)) k l).map f := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons a l => simp only [List.map_cons,choose,List.filter_map,Function.comp_def,ih]

theorem representatives_map {X Y : Type} (f : X → Y) (V : Y → ℚ) (d : Y → Y → ℚ) (M : ℚ) (l : List X) :
    KMeansGridBundles.representatives (l.map f) V d M =
      (KMeansGridBundles.representatives l (fun a => V (f a)) (fun a b => d (f a) (f b)) M).map f := by
  unfold KMeansGridBundles.representatives
  rw [List.length_map,←List.map_mergeSort (r:=fun i j => decide (V (f i) ≤ V (f j)))
    (s:=fun i j => decide (V i ≤ V j)) (fun _ _ _ _ => rfl),choose_map]

theorem representatives_all {n : ℕ} (d : Fin n → Fin n → ℚ) (V : Fin n → ℚ) (M : ℚ)
    (ref : ∀ i, (d i i)^2 ≤ 4*M^2*V i) :
    (KMeansGridBundles.representatives (List.finRange n) V d M).toFinset =
      RationalRepresentatives.select (fun i j => (d j i)^2) V (4*M^2) n Finset.univ := by
  let l := List.finRange n
  let s := l.mergeSort (fun a b => decide (V a ≤ V b))
  have ord : s.Pairwise (earlier V) := stable_price_sort V l (by simp [l,List.pairwise_iff_getElem])
  have all : s.toFinset = Finset.univ := by ext a; simp [s,l]
  have h := choose_select (fun a b => (d a b)^2) V (4*M^2) ref n s ord
  simpa only [KMeansGridBundles.representatives,List.length_finRange,all,s,l] using h

#print axioms choose_select
#print axioms representatives_all
end
end KMeansLP.GridGeometry
