import Handoff

/-! The initial chord evaluation of the implemented Stage B program and
its comparison to the Stage A near-client shortfall estimator (GP.27–28). -/
namespace KMeansGridEstimator
open KMeansStageB KMeansPhysicalGrid KMeansLinkedGrid KMeansBundleClosing KMeansChordObjective
open scoped BigOperators
variable {ι J κ : Type*} [LinearOrder ι] [LinearOrder J] [DecidableEq κ]

def startClient (F : Finset ι) (g : ℚ) (q price : Point ι) (plan : Plan ι κ) :=
  let m := model F g q price plan
  actual m.base m.terms (remainder q)+variance (intervalWidth q) m.terms (remainder q)

theorem start_sum (C : Finset J) (F : Finset ι) (d : ℕ) (q : Point ι) (price : J → Point ι)
    (plan : J → Plan ι κ) :
    startingBound C F d q price plan=∑ j ∈ C,startClient F (1/(d:ℚ)) q (price j) (plan j) := by
  let f := fun j => model F (1/(d:ℚ)) q (price j) (plan j)
  let x := remainder q
  let u := intervalWidth q
  have v (l : List J) : variance u (combine f l).terms x =
      (l.map (fun j => variance u (f j).terms x)).sum := by
    induction l with
    | nil => simp [combine,variance]
    | cons j l ih =>
      change variance u ((f j).terms++(combine f l).terms) x = _
      simp only [variance,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at ⊢
      rw [show (List.map (fun t => t.weight*error u t.coeff x t.indices) (combine f l).terms).sum = _ from ih]
      rfl
  change actual (combine f _).base (combine f _).terms x+variance u (combine f _).terms x=_
  rw [combine_value,v]
  have finite (a : J → ℚ) : ((C.sort (· ≤ ·)).map a).sum = ∑ j ∈ C,a j :=
    ((C.sort_perm_toList _).map a).sum_eq.trans (Finset.sum_map_toList _ _)
  rw [finite,finite,← Finset.sum_add_distrib]
  rfl

def offered (g : ℚ) (q : Point ι) (T : Finset ι) (v : Point ι) (i : ι) :=
  if i ∈ T then g*q i else v i

theorem near_start (F H T : Finset ι) (g L ν : ℚ) (q price v : Point ι)
    (range : ∀ i ∈ F, 0 ≤ q i) (hL : 0 ≤ L) (hν : 0 < ν) :
    startClient F g q price (Plan.near (κ:=κ) H T v L ν) ≤
      (∑ i ∈ F,price i*offered g q T v i)+
      L*(((1-∑ i ∈ F,offered g q T v i)^2+g^2*(∑ i ∈ F.filter (· ∈ T),q i))/(4*ν)+ν) := by
  let A := F.filter (· ∈ T)
  let z := remainder q
  let u := intervalWidth q
  have eq (i : ι) : baseOffer g q T v i+(if i ∈ T then g*z i else 0)=offered g q T v i := by
    by_cases h : i ∈ T
    · simp [baseOffer,z,remainder,offered,h]; ring
    · simp [baseOffer,offered,h]
  have var : error u (fun _ => -g) z (A.sort (· ≤ ·)) ≤ g^2*(∑ i ∈ A, q i) := by
    have fe (i : ι) (hi : i ∈ A) : z i*(u i-z i)≤q i := by
      have low := Nat.floor_le (range i (Finset.mem_filter.mp hi).1)
      have rest : 0≤z i := sub_nonneg.mpr low
      have less : z i ≤ q i := sub_le_self _ (Nat.cast_nonneg _)
      have width : u i ≤ 1 := by dsimp [u,intervalWidth]; split <;> norm_num
      have h := mul_le_mul_of_nonneg_left (show u i-z i ≤ 1 by linarith) rest
      linarith
    have finite (a : ι → ℚ) : ((A.sort (· ≤ ·)).map a).sum = ∑ i ∈ A,a i :=
      ((A.sort_perm_toList _).map a).sum_eq.trans (Finset.sum_map_toList _ _)
    rw [error,finite,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    calc
      (-g)^2*z i*(u i-z i)=g^2*(z i*(u i-z i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (fe i hi) (sq_nonneg _)
  dsimp only [startClient]
  rw [model_value]
  simp only [charge,ClientCharge.value,model,variance,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  change (∑ i ∈ F,price i*(baseOffer g q T v i+(if i ∈ T then g*z i else 0)))+
    L*((1-∑ i ∈ F,(baseOffer g q T v i+(if i ∈ T then g*z i else 0)))^2/(4*ν)+ν)+
    (L/(4*ν))*error u (fun _ => -g) z (A.sort (· ≤ ·)) ≤ _
  simp only [eq]
  have bound := mul_le_mul_of_nonneg_left var (div_nonneg hL (by positivity : 0 ≤ 4*ν))
  linarith only [bound,show (∑ i ∈ F,price i*offered g q T v i)+
      L*(((1-∑ i ∈ F,offered g q T v i)^2+g^2*(∑ i ∈ A,q i))/(4*ν)+ν) =
      (∑ i ∈ F,price i*offered g q T v i)+L*((1-∑ i ∈ F,offered g q T v i)^2/(4*ν)+ν)+
        (L/(4*ν))*(g^2*(∑ i ∈ A,q i)) by ring]

omit [DecidableEq κ] in
theorem clip_bridge (G : Finset κ) (w z c : κ → ℚ) (U Uout K : ℚ)
    (positive : ∀ s ∈ G, 0 ≤ w s) (overlap : ∑ s ∈ G,w s ≤ K)
    (small : ∀ s ∈ G, c s ≤ 1/2) (unit : U+∑ s ∈ G,w s*(1-c s)=1) :
    (1-(Uout+∑ s ∈ G,w s*(1-min (z s) (1/2))))^2 ≤
      2*(U-Uout)^2+2*K*∑ s ∈ G,w s*(z s-c s)^2 := by
  have identity : 1-(Uout+∑ s ∈ G,w s*(1-min (z s) (1/2))) =
      (U-Uout)+∑ s ∈ G,w s*(min (z s) (1/2)-c s) := by
    have dec : (∑ s ∈ G,w s*(1-c s)) = (∑ s ∈ G,w s*(1-min (z s) (1/2)))+
        ∑ s ∈ G,w s*(min (z s) (1/2)-c s) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    linarith only [unit,dec]
  rw [identity]
  let v := fun s => min (z s) (1/2)-c s
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul G
    (r := fun s => w s*v s) (f := w) (g := fun s => w s*(v s)^2) positive
    (fun s hs => mul_nonneg (positive s hs) (sq_nonneg _)) (fun _ _ => by ring)
  have diff (s : κ) (hs : s ∈ G) : (v s)^2 ≤ (z s-c s)^2 := by
    by_cases hz : z s ≤ 1/2
    · dsimp only [v]; rw [min_eq_left hz]
    · dsimp [v]
      rw [min_eq_right (le_of_not_ge hz)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (small s hs)) (by linarith) 2
  have cmp := Finset.sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left (diff s hs) (positive s hs))
  have lift := mul_le_mul overlap cmp (Finset.sum_nonneg fun s hs => mul_nonneg (positive s hs) (sq_nonneg _))
    ((Finset.sum_nonneg positive).trans overlap)
  change ((U-Uout)+∑ s ∈ G,w s*v s)^2 ≤ _
  nlinarith only [cs.trans lift,sq_nonneg ((U-Uout)-∑ s ∈ G,w s*v s)]

theorem near_handoff (F H T : Finset ι) (G : Finset κ) (g L ν K : ℚ) (q price v : Point ι)
    (w z c : κ → ℚ) (U Uout : ℚ) (range : ∀ i ∈ F, 0 ≤ q i)
    (hg : 0 ≤ g) (hL : 0 ≤ L) (hν : 0 < ν)
    (positive : ∀ s ∈ G, 0 ≤ w s) (overlap : ∑ s ∈ G,w s ≤ K)
    (small : ∀ s ∈ G, c s ≤ 1/2) (unit : U+∑ s ∈ G,w s*(1-c s)=1)
    (eq : (∑ i ∈ F,offered g q T v i)=Uout+∑ s ∈ G,w s*(1-min (z s) (1/2)))
    (variableMass : g*(∑ i ∈ F.filter (· ∈ T),q i)≤K) :
    startClient F g q price (Plan.near (κ:=κ) H T v L ν) ≤
      (∑ i ∈ F,price i*offered g q T v i)+
      L*((2*(U-Uout)^2+2*K*(∑ s ∈ G,w s*(z s-c s)^2)+g*K)/(4*ν)+ν) := by
  refine (near_start F H T g L ν q price v range hL hν).trans ?_
  rw [eq]
  have a := clip_bridge G w z c U Uout K positive overlap small unit
  have b := mul_le_mul_of_nonneg_left variableMass hg
  have budget := add_le_add a (show g^2*(∑ i ∈ F.filter (· ∈ T),q i) ≤ g*K by linarith only [b,
    show g^2*(∑ i ∈ F.filter (· ∈ T),q i)=g*(g*(∑ i ∈ F.filter (· ∈ T),q i)) by ring])
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_left (div_le_div_of_nonneg_right budget (by positivity)) ν) hL) _

#print axioms near_handoff
end KMeansGridEstimator
