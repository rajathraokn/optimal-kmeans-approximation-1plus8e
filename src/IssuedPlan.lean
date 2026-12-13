import MarkedObjective

namespace KMeansStarPlan
open KMeansLinkedGrid KMeansFrozenStageA KMeansSpecialStar KMeansChordObjective KMeansStageA KMeansSignedGrid
open scoped BigOperators
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

structure Counts (I κ : Type*) where
  opening : I → ℕ
  nominal : I → ℕ
  activation : I → κ → ℕ

def Counts.observe (n : Counts I κ) (target : I → Finset κ) (mark : Option κ) (i : I) :=
  match mark with
  | none => n.nominal i
  | some s => if s ∈ target i then n.activation i s else n.nominal i

def integralCount (q y : Point I) (i : I) : ℕ := ⌊q i⌋₊+if y i=0 then 0 else 1

theorem integral_value (β q y : Point I) (i : I) (pos : 0<β i)
    (endpt : y i=0 ∨ y i=width β q i) : (integralCount q y i:ℚ)=raw β q y i := by
  by_cases z : y i=0
  · simp [integralCount,raw,z]
  · have eq := endpt.resolve_left z
    have widthOne : KMeansBundleClosing.intervalWidth q i=1 := by
      unfold KMeansBundleClosing.intervalWidth
      split
      · rename_i h
        exact False.elim (z (eq.trans (by change β i*(if q i=↑⌊q i⌋₊ then 0 else 1)=0; rw [if_pos h,mul_zero])))
      · rfl
    have big : y i=β i := eq.trans (by change β i*KMeansBundleClosing.intervalWidth q i=β i; rw [widthOne,mul_one])
    simp [integralCount,raw,if_neg z,big,pos.ne']

def integralTable (target : I → Finset κ) (a : I → ℕ) : Counts I κ :=
  ⟨a,a,fun i => issued (target i) ∅ (a i)⟩

omit [LinearOrder ι] in
theorem integral_observe (target : I → Finset κ) (a : I → ℕ) (mark : Option κ) (i : I) :
    (integralTable target a).observe target mark i=a i := by
  cases mark with
  | none => rfl
  | some s => by_cases hs : s ∈ target i <;> simp [Counts.observe,integralTable,issued,hs]

def specialTable (target : ι → Finset κ) (a : ι → ℕ) (e : ι) (m : ℕ) (W : Finset κ) (bit : Bool) :
    Counts ι κ where
  opening i := if i=e then m+1 else a i
  nominal i := if i=e then m+if bit then 1 else 0 else a i
  activation i := if i=e then issued (target e) W m else issued (target i) ∅ (a i)

theorem special_off (target : ι → Finset κ) (a : ι → ℕ) (e i : ι) (m : ℕ) (W : Finset κ) (bit : Bool)
    (ne : i≠e) (mark : Option κ) : (specialTable target a e m W bit).observe target mark i=a i := by
  cases mark with
  | none => simp [Counts.observe,specialTable,ne]
  | some s => by_cases hs : s ∈ target i <;> simp [Counts.observe,specialTable,issued,hs,ne]

theorem special_observe (target : ι → Finset κ) (a : ι → ℕ) (e : ι) [NeZero (target e).card]
    (m : ℕ) (ξ : ℚ) (h : Bool) (r : Fin (target e).card) (bit : Bool) (mark : Option κ) :
    let D := target e
    let W := labelledWindow D (window D.card (length ξ D.card h) r)
    ((specialTable target a e m W bit).observe target mark e:ℚ)=
      m+indicator ξ (markChoice D mark) h r bit := by
  let D := target e
  let win := window D.card (length ξ D.card h) r
  cases mark with
  | none => cases bit <;> simp [Counts.observe,specialTable,markChoice,indicator,nominal]
  | some s =>
    by_cases inD : s ∈ D
    · have rank := window_rank D win s inD
      have hit : s ∈ target e := inD
      simp only [Counts.observe,specialTable,if_pos hit,if_pos rfl,if_true,issued,Nat.cast_add,Nat.cast_ite,
        Nat.cast_zero,Nat.cast_one,markChoice,dif_pos hit,indicator,demand]
      change (m:ℚ)+(if s ∈ labelledWindow D win then 1 else 0)=m+(if _ ∈ win then 1 else 0)
      by_cases hw : s ∈ labelledWindow D win
      · rw [if_pos hw,if_pos (rank.mpr hw)]
      · rw [if_neg hw,if_neg (fun h => hw (rank.mp h))]
    · have miss : s ∉ target e := inD
      cases bit <;> simp [Counts.observe,specialTable,markChoice,miss,indicator,KMeansSpecialStar.nominal]

def Counts.coordinate (n : Counts I κ) (target : I → Finset κ) (β q : Point I)
    (mark : Option κ) (i : I) := β i*((n.observe target mark i:ℚ)-(⌊q i⌋₊:ℚ))

theorem integral_coordinate (target : I → Finset κ) (β q y : Point I) (pos : 0<β i)
    (endpt : y i=0 ∨ y i=width β q i) (mark : Option κ) :
    (integralTable target (integralCount q y)).coordinate target β q mark i=y i := by
  rw [Counts.coordinate,integral_observe,integral_value β q y i pos endpt]
  dsimp only [raw]
  field_simp [pos.ne']
  ring

theorem special_coordinate (target : ι → Finset κ) (e : ι) [NeZero (target e).card]
    (β q y : Point ι) (positive : ∀ i,0<β i) (ξ : ℚ) (h : Bool) (r : Fin (target e).card) (bit : Bool)
    (mark : Option κ) (i : ι) (whole : i≠e → y i=0 ∨ y i=width β q i)
    (openWidth : width β q e=β e) :
    let D := target e
    let W := labelledWindow D (window D.card (length ξ D.card h) r)
    let n := specialTable target (integralCount q y) e ⌊q e⌋₊ W bit
    n.coordinate target β q mark i=update e (width β q) y (indicator ξ (markChoice D mark) h r bit) i := by
  by_cases same : i=e
  · subst i
    dsimp only
    rw [Counts.coordinate,special_observe,update,if_pos rfl,openWidth]
    ring
  · dsimp only
    rw [Counts.coordinate,special_off _ _ _ _ _ _ _ same,integral_value β q y i (positive i) (whole same),
      update,if_neg same]
    dsimp only [raw]
    field_simp [(positive i).ne']
    ring

omit [LinearOrder ι] [LinearOrder κ] in
theorem marked_congr (E : Finset I) (c : ℚ) (lin : List (Marked κ (I × ℚ)))
    (ts : List (Marked κ (Term I))) (x y : Option κ → Point I)
    (lsub : ∀ t ∈ lin,t.item.1 ∈ E) (ssub : ∀ t ∈ ts,∀ i ∈ t.item.indices,i ∈ E)
    (eq : ∀ m,∀ i ∈ E,x m i=y m i) : markedValue c lin ts x=markedValue c lin ts y := by
  have one (t : Marked κ (Term I)) (ht : t ∈ ts) :
      affineValue t.item.coeff (x t.mark) t.item.indices=affineValue t.item.coeff (y t.mark) t.item.indices := by
    unfold affineValue
    rw [List.map_congr_left (fun i hi => congrArg (fun z => t.item.coeff i*z) (eq t.mark i (ssub t ht i hi)))]
  unfold markedValue
  rw [List.map_congr_left (fun t ht => congrArg (fun z => t.item.2*z) (eq t.mark _ (lsub t ht))),
    List.map_congr_left (fun t ht => congrArg (fun z => t.item.weight*(t.item.shift+z)^2) (one t ht))]

#print axioms special_observe
end KMeansStarPlan
