import Mathlib.Tactic

/-! Construction and exact planned mass of the three star families in
GP.8. A facility piece has either no bundle owner or one owner. Zero-weight
stars are allowed and have zero-width rounding intervals. -/
namespace KMeansStarPlan
open scoped BigOperators
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

inductive Id (ι κ : Type*) where
  | direct (i : ι)
  | transport (s t : κ)
  | extra (s : κ)
deriving DecidableEq

def outside (assignment : κ → Finset ι) (owner : ι → Option κ) (s : κ) :=
  (assignment s).filter (fun i => owner i ≠ some s)

def pieces (F : Finset ι) (owner : ι → Option κ) (s : Option κ) :=
  F.filter (fun i => owner i=s)

def finiteSum (F : Finset ι) (S : Finset κ) (owner : ι → Option κ) (f : Id ι κ → ℚ) :=
  (∑ i ∈ pieces F owner none,f (.direct i))+
  (∑ s ∈ S, ∑ t ∈ S,f (.transport s t))+
  ∑ s ∈ S,f (.extra s)

def deficit (assignment : κ → Finset ι) (owner : ι → Option κ) (y : ι → ℚ) (s : κ) :=
  ∑ i ∈ outside assignment owner s,y i

def wt (assignment : κ → Finset ι) (owner : ι → Option κ) (y : ι → ℚ) (γ : ℚ) :
    Id ι κ → ℚ
  | .direct i => y i
  | .transport s t => ∑ i ∈ pieces (outside assignment owner s) owner (some t),y i
  | .extra s => γ*deficit assignment owner y s

def targets (S : Finset κ) (assignment : κ → Finset ι) (owner : ι → Option κ) : Id ι κ → Finset κ
  | .direct i => S.filter (fun s => i ∈ outside assignment owner s)
  | .transport s _ => {s}
  | .extra s => {s}

def flag : Id ι κ → ℚ
  | .direct _ => 1
  | _ => 0

def supplier (nearest : κ → κ) : Id ι κ → ι ⊕ κ
  | .direct i => .inl i
  | .transport _ t => .inr t
  | .extra s => .inr (nearest s)

omit [DecidableEq ι] in
theorem split (F : Finset ι) (S : Finset κ) (owner : ι → Option κ) (y : ι → ℚ)
    (maps : ∀ i ∈ F,owner i ∈ S.insertNone) :
    (∑ i ∈ F,y i)=(∑ i ∈ pieces F owner none,y i)+(∑ s ∈ S, ∑ i ∈ pieces F owner (some s),y i) := by
  rw [← Finset.sum_fiberwise_of_maps_to maps y,Finset.sum_insertNone]
  rfl

theorem unit_deficit (F : Finset ι) (S : Finset κ) (assignment : κ → Finset ι) (owner : ι → Option κ)
    (y : ι → ℚ) (contained : ∀ s ∈ S,assignment s ⊆ F)
    (bundle : ∀ s ∈ S,pieces F owner (some s) ⊆ assignment s) (s : κ) (hs : s ∈ S)
    (unit : ∑ i ∈ assignment s,y i=1) :
    deficit assignment owner y s=1-∑ i ∈ pieces F owner (some s),y i := by
  have eq : outside assignment owner s=(assignment s) \ (pieces F owner (some s)) := by
    ext i
    simp only [outside,pieces,Finset.mem_filter,Finset.mem_sdiff]
    constructor
    · rintro ⟨hl,hn⟩
      exact ⟨hl,fun h => hn h.2⟩
    · rintro ⟨hl,hn⟩
      exact ⟨hl,fun h => hn ⟨contained s hs hl,h⟩⟩
  rw [deficit,eq]
  linarith only [Finset.sum_sdiff (bundle s hs) (f:=y),unit]

theorem target_supply (F : Finset ι) (S : Finset κ) (assignment : κ → Finset ι) (owner : ι → Option κ)
    (y : ι → ℚ) (γ : ℚ) (contained : ∀ s ∈ S,assignment s ⊆ F)
    (maps : ∀ i ∈ F,owner i ∈ S.insertNone) (s : κ) (hs : s ∈ S) :
    finiteSum F S owner (fun e => if s ∈ targets S assignment owner e then wt assignment owner y γ e else 0)=
      (1+γ)*deficit assignment owner y s := by
  let A := outside assignment owner s
  have sub : A ⊆ F := fun _ h => contained s hs (Finset.mem_filter.mp h).1
  have part := split A S owner y (fun i hi => maps i (sub hi))
  have eq : (pieces F owner none).filter (· ∈ A) = pieces A owner none := by
    ext i
    simp only [pieces,Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.2,h.1.2⟩
    · exact fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩
  have direct : (∑ i ∈ pieces F owner none,if s ∈ targets S assignment owner (.direct i)
      then wt assignment owner y γ (.direct i) else 0) = ∑ i ∈ pieces A owner none,y i := by
    simp only [targets,wt,Finset.mem_filter,hs,true_and,← Finset.sum_filter]
    rw [eq]
  rw [finiteSum,direct]
  have tr : (∑ a ∈ S,∑ t ∈ S,if s ∈ targets S assignment owner (.transport a t)
      then wt assignment owner y γ (.transport a t) else 0)=∑ t ∈ S, ∑ i ∈ pieces A owner (some t),y i := by
    simp only [targets,Finset.mem_singleton,wt]
    simp_rw [← Finset.ite_sum_zero]
    simp [hs,A]
  have ex : (∑ a ∈ S,if s ∈ targets S assignment owner (.extra a)
      then wt assignment owner y γ (.extra a) else 0)=γ*deficit assignment owner y s := by
    simp [targets,wt,hs]
  rw [tr,ex]
  change _ = (1+γ)*(∑ i ∈ A,y i)
  change _+γ*(∑ i ∈ A,y i)=_
  linarith only [part]

theorem signed_identity (F : Finset ι) (S : Finset κ) (assignment : κ → Finset ι) (owner : ι → Option κ)
    (y : ι → ℚ) (γ : ℚ) (contained : ∀ s ∈ S,assignment s ⊆ F)
    (bundle : ∀ s ∈ S,pieces F owner (some s) ⊆ assignment s)
    (unit : ∀ s ∈ S,∑ i ∈ assignment s,y i=1) (maps : ∀ i ∈ F,owner i ∈ S.insertNone) :
    (S.card:ℚ)+finiteSum F S owner (fun e => (flag e-(targets S assignment owner e).card)*wt assignment owner y γ e)
      = (∑ i ∈ F,y i)-γ*∑ s ∈ S,deficit assignment owner y s := by
  let weight := wt assignment owner y γ
  let group := targets S assignment owner
  have targetSub (e : Id ι κ) (valid : match e with
      | .direct _ => True | .transport s _ | .extra s => s ∈ S) : group e ⊆ S := by
    cases e with
    | direct i => exact Finset.filter_subset _ _
    | transport s t => exact Finset.singleton_subset_iff.mpr valid
    | extra s => exact Finset.singleton_subset_iff.mpr valid
  have count (e : Id ι κ) (sub : group e ⊆ S) :
      ((group e).card:ℚ)*weight e=∑ s ∈ S,if s ∈ group e then weight e else 0 := by
    have eq : S.filter (· ∈ group e)=group e := by ext i; simp; exact fun h => sub h
    rw [← Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul]
  have linear (f g : Id ι κ → ℚ) : finiteSum F S owner (fun e => f e-g e) =
      finiteSum F S owner f - finiteSum F S owner g := by
    simp only [finiteSum,Finset.sum_sub_distrib]; ring
  have comm (f : κ → Id ι κ → ℚ) : finiteSum F S owner (fun e => ∑ s ∈ S,f s e)=∑ s ∈ S,finiteSum F S owner (f s) := by
    simp only [finiteSum,Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_comm]
      · calc
          _ = ∑ a ∈ S,∑ s ∈ S,∑ t ∈ S, f s (.transport a t) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    · rw [Finset.sum_comm]
  have weightCount : finiteSum F S owner (fun e => ((group e).card:ℚ)*weight e) =
      (1+γ)*∑ s ∈ S,deficit assignment owner y s := by
    have rewriteCount : finiteSum F S owner (fun e => ((group e).card:ℚ)*weight e) =
        finiteSum F S owner (fun e => ∑ s ∈ S,if s ∈ group e then weight e else 0) := by
      unfold finiteSum
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun i _ => count _ (targetSub (.direct i) trivial)
        · exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t _ => count _ (targetSub (.transport s t) hs)
      · exact Finset.sum_congr rfl fun s hs => count _ (targetSub (.extra s) hs)
    rw [rewriteCount,comm,Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs => target_supply F S assignment owner y γ contained maps s hs
  have flagMass : finiteSum F S owner (fun e => flag e*weight e) = ∑ i ∈ pieces F owner none,y i := by
    simp [finiteSum,flag,weight,wt]
  have plan := split F S owner y maps
  have budget := Finset.sum_congr rfl (fun s hs => unit_deficit F S assignment owner y contained bundle s hs (unit s hs))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at budget
  change (S.card:ℚ)+finiteSum F S owner (fun e => (flag e-(group e).card)*weight e)=_
  simp_rw [sub_mul]
  rw [linear,flagMass,weightCount]
  linarith only [plan,budget]

#print axioms signed_identity
#print axioms target_supply
end KMeansStarPlan
