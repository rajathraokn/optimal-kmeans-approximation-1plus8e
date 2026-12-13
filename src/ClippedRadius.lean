import FixedSizeLaw

/-! The exact rational search in (10). Work in inverse radius v = 1/N.
The clipped total is affine between consecutive rational breakpoints.
The solver's candidate list uses at most quadratically many pairs of
breakpoints. It includes the largest inverse radius solving (10). -/
namespace KMeansTargetLaw
open scoped BigOperators Classical
noncomputable section
variable {X : Type*}

def clip (τ d v : ℚ) := min 1 (max 0 ((1-d*v)/τ))

theorem clip_range (τ d v : ℚ) : 0 ≤ clip τ d v ∧ clip τ d v ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩

private theorem saturated_clip {τ d v : ℚ} (ht : 0 < τ) (h : d*v ≤ 1-τ) : clip τ d v=1 := by
  apply min_eq_left
  exact le_max_of_le_right ((le_div_iff₀ ht).mpr (by linarith))

private theorem zero_clip {τ d v : ℚ} (ht : 0 < τ) (h : 1 ≤ d*v) : clip τ d v=0 := by
  have n : (1-d*v)/τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le
  simp [clip,max_eq_left n]

private theorem linear_clip {τ d v : ℚ} (ht : 0 < τ) (lo : 1-τ ≤ d*v) (hi : d*v ≤ 1) :
    clip τ d v=(1-d*v)/τ := by
  have a : 0 ≤ (1-d*v)/τ := div_nonneg (by linarith) ht.le
  have b : (1-d*v)/τ ≤ 1 := (div_le_iff₀ ht).mpr (by linarith)
  simp [clip,max_eq_right a,min_eq_right b]

def incomingTotal (F : Finset X) (d : X → ℚ) (τ v : ℚ) := ∑ i ∈ F, clip τ (d i) v

private theorem decreasing (F : Finset X) (d : X → ℚ) (hd : ∀ i ∈ F, 0 ≤ d i)
    {τ : ℚ} (ht : 0 < τ) : Antitone (incomingTotal F d τ) := by
  intro a b h
  apply Finset.sum_le_sum
  intro i hi
  exact min_le_min_left _ (max_le_max_left _ (div_le_div_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left h (hd i hi)) _) ht.le))

private def lower (F : Finset X) (d : X → ℚ) := 1/(2*(1+∑ i ∈ F, d i))
private def upper (F : Finset X) (d : X → ℚ) := 1+∑ i ∈ F, (d i)⁻¹

def knots (F : Finset X) (d : X → ℚ) (τ : ℚ) :=
  insert (lower F d) (insert (upper F d)
    ((F.image (fun i => (1-τ)/d i)) ∪ (F.image (fun i => 1/d i))))

private theorem affine_piece (F : Finset X) (d : X → ℚ) (τ : ℚ) (ht : 0 < τ) (hT : τ ≤ 1)
    (hd : ∀ i ∈ F, 0 ≤ d i) (a b : ℚ) (ab : a < b)
    (adj : ∀ v ∈ knots F d τ, a < v → b ≤ v) (p : ℚ) (hp : 0 ≤ p) (hP : p ≤ 1) :
    incomingTotal F d τ (a+p*(b-a)) =
      incomingTotal F d τ a+p*(incomingTotal F d τ b-incomingTotal F d τ a) := by
  let v := a+p*(b-a)
  have av : a ≤ v := by dsimp [v]; nlinarith only [mul_nonneg hp (sub_nonneg.mpr ab.le)]
  have vb : v ≤ b := by dsimp [v]; nlinarith only [mul_le_mul_of_nonneg_right hP (sub_nonneg.mpr ab.le)]
  simp only [incomingTotal,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  change clip τ (d i) v = _
  rcases (hd i hi).eq_or_lt with h0 | hpos
  · have all (r : ℚ) : clip τ (d i) r=1 := saturated_clip ht (by rw [← h0]; linarith)
    simp [all]
  have first : (1-τ)/d i ∈ knots F d τ := by
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)))
  have last : 1/d i ∈ knots F d τ := by
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
  by_cases sat : b ≤ (1-τ)/d i
  · have all r (hr : r ≤ b) := saturated_clip ht (show d i*r ≤ 1-τ by
        have h := (le_div_iff₀ hpos).mp (hr.trans sat); linarith only [h,mul_comm r (d i)])
    simp [all v vb,all a ab.le,all b le_rfl]
  by_cases zero : 1/d i ≤ a
  · have all r (hr : a ≤ r) := zero_clip ht (show 1 ≤ d i*r by
        have h := (div_le_iff₀ hpos).mp (zero.trans hr); linarith only [h,mul_comm r (d i)])
    simp [all v av,all a le_rfl,all b ab.le]
  have lo : (1-τ)/d i ≤ a := le_of_not_gt (fun h => sat (adj _ first h))
  have hi' : b ≤ 1/d i := adj _ last (lt_of_not_ge zero)
  have inside r (hr : a ≤ r) (rh : r ≤ b) := linear_clip ht
    (show 1-τ ≤ d i*r by simpa [mul_comm] using (div_le_iff₀ hpos).mp (lo.trans hr))
    (show d i*r ≤ 1 by simpa [mul_comm] using (le_div_iff₀ hpos).mp (rh.trans hi'))
  rw [inside v av vb,inside a le_rfl ab.le,inside b ab.le le_rfl]
  dsimp [v]; ring

/-- All candidate inverse radii come from interpolation between two
breakpoints. Keeping all pairs avoids any tie-breaking assumptions. -/
def trial (F : Finset X) (d : X → ℚ) (τ : ℚ) (k : ℕ) (ab : ℚ × ℚ) : ℚ :=
  let f := incomingTotal F d τ
  ab.1+(f ab.1-k)/(f ab.1-f ab.2)*(ab.2-ab.1)

def radiusTrials (F : Finset X) (d : X → ℚ) (τ : ℚ) (k : ℕ) :=
  let pts := knots F d τ
  (pts ×ˢ pts).image (trial F d τ k)

theorem trials_count (F : Finset X) (d : X → ℚ) (τ : ℚ) (k : ℕ) :
    (radiusTrials F d τ k).card ≤ (2+2*F.card)^2 := by
  have size := Finset.card_union_le (F.image (fun i => (1-τ)/d i)) (F.image (fun i => 1/d i))
  have a := Finset.card_image_le (s:=F) (f:=fun i => (1-τ)/d i)
  have b := Finset.card_image_le (s:=F) (f:=fun i => 1/d i)
  have s : (knots F d τ).card ≤ 2+2*F.card := by
    unfold knots; have h := Finset.card_insert_le (lower F d) (insert (upper F d)
      (F.image (fun i => (1-τ)/d i) ∪ F.image (fun i => 1/d i)))
    have j := Finset.card_insert_le (upper F d) (F.image (fun i => (1-τ)/d i) ∪ F.image (fun i => 1/d i))
    omega
  exact Finset.card_image_le.trans (by rw [Finset.card_product,← pow_two]; exact Nat.pow_le_pow_left s 2)

/-- The positive-radius branch of (10), including the case k=|F|.
The displayed list contains an exact root which dominates all other roots. -/
theorem largest_root (F : Finset X) (d : X → ℚ) (τ : ℚ) (k : ℕ) (hd : ∀ i ∈ F, 0 ≤ d i)
    (ht : 0 < τ) (hT : τ ≤ 1/2) (hk : k ≤ F.card) (few : (F.filter (fun i => d i=0)).card < k) :
    ∃ v ∈ radiusTrials F d τ k, 0 < v ∧ incomingTotal F d τ v=k ∧
      ∀ s : ℚ, incomingTotal F d τ s=k → s ≤ v := by
  let lo := lower F d
  let hi := upper F d
  let f := incomingTotal F d τ
  let pts := knots F d τ
  have dec := decreasing F d hd ht
  have sumD : 0 ≤ ∑ i ∈ F, d i := Finset.sum_nonneg hd
  have lpos : 0<lo := by dsimp [lo,lower]; positivity
  have flo : f lo=F.card := by
    have unit i (h : i ∈ F) : clip τ (d i) lo=1 := by
      apply saturated_clip ht
      have bd := Finset.single_le_sum hd h
      have pos : 0 < 2*(1+∑ i ∈ F, d i) := by linarith
      have m : d i*lo ≤ 1/2 := by
        change d i*(1/(2*(1+∑ i ∈ F, d i))) ≤ 1/2
        rw [mul_one_div]; apply (div_le_iff₀ pos).mpr; linarith
      linarith
    change (∑ i ∈ F, clip τ (d i) lo) = _
    simp [Finset.sum_congr rfl unit]
  have fhi : f hi=(F.filter (fun i => d i=0)).card := by
    have row i (h : i ∈ F) : clip τ (d i) hi=(if d i=0 then 1 else 0) := by
      by_cases z : d i=0
      · rw [if_pos z,z]; apply saturated_clip ht; linarith
      · rw [if_neg z]; apply zero_clip ht
        have di : 0<d i := lt_of_le_of_ne (hd i h) (Ne.symm z)
        have bound := Finset.single_le_sum (f:=fun j => (d j)⁻¹) (fun j hj => inv_nonneg.mpr (hd j hj)) h
        have iv : (d i)⁻¹ ≤ hi := by dsimp [hi,upper]; linarith
        have mul := mul_le_mul_of_nonneg_left iv di.le
        simpa [z] using mul
    change (∑ i ∈ F, clip τ (d i) hi) = _
    rw [Finset.sum_congr rfl row,← Finset.sum_filter]; simp
  have possible : (pts.filter (fun s => (k:ℚ) ≤ f s)).Nonempty :=
    ⟨lo,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,flo ▸ by exact_mod_cast hk⟩⟩
  let good := pts.filter (fun s => (k:ℚ) ≤ f s)
  let a := good.max' possible
  have ag : a ∈ good := Finset.max'_mem good possible
  have ap := (Finset.mem_filter.mp ag).1
  have fa : (k:ℚ) ≤ f a := (Finset.mem_filter.mp ag).2
  have aPos : 0<a := lpos.trans_le (Finset.le_max' good lo (Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self _ _,flo ▸ by exact_mod_cast hk⟩))
  have fh : f hi < k := by rw [fhi]; exact_mod_cast few
  have aHi : a<hi := by
    by_contra! contra
    exact (not_le_of_gt fh) (fa.trans (dec contra))
  have higher : (pts.filter (fun s => a<s)).Nonempty :=
    ⟨hi,Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),aHi⟩⟩
  let up := pts.filter (fun s => a<s)
  let b := up.min' higher
  have bm : b ∈ up := Finset.min'_mem up higher
  have bp := (Finset.mem_filter.mp bm).1
  have ab : a<b := (Finset.mem_filter.mp bm).2
  have adj t (htp : t ∈ pts) (hat : a<t) : b ≤ t :=
    Finset.min'_le up t (Finset.mem_filter.mpr ⟨htp,hat⟩)
  have fb : f b < k := by
    by_contra! h
    exact (not_le_of_gt ab) (Finset.le_max' good b (Finset.mem_filter.mpr ⟨bp,h⟩))
  have gap : 0 < f a-f b := by linarith
  let p := (f a-k)/(f a-f b)
  let v := a+p*(b-a)
  have p0 : 0 ≤ p := div_nonneg (sub_nonneg.mpr fa) gap.le
  have p1 : p ≤ 1 := (div_le_one gap).mpr (by linarith)
  have value p' (pp : 0 ≤ p') (pp' : p' ≤ 1) : f (a+p'*(b-a))= f a+p'*(f b-f a) :=
    affine_piece F d τ ht (by linarith) hd a b ab adj p' pp pp'
  have vp : 0<v := aPos.trans_le (by dsimp [v]; nlinarith only [mul_nonneg p0 (sub_nonneg.mpr ab.le)])
  have atV : f v=k := by
    rw [show v=a+p*(b-a) by rfl,value _ p0 p1]
    dsimp [p]; field_simp [gap.ne']; ring
  refine ⟨v,Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ap,bp⟩,rfl⟩,vp,atV,?_⟩
  intro s root
  by_contra! bigger
  have sb : s < b := by
    by_contra! h
    have cmp := dec h
    change f s ≤ f b at cmp
    linarith
  let r := (s-a)/(b-a)
  have rp : p < r := (lt_div_iff₀ (sub_pos.mpr ab)).mpr (by dsimp only [v] at bigger; linarith)
  have rs : r ≤ 1 := (div_le_one (sub_pos.mpr ab)).mpr (by linarith)
  have eq : a+r*(b-a)=s := by dsimp [r]; field_simp [(sub_pos.mpr ab).ne']; ring
  have val := value r (p0.trans rp.le) rs
  rw [eq] at val
  have first := value p p0 p1
  change f v = _ at first
  change f s = _ at root
  nlinarith only [val,first,atV,root,mul_pos (sub_pos.mpr rp) gap]

private def verifiedRoots (F : Finset X) (d : X → ℚ) (τ : ℚ) (k : ℕ) :=
  (radiusTrials F d τ k).filter (fun v => 0 < v ∧ incomingTotal F d τ v=k)

/-- Returns the physical radius N and every rational edge marginal. The
first branch uses the specified own group to resolve zero-distance ties. -/
def targetNode (F own : Finset X) (d : X → ℚ) (τ : ℚ) (k : ℕ) : ℚ × (X → ℚ) :=
  let Z := F.filter (fun i => d i=0)
  if k ≤ Z.card then (0,fun i => if i ∈ KMeansBudget.pad Z own k then 1 else 0)
  else
    let V := verifiedRoots F d τ k
    if hv : V.Nonempty then
      let v := V.max' hv
      (1/v,fun i => clip τ (d i) v)
    else (0,fun _ => 0)

private theorem clipped_rule {τ d v : ℚ} (ht : 0<τ) (hv : 0<v) :
    (clip τ d v < 1 → (1/v)*(1-τ*clip τ d v) ≤ d) ∧
    (0 < clip τ d v → d ≤ (1/v)*(1-τ*clip τ d v)) := by
  let r := (1-d*v)/τ
  have eq : r*τ=1-d*v := div_mul_cancel₀ _ ht.ne'
  constructor
  · intro h
    have low : r ≤ clip τ d v := by
      change r ≤ min 1 (max 0 r)
      have hr : r ≤ 1 := by
        by_contra! hbig
        change min 1 (max 0 r) < 1 at h
        linarith only [min_eq_left ((le_max_right 0 r).trans' hbig.le),h]
      exact le_min hr (le_max_right ..)
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ hv).mpr (by nlinarith only [eq,mul_le_mul_of_nonneg_right low ht.le])
  · intro h
    have rpos : 0 < r := by
      by_contra! n
      change 0 < min 1 (max 0 r) at h
      rw [max_eq_left n] at h; norm_num at h
    have up : clip τ d v ≤ r := by simp [clip,r,max_eq_right rpos.le]
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ hv).mpr (by nlinarith only [eq,mul_le_mul_of_nonneg_right up ht.le])

theorem node_marginals (F own : Finset X) (d : X → ℚ) (τ : ℚ) (k : ℕ)
    (hd : ∀ i ∈ F, 0 ≤ d i) (ht : 0 < τ) (hT : τ ≤ 1/2) (hk : k ≤ F.card)
    (hown : own ⊆ F.filter (fun i => d i=0)) (hc : own.card ≤ k) :
    let N := (targetNode F own d τ k).1
    let q := (targetNode F own d τ k).2
    0 ≤ N ∧ (∑ i ∈ F, q i)=k ∧ (∀ i ∈ own, q i=1) ∧
    ∀ i ∈ F, (0 ≤ q i ∧ q i ≤ 1) ∧ (q i<1 → N*(1-τ*q i) ≤ d i) ∧
      (0<q i → d i ≤ N*(1-τ*q i)) := by
  let Z := F.filter (fun i => d i=0)
  by_cases big : k ≤ Z.card
  · let H := KMeansBudget.pad Z own k
    obtain ⟨inc,located,card⟩ := KMeansBudget.pad_spec Z own k hown hc big
    have sub : H ⊆ F := Finset.Subset.trans located (Finset.filter_subset _ _)
    have fil : F.filter (fun i => i ∈ H)=H := by ext i; simp; exact fun h => sub h
    have node : targetNode F own d τ k=(0,fun i => if i ∈ H then 1 else 0) := by
      change (if k ≤ Z.card then _ else _) = _
      rw [if_pos big]
    rw [node]
    refine ⟨le_rfl,?_,?_,?_⟩
    · change (∑ i ∈ F, if i ∈ H then (1:ℚ) else 0)=k
      rw [← Finset.sum_filter,fil]; simp [H,card]
    · intro i hi; exact if_pos (inc hi)
    · intro i hi
      by_cases h : i ∈ H
      · have dz := (Finset.mem_filter.mp (located h)).2
        simp [h,dz]
      · simp [h,hd i hi]
  · obtain ⟨v,vm,vpos,root,biggest⟩ := largest_root F d τ k hd ht hT hk (lt_of_not_ge big)
    let V := verifiedRoots F d τ k
    have mem : v ∈ V := Finset.mem_filter.mpr ⟨vm,vpos,root⟩
    have hn : V.Nonempty := ⟨v,mem⟩
    have hm := Finset.mem_filter.mp (Finset.max'_mem V hn)
    let s := V.max' hn
    have sroot : incomingTotal F d τ s=k := hm.2.2
    have sp : 0<s := hm.2.1
    have maxeq : s=v := le_antisymm (biggest s sroot) (Finset.le_max' V v mem)
    have node : targetNode F own d τ k=(1/v,fun i => clip τ (d i) v) := by
      change (if k ≤ Z.card then _ else if h : V.Nonempty then _ else _) = _
      rw [if_neg big,dif_pos hn]; change (1/s,fun i => clip τ (d i) s)=_; rw [maxeq]
    rw [node]
    refine ⟨(one_div_pos.mpr vpos).le,root,?_,?_⟩
    · intro i hi
      have z := (Finset.mem_filter.mp (hown hi)).2
      exact saturated_clip ht (by rw [z]; linarith)
    · intro i _
      exact ⟨clip_range ..,clipped_rule ht vpos⟩

/-- One complete target in the graph distribution. This starts with raw
rational distances and an own group, and returns a finite exact-size law. -/
theorem physical_target_law (F own : Finset X) (d : X → ℚ) (τ : ℚ) (k : ℕ)
    (hd : ∀ i ∈ F, 0 ≤ d i) (ht : 0<τ) (hT : τ ≤ 1/2) (hk : k ≤ F.card)
    (hown : own ⊆ F.filter (fun i => d i=0)) (hc : own.card ≤ k) :
    let q := (targetNode F own d τ k).2
    let law := targetLaw F k q
    law.length ≤ F.card+1 ∧ (law.map Prod.fst).sum=1 ∧
    (∀ p ∈ law, 0<p.1 ∧ own ⊆ p.2 ∧ p.2 ⊆ F ∧ p.2.card=k) ∧
    ∀ i ∈ F, (law.map (fun p => if i ∈ p.2 then p.1 else 0)).sum=q i := by
  obtain ⟨_,total,certain,range⟩ := node_marginals F own d τ k hd ht hT hk hown hc
  obtain ⟨size,mass,states,marg⟩ := rational_target_law F k _ (fun i hi => (range i hi).1) total
  refine ⟨size,mass,?_,marg⟩
  intro p hp
  obtain ⟨pos,sub,card,full⟩ := states p hp
  exact ⟨pos,fun i hi => full i (Finset.mem_filter.mp (hown hi)).1 (certain i hi),sub,card⟩

#print axioms node_marginals
#print axioms physical_target_law

#print axioms trials_count
#print axioms largest_root
end
end KMeansTargetLaw
