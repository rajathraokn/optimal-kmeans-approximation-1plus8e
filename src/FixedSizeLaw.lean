import ExactBudget

/-! A finite rational law for the incoming edges of a target in (10).
Input mᵢ/L specifies its rational marginals. Each step fixes a fractional
coordinate or finishes. All intermediate residual numerators and weights
are integers bounded by the original denominator. -/
namespace KMeansTargetLaw
open scoped BigOperators Classical
noncomputable section
variable {X : Type*}

private def fractional (F : Finset X) (L : ℕ) (m : X → ℕ) :=
  F.filter (fun i => 0 < m i ∧ m i < L)

private def saturated (F : Finset X) (L : ℕ) (m : X → ℕ) := F.filter (fun i => m i=L)
private def positiveSet (F : Finset X) (m : X → ℕ) := F.filter (fun i => 0<m i)

private def chosen (F : Finset X) (k L : ℕ) (m : X → ℕ) :=
  KMeansBudget.pad (positiveSet F m) (saturated F L m) k

private def capacity (H : Finset X) (L : ℕ) (m : X → ℕ) (i : X) :=
  if i ∈ H then m i else L-m i

private def weight (F H : Finset X) (L : ℕ) (m : X → ℕ) :=
  if hn : F.Nonempty then capacity H L m (F.exists_min_image (capacity H L m) hn).choose else L

private def residue (H : Finset X) (w : ℕ) (m : X → ℕ) (i : X) :=
  if i ∈ H then m i-w else m i

/-- The returned pairs consist of an integer weight and the selected
subset. Dividing every weight by L gives the probability law. -/
def decomposeWith (F : Finset X) (pick : ℕ → (X → ℕ) → Finset X) : ℕ → ℕ → (X → ℕ) → List (ℕ × Finset X)
  | 0, _, _ => []
  | n+1, L, m =>
    let H := pick L m
    let w := weight F H L m
    (w,H) :: (if w=L then [] else decomposeWith F pick n (L-w) (residue H w m))

def decompose (F : Finset X) (k : ℕ) := decomposeWith F (chosen F k)

private theorem sum_indicator {F H : Finset X} (sub : H ⊆ F) (w : ℕ) :
    (∑ i ∈ F, if i ∈ H then w else 0) = H.card*w := by
  rw [← Finset.sum_filter,show F.filter (· ∈ H) = H by ext i; simp; exact fun h => sub h]
  simp

private theorem chosen_spec (F : Finset X) (k L : ℕ) (m : X → ℕ) (pos : 0 < L)
    (bound : ∀ i ∈ F, m i ≤ L) (total : ∑ i ∈ F, m i = k*L) :
    saturated F L m ⊆ chosen F k L m ∧ chosen F k L m ⊆ positiveSet F m ∧
    (chosen F k L m).card=k := by
  let S := saturated F L m
  let P := positiveSet F m
  have sp : S ⊆ P := by
    intro i hi
    obtain ⟨hiF,he⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hiF,he ▸ pos⟩
  have lo : S.card*L ≤ k*L := by
    rw [← total,← sum_indicator (show S ⊆ F from Finset.filter_subset _ _)]
    apply Finset.sum_le_sum
    intro i _; split_ifs with h
    · exact (Finset.mem_filter.mp h).2.ge
    · exact Nat.zero_le _
  have hi : k*L ≤ P.card*L := by
    rw [← total,← sum_indicator (show P ⊆ F from Finset.filter_subset _ _)]
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : i ∈ P
    · simpa [h] using bound i hi
    · have h0 : m i=0 := by
        by_contra! hpos
        exact h (Finset.mem_filter.mpr ⟨hi,Nat.pos_of_ne_zero hpos⟩)
      simp [h,h0]
  exact KMeansBudget.pad_spec _ _ _ sp (Nat.le_of_mul_le_mul_right lo pos)
    (Nat.le_of_mul_le_mul_right hi pos)

private theorem decomposition (F : Finset X) (k : ℕ) (pick : ℕ → (X → ℕ) → Finset X)
    (shape : ∀ L m, 0<L → (∀ i ∈ F, m i ≤ L) → (∑ i ∈ F, m i=k*L) →
      saturated F L m ⊆ pick L m ∧ pick L m ⊆ positiveSet F m ∧ (pick L m).card=k)
    (fuel L : ℕ) (m : X → ℕ) (pos : 0<L)
    (bound : ∀ i ∈ F, m i ≤ L) (total : ∑ i ∈ F, m i = k*L)
    (enough : (fractional F L m).card < fuel) :
    let law := decomposeWith F pick fuel L m
    law.length ≤ fuel ∧ (law.map Prod.fst).sum=L ∧
    (∀ p ∈ law, 0<p.1 ∧ p.2 ⊆ F ∧ p.2.card=k) ∧
    ∀ i ∈ F, (law.map (fun p => if i ∈ p.2 then p.1 else 0)).sum=m i := by
  induction fuel generalizing L m with
  | zero => omega
  | succ n ih =>
    let H := pick L m
    let w := weight F H L m
    let r := residue H w m
    obtain ⟨covers,inPos,card⟩ := shape L m pos bound total
    have sub : H ⊆ F := Finset.Subset.trans inPos (Finset.filter_subset _ _)
    have cap_pos i (hi : i ∈ F) : 0 < capacity H L m i := by
      unfold capacity
      split_ifs with h
      · exact (Finset.mem_filter.mp (inPos h)).2
      · have : m i ≠ L := fun e => h (covers (Finset.mem_filter.mpr ⟨hi,e⟩))
        have := bound i hi
        omega
    have cap_le i (hi : i ∈ F) : capacity H L m i ≤ L := by
      unfold capacity
      split_ifs
      · exact bound i hi
      · omega
    have attained (hn : F.Nonempty) : ∃ a ∈ F, w=capacity H L m a ∧ ∀ i ∈ F, w ≤ capacity H L m i := by
      let e := F.exists_min_image (capacity H L m) hn
      dsimp only [w,weight]
      rw [dif_pos hn]
      exact ⟨e.choose,e.choose_spec.1,rfl,e.choose_spec.2⟩
    have posW : 0<w ∧ w ≤ L := by
      by_cases hn : F.Nonempty
      · obtain ⟨a,ha,e,_⟩ := attained hn
        rw [e]; exact ⟨cap_pos a ha,cap_le a ha⟩
      · simp [w,weight,hn,pos]
    have wmin i (hi : i ∈ F) : w ≤ capacity H L m i := by
      obtain ⟨_,_,_,low⟩ := attained ⟨i,hi⟩
      exact low i hi
    have properties i (hi : i ∈ F) :
        r i ≤ L-w ∧ r i+(if i ∈ H then w else 0)=m i := by
      have hh := wmin i hi
      have bb := bound i hi
      by_cases h : i ∈ H
      · simp [r,residue,capacity,h] at hh ⊢
        omega
      · simp [r,residue,capacity,h] at hh ⊢
        omega
    have rep : decomposeWith F pick (n+1) L m =
        (w,H)::(if w=L then [] else decomposeWith F pick n (L-w) r) := rfl
    dsimp only
    rw [rep]
    by_cases endStep : w=L
    · simp only [if_pos endStep,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Nat.add_zero, List.mem_cons,List.not_mem_nil,or_false]
      refine ⟨by omega,endStep,?_,?_⟩
      · intro p hp; change p=(w,H) at hp; subst p; exact ⟨posW.1,sub,card⟩
      · intro i hi
        have h := properties i hi
        have zr : r i=0 := by omega
        simpa [zr] using h.2
    · have nonempty : F.Nonempty := by
        by_cases h : F.Nonempty
        · exact h
        · exact False.elim (endStep (by simp [w,weight,h]))
      obtain ⟨a,ha,eqW,_⟩ := attained nonempty
      have inFrac : a ∈ fractional F L m := by
        have b := bound a ha
        refine Finset.mem_filter.mpr ⟨ha,?_⟩
        by_cases h : a ∈ H <;> simp [capacity,h] at eqW <;> omega
      have leaves : a ∉ fractional F (L-w) r := by
        intro h
        obtain ⟨_,p,q⟩ := Finset.mem_filter.mp h
        by_cases mH : a ∈ H <;> simp [capacity,mH] at eqW <;> simp [r,residue,mH] at p q <;> omega
      have subset : fractional F (L-w) r ⊆ fractional F L m := by
        intro i hi
        obtain ⟨hiF,hlo,hhi⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_filter.mpr ⟨hiF,?_⟩
        have b := bound i hiF
        by_cases h : i ∈ H <;> simp [r,residue,h] at hlo hhi <;> omega
      have shrink := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨subset,fun eq => leaves (eq ▸ inFrac)⟩)
      have sumR : (∑ i ∈ F, r i)+(∑ i ∈ F, if i ∈ H then w else 0)=k*L := by
        rw [← Finset.sum_add_distrib,Finset.sum_congr rfl (fun i hi => (properties i hi).2), total]
      rw [sum_indicator sub,card] at sumR
      have rt : (∑ i ∈ F, r i)=k*(L-w) := by rw [Nat.mul_sub]; omega
      obtain ⟨len,ws,ok,marg⟩ := ih (L-w) r (by omega) (fun i hi => (properties i hi).1) rt (by omega)
      simp only [if_neg endStep,List.length_cons,List.map_cons,List.sum_cons,List.mem_cons]
      refine ⟨by omega,by omega,?_,?_⟩
      · intro p hp; rcases hp with eq | hm
        · exact eq ▸ ⟨posW.1,sub,card⟩
        · exact ok p hm
      · intro i hi
        have h := properties i hi
        rw [marg i hi]
        omega

/-- A fixed-size support with exact rational marginals. Its size depends on
the number of sources and is independent of the common denominator L. -/
theorem target_support_with (F : Finset X) (k : ℕ) (pick : ℕ → (X → ℕ) → Finset X)
    (shape : ∀ L m, 0<L → (∀ i ∈ F, m i ≤ L) → (∑ i ∈ F, m i=k*L) →
      (F.filter (fun i => m i=L)) ⊆ pick L m ∧ pick L m ⊆ F.filter (fun i => 0<m i) ∧ (pick L m).card=k)
    (L : ℕ) (m : X → ℕ) (pos : 0<L)
    (bound : ∀ i ∈ F, m i ≤ L) (total : ∑ i ∈ F, m i=k*L) :
    let law := decomposeWith F pick (F.card+1) L m
    law.length ≤ F.card+1 ∧ (law.map Prod.fst).sum=L ∧
    (∀ p ∈ law, 0<p.1 ∧ p.2 ⊆ F ∧ p.2.card=k) ∧
    ∀ i ∈ F, (law.map (fun p => if i ∈ p.2 then p.1 else 0)).sum=m i := by
  have h : (fractional F L m).card ≤ F.card := Finset.card_le_card (Finset.filter_subset _ _)
  exact decomposition F k pick shape (F.card+1) L m pos bound total (by omega)

theorem target_support (F : Finset X) (k L : ℕ) (m : X → ℕ) (pos : 0<L)
    (bound : ∀ i ∈ F, m i ≤ L) (total : ∑ i ∈ F, m i=k*L) :
    let law := decompose F k (F.card+1) L m
    law.length ≤ F.card+1 ∧ (law.map Prod.fst).sum=L ∧
    (∀ p ∈ law, 0<p.1 ∧ p.2 ⊆ F ∧ p.2.card=k) ∧
    ∀ i ∈ F, (law.map (fun p => if i ∈ p.2 then p.1 else 0)).sum=m i := by
  exact target_support_with F k (chosen F k) (chosen_spec F k) L m pos bound total

private def denominator (F : Finset X) (q : X → ℚ) := ∏ i ∈ F, (q i).den

private def counts (F : Finset X) (q : X → ℚ) (i : X) :=
  (q i).num.toNat*(denominator F q/(q i).den)

def targetLaw (F : Finset X) (k : ℕ) (q : X → ℚ) : List (ℚ × Finset X) :=
  let L := denominator F q
  (decompose F k (F.card+1) L (counts F q)).map (fun p => ((p.1:ℚ)/L,p.2))

private theorem omitted_zero (xs : List (ℚ × Finset X)) (i : X)
    (pos : ∀ p ∈ xs, 0<p.1) (eq : (xs.map (fun p => if i ∈ p.2 then p.1 else 0)).sum=(xs.map Prod.fst).sum) :
    ∀ p ∈ xs, i ∈ p.2 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have below := List.sum_le_sum (l := xs) (f := fun p => if i ∈ p.2 then p.1 else 0)
      (g := Prod.fst) (fun p hp => by
        change (if i ∈ p.2 then p.1 else 0) ≤ p.1
        split_ifs; exact le_rfl; exact (pos p (List.mem_cons_of_mem _ hp)).le)
    simp only [List.map_cons,List.sum_cons] at eq
    have ha : i ∈ a.2 := by
      by_cases h : i ∈ a.2
      · exact h
      · rw [if_neg h] at eq
        linarith only [pos a (List.mem_cons_self ..),below,eq]
    rw [if_pos ha] at eq
    intro p hp
    rcases List.mem_cons.mp hp with he | hm
    · exact he ▸ ha
    · exact ih (fun s hs => pos s (List.mem_cons_of_mem _ hs)) (add_left_cancel eq) p hm

/-- Rational physical input and output for (10a). Each support point has
exactly k sources, contains every certain edge, and has strictly positive
rational weight. All supplied inclusion probabilities are preserved. -/
theorem normalized_target_law (F : Finset X) (k : ℕ) (q : X → ℚ)
    (draw : ℕ → (X → ℕ) → List (ℕ × Finset X))
    (spec : ∀ L m, 0<L → (∀ i ∈ F, m i ≤ L) → (∑ i ∈ F, m i=k*L) →
      let ls := draw L m
      ls.length ≤ F.card+1 ∧ (ls.map Prod.fst).sum=L ∧
      (∀ a ∈ ls, 0<a.1 ∧ a.2 ⊆ F ∧ a.2.card=k) ∧
      ∀ i ∈ F, (ls.map (fun a => if i ∈ a.2 then a.1 else 0)).sum=m i)
    (range : ∀ i ∈ F, 0 ≤ q i ∧ q i ≤ 1) (total : ∑ i ∈ F, q i=k) :
    let L := ∏ i ∈ F, (q i).den
    let m := fun i => (q i).num.toNat*(L/(q i).den)
    let law := (draw L m).map (fun p => ((p.1:ℚ)/L,p.2))
    law.length ≤ F.card+1 ∧ (law.map Prod.fst).sum=1 ∧
    (∀ p ∈ law, 0<p.1 ∧ p.2 ⊆ F ∧ p.2.card=k ∧ ∀ i ∈ F, q i=1 → i ∈ p.2) ∧
    ∀ i ∈ F, (law.map (fun p => if i ∈ p.2 then p.1 else 0)).sum=q i := by
  let L := denominator F q
  let m := counts F q
  have lp : 0 < L := Finset.prod_pos fun i _ => (q i).den_pos
  have lr : 0 < (L:ℚ) := by exact_mod_cast lp
  have scale i (hi : i ∈ F) : (m i:ℚ)=q i*L := by
    have hd := Finset.dvd_prod_of_mem (fun j => (q j).den) hi
    have e : L/(q i).den*(q i).den=L := Nat.div_mul_cancel hd
    have num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr (range i hi).1)
    have n : ((q i).num.toNat:ℚ) = (q i).num := by exact_mod_cast num
    have rep := (div_eq_iff (show ((q i).den:ℚ) ≠ 0 by exact_mod_cast (q i).den_pos.ne')).mp (q i).num_div_den
    change (((q i).num.toNat*(L/(q i).den):ℕ):ℚ) = _
    push_cast
    rw [n,rep]
    have cast : ((L/(q i).den:ℕ):ℚ)*(q i).den=L := by exact_mod_cast e
    linear_combination (q i)*cast
  have mb i (hi : i ∈ F) : m i ≤ L := by
    have b := mul_le_mul_of_nonneg_right (range i hi).2 lr.le
    exact_mod_cast (show (m i:ℚ) ≤ L by rw [scale i hi]; simpa using b)
  have st : ∑ i ∈ F, m i=k*L := by
    have h : (∑ i ∈ F, (m i:ℚ))=(k:ℚ)*L := by
      rw [Finset.sum_congr rfl scale,← Finset.sum_mul,total]
    exact_mod_cast h
  let ls := draw L m
  obtain ⟨len,ws,ok,marg⟩ := spec L m lp mb st
  let normalize := fun p : ℕ × Finset X => ((p.1:ℚ)/L,p.2)
  let law := ls.map normalize
  change law.length ≤ _ ∧ (law.map Prod.fst).sum=1 ∧ _ ∧ _
  have normalize_sum (f : ℕ × Finset X → ℕ) :
      (ls.map (fun p => (f p:ℚ)/L)).sum = ((ls.map f).sum:ℚ)/L := by
    simp only [div_eq_mul_inv,List.sum_map_mul_right,Nat.cast_list_sum,List.map_map,Function.comp_def]
  have mass : (law.map Prod.fst).sum=1 := by
    change ((ls.map normalize).map Prod.fst).sum=1
    rw [List.map_map]; change (ls.map (fun p => (p.1:ℚ)/L)).sum=1
    rw [normalize_sum Prod.fst,ws,div_self lr.ne']
  have inc i (hi : i ∈ F) : (law.map (fun p => if i ∈ p.2 then p.1 else 0)).sum=q i := by
    change ((ls.map normalize).map _).sum=q i
    rw [List.map_map]
    have eq : ((fun p => if i ∈ p.2 then p.1 else 0) ∘ normalize) =
        fun p : ℕ × Finset X => ((if i ∈ p.2 then p.1 else 0 : ℕ):ℚ)/L := by
      funext p; by_cases h : i ∈ p.2 <;> simp [h,normalize,Function.comp_def]
    rw [eq,normalize_sum,marg i hi,scale i hi,mul_div_cancel_right₀ _ lr.ne']
  have lawpos p (hp : p ∈ law) : 0 < p.1 := by
    obtain ⟨s,hm,rfl⟩ := List.mem_map.mp hp
    exact div_pos (by exact_mod_cast (ok s hm).1) lr
  refine ⟨by simpa [law] using len,mass,?_,inc⟩
  intro p hp
  have certain i (hi : i ∈ F) (e : q i=1) : i ∈ p.2 :=
    omitted_zero law i lawpos ((inc i hi).trans (e.trans mass.symm)) p hp
  obtain ⟨s,hm,rfl⟩ := List.mem_map.mp hp
  exact ⟨lawpos _ hp,(ok s hm).2.1,(ok s hm).2.2,certain⟩

theorem rational_target_law (F : Finset X) (k : ℕ) (q : X → ℚ)
    (range : ∀ i ∈ F, 0 ≤ q i ∧ q i ≤ 1) (total : ∑ i ∈ F, q i=k) :
    let law := targetLaw F k q
    law.length ≤ F.card+1 ∧ (law.map Prod.fst).sum=1 ∧
    (∀ p ∈ law, 0<p.1 ∧ p.2 ⊆ F ∧ p.2.card=k ∧ ∀ i ∈ F, q i=1 → i ∈ p.2) ∧
    ∀ i ∈ F, (law.map (fun p => if i ∈ p.2 then p.1 else 0)).sum=q i := by
  exact normalized_target_law F k q (decompose F k (F.card+1)) (target_support F k) range total

#print axioms rational_target_law

#print axioms target_support
end
end KMeansTargetLaw
