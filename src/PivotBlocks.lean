import PivotLaw

namespace KMeansPivot
open KMeansSupport KMeansBudget
open private KMeansSupport.hit_union KMeansSupport.possible_subset KMeansSupport.domain_disjoint
  KMeansSupport.ideal_restrict from FiniteSupport
variable {X : Type*} [LinearOrder X]

def coordinates : List (Block X) → Finset X
  | [] => ∅
  | b :: bs => b.1 ∪ coordinates bs

theorem coordinates_eq (bs : List (Block X)) : coordinates bs = domain bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    ext i
    simp [coordinates, domain, ih]

def featureSets (A : Finset X) (d : ℕ) : List (Finset X) :=
  ((guesses (A.sort (· ≤ ·)) d).map List.toFinset).dedup

theorem feature_count (A : Finset X) (d : ℕ) :
    (featureSets A d).length ≤ (1+A.card)^d := by
  apply (List.dedup_sublist _).length_le.trans
  simpa only [List.length_map,Finset.length_sort] using guesses_count (A.sort (· ≤ ·)) d

theorem feature_mem {A H : Finset X} (h : H ⊆ A) (d : ℕ) (small : H.card ≤ d) :
    H ∈ featureSets A d := by
  apply List.mem_dedup.mpr
  apply List.mem_map.mpr
  refine ⟨H.sort (· ≤ ·), (mem_guesses _ _ _).mpr ⟨by simpa using small, ?_⟩, Finset.sort_toFinset _ _⟩
  exact fun i hi => (Finset.mem_sort _).mpr (h ((Finset.mem_sort _).mp hi))

def indicator (H S : Finset X) : ℚ := if H ⊆ S then 1 else 0

theorem indicator_eq (H : Finset X) : indicator H = hit H := by
  funext S
  by_cases h : H ⊆ S <;> simp [indicator,hit,h]

/-- Merge one independent block into an already compressed law, then reduce
on the degree-d feature rows of the union. -/
def extendBlock (A B : Finset X) (dis : Disjoint A B) (d : ℕ) (L R : Law (Finset X))
    (l : IsLaw L) (r : IsLaw R) (sA : ∀ p ∈ L, p.2 ⊆ A) (sB : ∀ p ∈ R, p.2 ⊆ B) :
    {M : Law (Finset X) // M.length ≤ (1+(A ∪ B).card)^d+1 ∧ IsLaw M ∧
      (∀ p ∈ M, ∃ a ∈ L, ∃ b ∈ R, p.2 = a.2 ∪ b.2) ∧
      ∀ H ⊆ A ∪ B, H.card ≤ d →
        mean M (hit H) = mean L (hit (H ∩ A)) * mean R (hit (H ∩ B))} := by
  let combine (s t : Finset X) := s ∪ t
  let raw := L.flatMap fun a => R.map (fun b => (a.1*b.1,combine a.2 b.2))
  have ok : IsLaw raw := product_valid L R combine l r
  have produced (v) (hv : v ∈ raw) : ∃ a ∈ L, ∃ b ∈ R, v.2 = a.2 ∪ b.2 := by
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    exact ⟨a,ha,b,hb,rfl⟩
  have productMoment (H : Finset X) (hH : H ⊆ A ∪ B) :
      mean raw (hit H) = mean L (hit (H ∩ A)) * mean R (hit (H ∩ B)) := by
    exact product_mean L R combine _ _ _ (fun a ha b hb => by
      convert KMeansSupport.hit_union dis (sA a ha) (sB b hb) (H := H) (by
        intro i hi; simpa using Finset.mem_union.mp (hH hi)) using 1
      · apply congrArg (hit H)
        ext i
        simp [combine]
      · congr 2 <;> ext i <;> simp)
  if enough : raw.length ≤ (1+(A ∪ B).card)^d+1 then
    exact ⟨raw,enough,ok,produced,fun H hs _ => productMoment H hs⟩
  else
    let fs := (featureSets (A ∪ B) d).map indicator
    let out := compressLaw raw fs ok
    refine ⟨out.val, out.property.1.trans ?_, out.property.2.1, ?_, ?_⟩
    · exact Nat.add_le_add_right (by simpa only [fs,List.length_map] using feature_count (A ∪ B) d) 1
    · intro p hp
      obtain ⟨v,hv,eq⟩ := out.property.2.2.1 p hp
      simpa only [← eq] using produced v hv
    · intro H hH small
      have mem : indicator H ∈ fs := List.mem_map_of_mem (feature_mem hH d small)
      have e := out.property.2.2.2 _ mem
      rw [indicator_eq] at e
      exact e.trans (productMoment H hH)

/-- Deterministic implementation of the disjoint-block support lemma used
by the graph sampler (degree two) and trigger sampler (degree four). -/
def compressBlocks (bs : List (Block X)) (d : ℕ)
    (disjoint : bs.Pairwise (fun a b => Disjoint a.1 b.1))
    (valid : ∀ b ∈ bs, IsLaw b.2 ∧ ∀ p ∈ b.2, p.2 ⊆ b.1) :
    {M : Law (Finset X) // M.length ≤ (1+(domain bs).card)^d+1 ∧ IsLaw M ∧
      (∀ s ∈ M, reachable bs s.2) ∧
      ∀ H ⊆ domain bs, H.card ≤ d → mean M (hit H) = ideal bs H} :=
  match bs with
  | [] => by
    refine ⟨[(1,∅)], by simp [domain], by simp [IsLaw], ?_, ?_⟩
    · intro s hs
      simp only [List.mem_singleton] at hs
      subst s
      rfl
    · intro H sub _
      have eq : H=∅ := Finset.subset_empty.mp sub
      simp [eq,ideal,mean,hit]
  | b :: tail => by
    have dis := List.pairwise_cons.mp disjoint
    have vb := valid b (List.mem_cons_self ..)
    have vt a (ha : a ∈ tail) := valid a (List.mem_cons_of_mem _ ha)
    let rest := compressBlocks tail d dis.2 vt
    have within p (hp : p ∈ rest.val) : p.2 ⊆ coordinates tail := by
      rw [coordinates_eq]
      exact KMeansSupport.possible_subset tail (fun a ha => (vt a ha).2) _ (rest.property.2.2.1 p hp)
    let out := extendBlock b.1 (coordinates tail) (by rw [coordinates_eq]; exact KMeansSupport.domain_disjoint tail dis.1)
      d b.2 rest.val vb.1 rest.property.2.1 vb.2 within
    have dom : domain (b :: tail) = b.1 ∪ coordinates tail := (coordinates_eq (b :: tail)).symm
    refine ⟨out.val, ?_, out.property.2.1, ?_, ?_⟩
    · simpa only [dom] using out.property.1
    · intro s hs
      obtain ⟨a,ha,t,ht,eq⟩ := out.property.2.2.1 s hs
      exact ⟨a,ha,t.2,rest.property.2.2.1 _ ht,eq.trans (by ext; simp)⟩
    · intro H sub small
      have hh : H ⊆ b.1 ∪ coordinates tail := by simpa only [dom] using sub
      have m := out.property.2.2.2 H hh small
      have sub' : H ∩ coordinates tail ⊆ domain tail := (coordinates_eq tail) ▸ Finset.inter_subset_right
      have tailMoment := rest.property.2.2.2 _ sub' ((Finset.card_le_card Finset.inter_subset_left).trans small)
      rw [tailMoment] at m
      have same : ideal tail (H ∩ coordinates tail) = ideal tail H := by
        rw [coordinates_eq]
        convert KMeansSupport.ideal_restrict tail H using 2
        ext
        simp
      rw [same] at m
      refine m.trans ?_
      change _ = mean b.2 (hit _) * ideal tail H
      exact congrArg (fun U => mean b.2 (hit U) * ideal tail H) (by ext i; simp)

#print axioms extendBlock
#print axioms compressBlocks
end KMeansPivot
