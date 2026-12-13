import NearestUnits

/-! GP.1. Split each facility interval at the cut used by every client.
Cuts of value zero are removed. A facility with zero capacity has no
pieces, and ties between cuts create no duplicate pieces. -/
namespace KMeansPieces
open KMeansNearestGrid
open scoped BigOperators

def sequence (lo : ℚ) : List ℚ → List (ℚ × ℚ)
  | [] => []
  | t::ts => (lo,t)::sequence t ts

def heft (p : ℚ × ℚ) := p.2-p.1
def prefixMass (c : ℚ) (l : List (ℚ × ℚ)) :=
  (l.map (fun p => if p.2≤c then heft p else 0)).sum

theorem upperEnds (lo : ℚ) (l : List ℚ) : (sequence lo l).map Prod.snd = l := by
  induction l generalizing lo with
  | nil => rfl
  | cons t ts ih => simp [sequence,ih]

theorem intervals (lo : ℚ) (l : List ℚ) (ordered : l.Pairwise (· < ·))
    (above : ∀ t ∈ l,lo<t) : ∀ p ∈ sequence lo l,lo ≤ p.1 ∧ p.1 < p.2 := by
  induction l generalizing lo with
  | nil => simp [sequence]
  | cons t l ih =>
    obtain ⟨after,ordered'⟩ := List.pairwise_cons.mp ordered
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · exact ⟨le_rfl,above _ (by simp)⟩
    · obtain ⟨lower,pos⟩ := ih t ordered' after p h
      exact ⟨(above _ (by simp)).le.trans lower,pos⟩

theorem firstCut (lo c : ℚ) (l : List ℚ) (ordered : l.Pairwise (· < ·))
    (above : ∀ t ∈ l,lo<t) (target : c=lo ∨ c ∈ l) :
    prefixMass c (sequence lo l)=c-lo := by
  induction l generalizing lo with
  | nil =>
    have e : c=lo := target.resolve_right (by simp)
    simp [prefixMass,sequence,e]
  | cons t l ih =>
    obtain ⟨after,ordered'⟩ := List.pairwise_cons.mp ordered
    have first := above t (by simp)
    by_cases zero : c=lo
    · have h (p : ℚ × ℚ) (hp : p ∈ sequence lo (t::l)) : c<p.2 := by
        have ⟨left,right⟩ := intervals lo _ ordered above p hp
        linarith
      have empty : prefixMass c (sequence lo (t::l))=0 := by
        apply List.sum_eq_zero
        intro a ha
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
        simp [not_le.mpr (h p hp)]
      simpa [zero] using empty
    · obtain eq|mem := List.mem_cons.mp (target.resolve_left zero)
      · subst c
        have tail := ih t ordered' after (Or.inl rfl)
        simp only [prefixMass,sequence,List.map_cons,List.sum_cons,le_refl,if_true,heft] at ⊢
        change t-lo+prefixMass t (sequence t l)=_
        rw [tail]; ring
      · have tail := ih t ordered' after (Or.inr mem)
        simp only [prefixMass,sequence,List.map_cons,List.sum_cons,if_pos (after c mem).le,heft]
        change t-lo+prefixMass c (sequence t l)=c-lo
        rw [tail]; ring

variable {J : Type*}

def cuts (C : Finset J) (cap : ℚ) (offered : J → ℚ) :=
  (insert cap (C.image offered)).erase 0

def slices (C : Finset J) (cap : ℚ) (offered : J → ℚ) :=
  sequence 0 ((cuts C cap offered).sort (· ≤ ·))

theorem slices_spec (C : Finset J) (cap : ℚ) (v : J → ℚ) (pos : 0 ≤ cap)
    (bounds : ∀ j ∈ C,0≤v j ∧ v j≤cap) :
    (slices C cap v).length≤C.card+1 ∧
    (∀ p ∈ slices C cap v,0≤p.1 ∧ 0<heft p ∧ p.2≤cap) ∧
    ((slices C cap v).map heft).sum=cap ∧
    ∀ j ∈ C,prefixMass (v j) (slices C cap v)=v j := by
  let T := cuts C cap v
  let l := T.sort (· ≤ ·)
  have st : l.Pairwise (· < ·) := (T.sortedLT_sort).pairwise
  have cutBound (t : ℚ) (ht : t ∈ T) : 0<t ∧ t≤cap := by
    obtain ⟨nz,mem⟩ := Finset.mem_erase.mp ht
    rcases Finset.mem_insert.mp mem with eq|occ
    · subst t
      exact ⟨lt_of_le_of_ne pos nz.symm,le_rfl⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp occ
      obtain ⟨low,high⟩ := bounds j hj
      exact ⟨lt_of_le_of_ne low nz.symm,high⟩
  have above := fun t (ht : t ∈ l) => (cutBound _ ((Finset.mem_sort _).mp ht)).1
  have inPiece (p : ℚ × ℚ) (hp : p ∈ sequence 0 l) : p.2≤cap := by
    have h : p.2 ∈ l := (upperEnds 0 l) ▸ List.mem_map.mpr ⟨p,hp,rfl⟩
    exact (cutBound _ ((Finset.mem_sort _).mp h)).2
  have endCap : cap=0 ∨ cap ∈ l := by
    by_cases z : cap=0
    · exact Or.inl z
    · exact Or.inr ((Finset.mem_sort _).mpr (Finset.mem_erase.mpr ⟨z,Finset.mem_insert_self _ _⟩))
  refine ⟨?_,?_,?_,?_⟩
  · have eq := congrArg List.length (upperEnds 0 l)
    simp only [List.length_map] at eq
    change (sequence 0 l).length≤_
    rw [eq,show l.length=T.card from Finset.length_sort _]
    exact (Finset.card_le_card (Finset.erase_subset _ _)).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))
  · intro p hp
    obtain ⟨lo,less⟩ := intervals 0 l st above p hp
    exact ⟨lo,sub_pos.mpr less,inPiece p hp⟩
  · have eq := firstCut 0 cap l st above endCap
    change ((sequence 0 l).map heft).sum = _
    have same : (sequence 0 l).map (fun p => if p.2≤cap then heft p else 0)=(sequence 0 l).map heft :=
      List.map_congr_left fun p hp => if_pos (inPiece p hp)
    rw [prefixMass,same,sub_zero] at eq
    exact eq
  · intro j hj
    have target : v j=0 ∨ v j ∈ l := by
      by_cases z : v j=0
      · exact Or.inl z
      · exact Or.inr ((Finset.mem_sort _).mpr (Finset.mem_erase.mpr ⟨z,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)⟩))
    exact (firstCut 0 _ l st above target).trans (sub_zero _)

/-- If positive mass is taken from i while unused capacity remains at j,
then i costs at most j. This is the nearest-order boundary needed for the
far-client comparison, including the case of tied facilities. -/
theorem fill_order {ι : Type*} (cap price : ι → ℚ) (l : List ι) (target : ℚ)
    (sort : l.Pairwise (fun i j => price i≤price j)) (ht : 0≤target)
    (hc : ∀ i ∈ l,0≤cap i) :
    ∀ a ∈ fill cap l target, ∀ b ∈ fill cap l target,
      0<a.2 → b.2<cap b.1 → price a.1≤price b.1 := by
  induction l generalizing target with
  | nil => simp [fill]
  | cons i l ih =>
    let used := min target (cap i)
    let rest := fill cap l (target-used)
    have nonneg := sub_nonneg.mpr (min_le_left target (cap i))
    have capRest := fun j (h : j ∈ l) => hc j (List.mem_cons_of_mem _ h)
    have ⟨first,tail⟩ := List.pairwise_cons.mp sort
    intro a ha b hb pa slack
    rcases List.mem_cons.mp ha with ea|ma <;> rcases List.mem_cons.mp hb with eb|mb
    · subst a; subst b; exact le_rfl
    · subst a
      have inside : b.1 ∈ l := (labels cap l (target-used)) ▸ List.mem_map.mpr ⟨b,mb,rfl⟩
      exact first _ inside
    · subst b
      have empty : target-used=0 := by
        change min target (cap i)<cap i at slack
        dsimp [used]
        rw [min_eq_left (by contrapose! slack; exact min_eq_right slack.le |>.ge),sub_self]
      have h := (feasible cap l (target-used) nonneg capRest).2
      have allNN := (feasible cap l (target-used) nonneg capRest).1
      have low := List.single_le_sum (l:=rest.map Prod.snd)
        (fun q hq => by obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq; exact (allNN p hp).1)
        a.2 (List.mem_map.mpr ⟨a,ma,rfl⟩)
      change a.2 ≤ (List.map Prod.snd (fill cap l (target-used))).sum at low
      rw [h,empty] at low
      linarith only [low,min_le_left (0:ℚ) (l.map cap).sum,pa]
    · exact ih _ tail nonneg capRest a ma b mb pa slack

#print axioms slices_spec
#print axioms fill_order
end KMeansPieces
