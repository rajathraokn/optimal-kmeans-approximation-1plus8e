import Natural

namespace KMeansCentered
open KMeansBox KMeansKernel

abbrev Region := Fin 4 → Box

def divide (B : Region) (j : Fin 4) (right : Bool) : Region := fun i =>
  if i=j then
    if right then ⟨midpoint (B i),(B i).hi⟩ else ⟨(B i).lo,midpoint (B i)⟩
  else B i

theorem divide_covers (B : Region) (j : Fin 4) (p : Fin 4 → ℝ) (hp : ∀ i, (B i).holds (p i)) :
    (∀ i, (divide B j false i).holds (p i)) ∨ (∀ i, (divide B j true i).holds (p i)) := by
  rcases le_total (p j) (midpoint (B j):ℝ) with h | h
  · left
    intro i
    by_cases ij : i=j
    · subst i
      exact (show (B j).lo ≤ p j ∧ p j ≤ midpoint (B j) from ⟨(hp j).1,h⟩)
        |> (by simpa only [divide,ite_true,Bool.false_eq_true,ite_false] using! ·)
    · simpa only [divide,ite_eq_right ij] using! hp i
  · right
    intro i
    by_cases ij : i=j
    · subst i
      simpa only [divide,ite_true] using!
        (show (midpoint (B j):ℝ) ≤ p j ∧ p j ≤ (B j).hi from ⟨h,(hp j).2⟩)
    · simpa only [divide,ite_eq_right ij] using! hp i

def tubeCheck (B : Region) : Bool :=
  let W := (1:Box)-B 2-B 3
  let w := (1-B 0)*B 1
  decide (0 < W.lo ∧ w.hi ≤ 31/1000 ∧
    969/1000*W.hi ≤ (B 2).lo ∧ (B 2).hi ≤ 1031/1000*W.lo ∧
    969/1000*W.hi ≤ (B 3).lo ∧ (B 3).hi ≤ 1031/1000*W.lo)

theorem tubeCheck_sound (B : Region) (p : Fin 4 → ℝ) (hp : ∀ i, (B i).holds (p i))
    (ok : tubeCheck B = true) :
    localTube false false (p 2/(1-p 2-p 3)) (p 3/(1-p 2-p 3)) ((1-p 0)*p 1) := by
  let W := (1:Box)-B 2-B 3
  have one : (1:Box).holds (1:ℝ) := by simpa only [Rat.cast_one] using! Box.point_holds (1:ℚ)
  have w := Box.mul_holds (Box.sub_holds one (hp 0)) (hp 1)
  have wh : W.holds (1-p 2-p 3) := Box.sub_holds (Box.sub_holds one (hp 2)) (hp 3)
  obtain ⟨wp,w',al,ah,bl,bh⟩ := of_decide_eq_true ok
  have pos := (show (0:ℝ) < W.lo by exact_mod_cast wp).trans_le wh.1
  have bounds (j : Fin 4) (a : (969:ℚ)/1000*W.hi ≤ (B j).lo) (b : (B j).hi ≤ 1031/1000*W.lo) :
      |p j/(1-p 2-p 3)-1| ≤ 31/1000 := by
    have low : (969:ℝ)/1000*(W.hi:ℝ) ≤ (B j).lo := by simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using! (Rat.cast_le (K:=ℝ)).mpr a
    have high : ((B j).hi:ℝ) ≤ 1031/1000*(W.lo:ℝ) := by simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using! (Rat.cast_le (K:=ℝ)).mpr b
    have low' : (969:ℝ)/1000 ≤ p j/(1-p 2-p 3) :=
      (le_div_iff₀ pos).mpr (by linarith only [low,wh.2,(hp j).1])
    have high' : p j/(1-p 2-p 3) ≤ (1031:ℝ)/1000 :=
      (div_le_iff₀ pos).mpr (by linarith only [high,wh.1,(hp j).2])
    rw [abs_le]
    constructor <;> linarith
  refine ⟨rfl,rfl,w.2.trans ?_,bounds 2 al ah,bounds 3 bl bh⟩
  simpa only [Rat.cast_div,Rat.cast_ofNat] using! (Rat.cast_le (K:=ℝ)).mpr w'

inductive Tree where
  | natural (t t' : ℚ)
  | centered (t t' : ℚ)
  | exterior
  | tube
  | split (j : Fin 4) (left right : Tree)

def Tree.accept (e e' : Bool) (B : Region) : Tree → Bool
  | .natural t t' => naturalCheck B e e' t t'
  | .centered t t' => check B e e' t t'
  | .exterior => decide (1 ≤ (B 2).lo+(B 3).lo ∨ (e=e' ∧ (B 3).hi < (B 2).lo))
  | .tube => !e && !e' && tubeCheck B
  | .split j l r => l.accept e e' (divide B j false) && r.accept e e' (divide B j true)

def Certified (B : Region) (e e' : Bool) : Prop :=
  ∀ (p : Fin 4 → ℝ), (∀ i, (B i).holds (p i)) → 0 ≤ p 2 → 0 ≤ p 3 → p 2+p 3 < 1 →
    ordered e e' (p 2) (p 3) →
    ¬localTube e e' (p 2/(1-p 2-p 3)) (p 3/(1-p 2-p 3)) ((1-p 0)*p 1) →
    ∃ t t' : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ t' ∧ t' ≤ 1 ∧ ∀ b b', physicalGap p e e' b b' t t' ≤ 0

theorem certified_split (B : Region) (e e' : Bool) (j : Fin 4)
    (l : Certified (divide B j false) e e') (r : Certified (divide B j true) e e') :
    Certified B e e' := by
  intro p hp hu hz hw ho ht
  rcases divide_covers B j p hp with h | h
  · exact l p h hu hz hw ho ht
  · exact r p h hu hz hw ho ht

theorem certified_transport {B C : Region} {e e' : Bool} (eq : ∀ i, B i = C i)
    (h : Certified C e e') : Certified B e e' := by
  rwa [funext eq]

theorem certified_children (B L R : Region) (e e' : Bool) (j : Fin 4)
    (bounds : (∀ i, divide B j false i = L i) ∧ (∀ i, divide B j true i = R i))
    (hl : Certified L e e') (hr : Certified R e e') : Certified B e e' := by
  apply certified_split _ _ _ j
  · rw [funext bounds.1]
    exact hl
  · rw [funext bounds.2]
    exact hr

theorem accepted_tree (tree : Tree) (e e' : Bool) (B : Region) (ok : tree.accept e e' B = true) :
    Certified B e e' := by
  induction tree generalizing B with
  | natural t t' =>
    intro p hp hu hz hw _ _
    exact ⟨t,t',naturalCheck_sound _ _ _ _ _ ok _ hp hu hz hw⟩
  | centered t t' =>
    intro p hp _ _ _ _ _
    exact ⟨t,t',check_sound _ _ _ _ _ ok _ hp⟩
  | exterior =>
    intro p hp _ _ hw ho _
    rcases of_decide_eq_true ok with a | ⟨rfl,b⟩
    · have h : (1:ℝ) ≤ ((B 2).lo:ℝ)+(B 3).lo := by exact_mod_cast a
      exact False.elim (by linarith only [h,hw,(hp 2).1,(hp 3).1])
    · have h : ((B 3).hi:ℝ) < (B 2).lo := by exact_mod_cast b
      rcases ho with ⟨rfl,h'⟩ | ⟨_,h'⟩
      · cases h'
      · exact False.elim (by linarith only [h,h',(hp 2).1,(hp 3).2])
  | tube =>
    intro p hp _ _ _ _ ht
    simp only [Tree.accept,Bool.and_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨⟨rfl,rfl⟩,ok⟩ := ok
    exact (ht (tubeCheck_sound _ _ hp ok)).elim
  | split j l r ih jh =>
    intro p hp hu hz hw ho ht
    simp only [Tree.accept,Bool.and_eq_true] at ok
    rcases divide_covers B j p hp with h | h
    · exact ih _ ok.1 _ h hu hz hw ho ht
    · exact jh _ ok.2 _ h hu hz hw ho ht

#print axioms accepted_tree
end KMeansCentered
