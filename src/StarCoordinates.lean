import SignedRounding
import Mathlib.Data.Sum.Order

namespace KMeansStarPlan
open KMeansLinkedGrid KMeansChordObjective KMeansSignedGrid
open scoped BigOperators

def Id.code : Id ι κ → (ι ⊕ₗ ((κ ×ₗ κ) ⊕ₗ κ))
  | .direct i => Sum.inlₗ i
  | .transport s t => Sum.inrₗ (Sum.inlₗ (toLex (s,t)))
  | .extra s => Sum.inrₗ (Sum.inrₗ s)

theorem Id.code_injective : Function.Injective (Id.code (ι:=ι) (κ:=κ)) := by
  intro a b eq
  cases a <;> cases b <;> simp_all [Id.code,Sum.inlₗ,Sum.inrₗ]

instance [LinearOrder ι] [LinearOrder κ] : LinearOrder (Id ι κ) := LinearOrder.lift' Id.code Id.code_injective

private def directE : ι ↪ Id ι κ := ⟨Id.direct,fun _ _ => Id.direct.inj⟩
private def pairE : (κ × κ) ↪ Id ι κ := ⟨fun p => .transport p.1 p.2,by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq; exact Prod.ext (Id.transport.inj eq).1 (Id.transport.inj eq).2⟩
private def extraE : κ ↪ Id ι κ := ⟨Id.extra,fun _ _ => Id.extra.inj⟩

variable [LinearOrder ι] [LinearOrder κ]

def coordinates (F : Finset ι) (S : Finset κ) (owner : ι → Option κ) : Finset (Id ι κ) :=
  ((pieces F owner none).map directE ∪ (S ×ˢ S).map pairE) ∪ S.map extraE

private theorem pieces_disjoint (A : Finset ι) (S : Finset κ) :
    Disjoint (A.map (directE (κ:=κ))) ((S ×ˢ S).map pairE) ∧
    Disjoint (A.map directE ∪ (S ×ˢ S).map pairE) (S.map (extraE (ι:=ι))) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro e ha hb
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨p,_,bad⟩ := Finset.mem_map.mp hb
    cases bad
  · apply Finset.disjoint_left.mpr
    intro e ha hb
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hb
    rcases Finset.mem_union.mp ha with l|r
    · obtain ⟨_,_,bad⟩ := Finset.mem_map.mp l; cases bad
    · obtain ⟨_,_,bad⟩ := Finset.mem_map.mp r; cases bad

theorem coordinate_sum (F : Finset ι) (S : Finset κ) (owner : ι → Option κ) (f : Id ι κ → ℚ) :
    (∑ e ∈ coordinates F S owner,f e)=finiteSum F S owner f := by
  obtain ⟨left,right⟩ := pieces_disjoint (pieces F owner none) S
  rw [coordinates,Finset.sum_union right,Finset.sum_union left]
  simp only [Finset.sum_map,Finset.sum_product]
  rfl

theorem coordinate_count (F : Finset ι) (S : Finset κ) (owner : ι → Option κ) :
    (coordinates F S owner).card≤F.card+S.card^2+S.card := by
  obtain ⟨left,right⟩ := pieces_disjoint (pieces F owner none) S
  rw [coordinates,Finset.card_union_of_disjoint right,Finset.card_union_of_disjoint left]
  simp only [Finset.card_map,Finset.card_product,pow_two]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset _ _)) _) _

def signed (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ) (e : Id ι κ) : ℚ :=
  flag e-((targets S units owner e).card:ℚ)

theorem positive_signed (S : Finset κ) (units : κ → Finset ι) (owner : ι → Option κ)
    (e : Id ι κ) (pos : 0<signed S units owner e) : signed S units owner e=1 := by
  cases e with
  | direct i =>
    change 0<1-((_ : Finset κ).card:ℚ) at pos
    change 1-((_ : Finset κ).card:ℚ)=1
    have z : ((targets S units owner (.direct i)).card:ℚ)<1 := by linarith only [pos]
    have n : (targets S units owner (.direct i)).card<1 := by exact_mod_cast z
    simp [show (targets S units owner (.direct i)).card=0 by omega]
  | transport s t => norm_num [signed,flag,targets] at pos
  | extra s => norm_num [signed,flag,targets] at pos

#print axioms coordinate_sum
#print axioms coordinate_count
#print axioms positive_signed
end KMeansStarPlan
