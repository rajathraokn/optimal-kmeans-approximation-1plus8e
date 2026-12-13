import OpenAIMetricGridPieces
import OpenAIMetricRepresentatives
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry
open scoped BigOperators
noncomputable section

abbrev OrdPiece (x : Instance) := Fin x.F.card × ℚ × ℚ
def packPiece (x : Instance) (p : OrdPiece x) : PieceRow := (p.1.val,p.2)
def origPiece (x : Instance) (p : OrdPiece x) : Label (Fin x.I.n) := (enum x.F p.1,p.2)
theorem orig_inj (x : Instance) : Function.Injective (origPiece x) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ he
  have a : ((enum x.F i : x.F) : Fin x.I.n) = enum x.F j := congrArg Prod.fst he
  exact Prod.ext ((enum x.F).injective (Subtype.ext a)) (congrArg (fun z : Label (Fin x.I.n) => z.2) he)

def family (x : Instance) (i : Fin x.F.card) :=
  slices x.I.clients (x.offered i) (fun j => x.values j (enum x.F i))

def ordPieces (x : Instance) : List (OrdPiece x) :=
  (List.finRange x.F.card).flatMap (fun i => (family x i).map (fun p => (i,p)))

theorem pack_ord (x : Instance) (h : ℚ) :
    (ordPieces x).map (packPiece x) = pieceList (x.view h) := by
  rw [pieceList_exact,ordPieces,List.map_flatMap]
  simp only [List.map_map,Function.comp_def,packPiece,family]

theorem ord_mem (x : Instance) (p : OrdPiece x) : p ∈ ordPieces x ↔ p.2 ∈ family x p.1 := by
  rcases p with ⟨i,z⟩
  simp [ordPieces]

theorem ord_nodup (x : Instance) : (ordPieces x).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    apply List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2)
    apply List.Nodup.of_map Prod.snd
    rw [family,slices,upperEnds]
    exact Finset.sort_nodup _ _
  · apply (List.nodup_finRange _).imp
    intro i j ne
    apply List.disjoint_left.mpr
    intro p hp hq
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨w,_,e⟩ := List.mem_map.mp hq
    exact ne (congrArg Prod.fst e).symm

theorem labels (x : Instance) (h M δ : ℚ) : ((ordPieces x).map (origPiece x)).toFinset =
    (x.setup h M δ).facilities := by
  ext p
  rcases p with ⟨a,z⟩
  change _ ↔ (a,z) ∈ table x.F x.I.clients x.cap x.values
  rw [table_mem]
  simp only [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨⟨i,u⟩,hp,e⟩
    cases e
    exact ⟨(enum x.F i).property,(ord_mem x _).mp hp⟩
  · rintro ⟨ha,hp⟩
    obtain ⟨i,hi⟩ := (enum x.F).surjective ⟨a,ha⟩
    have e : (enum x.F i : Fin x.I.n) = a := congrArg Subtype.val hi
    refine ⟨(i,z),(ord_mem x _).mpr ?_,Prod.ext e rfl⟩
    change z ∈ slices x.I.clients (x.cap (enum x.F i)) (fun j => x.values j (enum x.F i))
    rw [e]
    exact hp

/-- Sums over the binary piece rows count each geometric facility label exactly once. -/
theorem sum_pieces (x : Instance) (h M δ : ℚ) (v : PieceRow → ℚ) (w : Label (Fin x.I.n) → ℚ)
    (agree : ∀ p ∈ ordPieces x, v (packPiece x p) = w (origPiece x p)) :
    ((pieceList (x.view h)).map v).sum = ∑ p ∈ (x.setup h M δ).facilities,w p := by
  rw [←pack_ord,←labels, List.sum_toFinset _ ((ord_nodup x).map (orig_inj x))]
  apply congrArg List.sum
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  exact agree

#print axioms sum_pieces
end
end KMeansLP.GridEncoding
