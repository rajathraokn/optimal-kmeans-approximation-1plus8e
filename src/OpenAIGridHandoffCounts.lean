import OpenAIGridStarTables
import OpenAIGridRetainedCounts
import ClipHandoff
import ActivationMass

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles KMeansClipHandoff
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section
local instance {n : ℕ} : LinearOrder (Label (Fin n)) := KMeansGridInput.labelOrder

def ownerMass (δ : ℚ) (z : GeometryData) (s : ℕ) :=
  ((pieceList z.1).map (fun p => if Poly.natMember (ownerList δ z p,s) then p.2.2-p.2.1 else 0)).sum

@[fun_prop] theorem ownerMass_poly (δ : ℚ) : Poly (fun v : GeometryData × ℕ => ownerMass δ v.1 v.2) := by
  unfold ownerMass
  apply Poly.comp Poly.rat_sum
  apply Poly.list_map
  · have own := Poly.comp (ownerList_poly δ) (g:=fun v : (GeometryData × ℕ) × PieceRow => (v.1.1,v.2)) (by fun_prop)
    apply Poly.ite <;> fun_prop (disch := assumption)
  · exact Poly.comp pieceList_poly (g:=fun v : GeometryData × ℕ => v.1.1) (by fun_prop)

theorem ownerMass_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) (s : Fin x.I.clients.card) :
    let B := x.setup h M δ
    ownerMass δ (encodedGeometry x h M) s = mass B.facilities B.owner (fun p => heft p.2) (enum x.I.clients s) := by
  let B := x.setup h M δ
  let j := (enum x.I.clients s : Fin x.I.n)
  have eq := sum_pieces x h M δ (fun p => if Poly.natMember (ownerList δ (encodedGeometry x h M) p,s.val) then p.2.2-p.2.1 else 0)
    (fun p => if B.owner p = some j then heft p.2 else 0) (fun p hp => by
      rw [if_congr (owned_exact x h M δ hδ s p hp) rfl rfl]
      rfl)
  rw [←Finset.sum_filter] at eq
  exact eq

abbrev CountInput := GeometryData × List (List ℕ)
def received (v : CountInput) (s : ℕ) := (v.2[s]?.getD []).sum
def kept (Δ : ℕ) (u : ℕ) := if decide (u ≤ Δ/2) then u else Δ/2
theorem kept_exact (Δ u : ℕ) : kept Δ u = clipped Δ u := by simp only [kept,clipped,min_def,decide_eq_true_eq]

@[fun_prop] theorem received_poly : Poly (fun v : CountInput × ℕ => received v.1 v.2) := by
  unfold received
  apply Poly.comp GridRetained.natSum_poly
  fun_prop

@[fun_prop] theorem kept_poly (Δ : ℕ) : Poly (kept Δ) := by unfold kept; fun_prop

def pieceCount (Δ : ℕ) (δ : ℚ) (v : CountInput) (p : PieceRow) (n : ℕ) : ℚ :=
  let ids := ownerList δ v.1 p
  let s := ids.head?.getD 0
  if ids.isEmpty then n else ((Δ-kept Δ (received v s) : ℕ):ℚ)*(p.2.2-p.2.1)/ownerMass δ v.1 s

@[fun_prop] theorem pieceCount_poly (Δ : ℕ) (δ : ℚ) :
    Poly (fun v : CountInput × (PieceRow × ℕ) => pieceCount Δ δ v.1 v.2.1 v.2.2) := by
  have own := Poly.comp (ownerList_poly δ) (g:=fun v : CountInput × PieceRow × ℕ => (v.1.1,v.2.1)) (by fun_prop)
  let s := fun v : CountInput × PieceRow × ℕ => (ownerList δ v.1.1 v.2.1).head?.getD 0
  have hs : Poly s := Poly.list_head_comp 0 own
  have got := Poly.comp received_poly (g:=fun v : CountInput × PieceRow × ℕ => (v.1,s v)) (Poly.pair Poly.fst hs)
  have ms := Poly.comp (ownerMass_poly δ) (g:=fun v : CountInput × PieceRow × ℕ => (v.1.1,s v)) (Poly.pair (by fun_prop) hs)
  unfold s at *
  unfold pieceCount
  apply Poly.ite <;> fun_prop (disch := assumption)

def handoffRows (Δ : ℕ) (δ : ℚ) (v : CountInput × List ℕ) :=
  ((pieceList v.1.1.1).zip v.2).map (fun row => pieceCount Δ δ v.1 row.1 row.2)
@[fun_prop] theorem handoffRows_poly (Δ : ℕ) (δ : ℚ) : Poly (handoffRows Δ δ) := by
  unfold handoffRows
  apply Poly.list_map
  · exact Poly.comp (pieceCount_poly Δ δ) (g:=fun v : (CountInput × List ℕ) × PieceRow × ℕ => (v.1.1,v.2)) (by fun_prop)
  · fun_prop

def columnCounts (x : Instance) {α : Type*} [LinearOrder α] (E : Finset α) (A : α → Fin x.I.n → ℕ) :=
  List.ofFn fun s : Fin x.I.clients.card => E.sort.map (fun e => A e (enum x.I.clients s))

theorem received_exact (x : Instance) (z : GeometryData) {α : Type*} [LinearOrder α]
    (E : Finset α) (A : α → Fin x.I.n → ℕ) (s : Fin x.I.clients.card) :
    received (z,columnCounts x E A) s = ∑ e ∈ E,A e (enum x.I.clients s) := by
  simp only [received,columnCounts,List.getElem?_ofFn,dite_eq_left s.isLt,Option.getD_some]
  simpa only [Finset.sort_toFinset] using (List.sum_toFinset (fun e => A e (enum x.I.clients s)) (E.sort_nodup (· ≤ ·))).symm

private theorem zip_map_same {α β γ : Type*} (xs : List α) (f : α → β) (g : α → γ) :
    (xs.map f).zip (xs.map g) = xs.map (fun a => (f a,g a)) := by induction xs <;> simp_all

theorem handoffRows_exact (x : Instance) (h M δ : ℚ) (hδ : 0 ≤ δ) (Δ : ℕ)
    (E : Finset (Id (Label (Fin x.I.n)) (Fin x.I.n))) (op : Label (Fin x.I.n) → ℕ)
    (A : Id (Label (Fin x.I.n)) (Fin x.I.n) → Fin x.I.n → ℕ) :
    let B := x.setup h M δ
    let v := (encodedGeometry x h M,columnCounts x E A)
    handoffRows Δ δ (v,(ordPieces x).map (fun p => op (origPiece x p))) =
      (ordPieces x).map (fun p => handoff B.facilities B.owner (fun a => heft a.2) Δ op (incomingCount E A) (origPiece x p)) := by
  dsimp only
  unfold handoffRows
  change ((pieceList (x.view h)).zip _).map _ = _
  rw [←pack_ord,zip_map_same,List.map_map]
  apply List.map_congr_left
  rintro ⟨i,lo,hi⟩ hp
  have hm : (i.val,lo,hi) ∈ pieceList (x.view h) := by
    rw [←pack_ord]
    exact List.mem_map.mpr ⟨(i,lo,hi),hp,rfl⟩
  obtain ⟨o,how,ho⟩ := owner_exact x h M δ hδ i lo hi hm
  simp only [Function.comp_def,pieceCount,handoff,origPiece,packPiece]
  rw [how,ho]
  cases o with
  | none => rfl
  | some s =>
    simp only [Option.toList_some,List.map_cons,List.map_nil,List.isEmpty_cons,ite_false,List.head?_cons,
      Option.getD_some,Option.map_some,Bool.false_eq_true]
    rw [ownerMass_exact x h M δ hδ s,received_exact,kept_exact]
    rfl

#print axioms handoffRows_poly
#print axioms handoffRows_exact
end
end KMeansLP.GridEncoding
