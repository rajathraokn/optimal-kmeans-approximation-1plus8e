import OpenAIGridBundleRadii
import OpenAIGridOrderedPoints
namespace KMeansLP.GridEncoding
open KMeansHistory KMeansPieces KMeansNearestPieces GridGeometry KMeansGridInput KMeansStarPlan KMeansConcreteBundles
open OAI.MetricKMedian Binary Binary.Automatic
noncomputable section

def backupTest (z : GeometryData) (s t : ℕ) :=
  !decide (t=s) && decide (atPair z.1.2.1.2 s t = LPBinary.minimum (otherRows z s))

def backup (z : GeometryData) (s : ℕ) :=
  ((idsTrue z.2).filter (backupTest z s)).head?.getD s

@[fun_prop] theorem backupTest_poly : Poly (fun v : GeometryData × ℕ × ℕ => backupTest v.1 v.2.1 v.2.2) := by
  have hm := Poly.comp (show Poly LPBinary.minimum from ⟨LPBinary.Program.minimumProgram⟩)
    (Poly.comp otherRows_poly (g:=fun v : GeometryData × ℕ × ℕ => (v.1,v.2.1)) (by fun_prop))
  unfold backupTest atPair atRat
  fun_prop (disch := assumption)

@[fun_prop] theorem backup_poly : Poly (fun v : GeometryData × ℕ => backup v.1 v.2) := by
  let fs := fun v : GeometryData × ℕ => (idsTrue v.1.2).filter (backupTest v.1 v.2)
  have hf : Poly fs := by
    apply Poly.list_filter
    · exact Poly.comp backupTest_poly (g:=fun v : (GeometryData × ℕ) × ℕ => (v.1.1,v.1.2,v.2)) (by fun_prop)
    · exact Poly.comp idsTrue_poly (g:=fun v : GeometryData × ℕ => v.1.2) (by fun_prop)
  have eq : (fun v : GeometryData × ℕ => backup v.1 v.2) =
      fun v => if (fs v).isEmpty then v.2 else (fs v).head?.getD 0 := by
    funext v
    change (fs v).head?.getD v.2 = _
    cases fs v <;> rfl
  rw [eq]
  exact Poly.ite (Poly.comp Poly.list_empty hf) Poly.snd (Poly.list_head_comp 0 hf)

private theorem chooseOther {α : Type} [LinearOrder α] (S : Finset α) (d : α → α → ℚ) (s : α) :
    nearestOther S d s =
      (S.sort.filter (fun t => decide (t ≠ s ∧ d s t = other S d s))).head?.getD s := by
  rw [orderedFilter]
  have eq : S.filter (fun t => t ≠ s ∧ d s t = other S d s) =
      (S.erase s).filter (fun t => d s t = other S d s) := by
    ext t; simp only [Finset.mem_filter,Finset.mem_erase]; tauto
  rw [eq]
  unfold nearestOther
  dsimp only
  split
  next h =>
    rw [Finset.min'_eq_sorted_zero,List.head?_eq_getElem?,List.getElem?_eq_getElem
      (by rw [Finset.length_sort]; exact Finset.card_pos.mpr h)]
    rfl
  next h => rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp

private theorem mappedChoice {α β : Type} (l : List α) (f : α → β) (test : β → Bool) (a : α) :
    (((l.map f).filter test).head?).getD (f a) = f (((l.filter (test ∘ f)).head?).getD a) := by
  rw [List.head?_filter,List.find?_map,List.head?_filter]
  cases l.find? (test ∘ f) <;> rfl

theorem backup_exact (x : Instance) (h M δ : ℚ) (s : Fin x.I.clients.card) :
    ∃ r : Fin x.I.clients.card, backup (encodedGeometry x h M) s = r.val ∧
      (enum x.I.clients r : Fin x.I.n) = nearestOther (x.setup h M δ).reps x.I.d (enum x.I.clients s) := by
  let S : Finset (Fin x.I.clients.card) := x.repSet h M
  let e := x.I.clients.orderEmbOfFin (k:=x.I.clients.card) rfl
  let test := fun t => decide (t ≠ e s ∧ x.I.d (e s) t = other (x.setup h M δ).reps x.I.d (e s))
  let r := ((S.sort.filter (test ∘ e)).head?).getD s
  refine ⟨r,?_,?_⟩
  · change (((idsTrue (SparseGraph.ListOperation.setView S)).filter _).head?).getD s.val = _
    rw [ids_sorted]
    refine (mappedChoice S.sort Fin.val (backupTest (encodedGeometry x h M) s) s).trans ?_
    have agree : (backupTest (encodedGeometry x h M) s ∘ Fin.val) = test ∘ e := by
      funext a
      apply Bool.eq_iff_iff.mpr
      change (!decide (a.val=s.val) && decide (atPair (x.view h).2.1.2 s a =
        LPBinary.minimum (otherRows (encodedGeometry x h M) s))) = true ↔ test (e a) = true
      rw [other_exact x h M δ s,distCC x h s a]
      simp only [test,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
        decide_eq_true_eq,Fin.val_inj,ne_eq,e.injective.eq_iff]
      rfl
    rw [agree]
  · rw [chooseOther,←repOrder x h M δ]
    exact (mappedChoice S.sort (fun a => e a) test s).symm

#print axioms backup_exact
#print axioms backup_poly
end
end KMeansLP.GridEncoding
