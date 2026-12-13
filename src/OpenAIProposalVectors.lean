import OpenAIFullBranches

namespace KMeansPhysicalCopies.FullBranches
open KMeansRounding Finset KMeansRuntime.Branch OAI.MetricKMedian Binary Binary.Automatic

abbrev Raw := ((ℕ × ℚ × ℚ) × List Bool) × List (List Bool)

def Input.raw (x : Input) : Raw :=
  (((x.Δ,x.p,x.φ), List.ofFn fun i => decide (slot x.m x.Δ i ∈ x.A)),
   List.ofFn fun h => List.ofFn fun i => decide ((slot x.m x.Δ i,slot x.m x.Δ h) ∈ x.G))

def rawB (x : Raw) : List ℚ := x.1.2.map fun _ => x.1.1.2.1

def degree (x : List Bool × List Bool) : ℕ :=
  (x.1.zip x.2 |>.filter fun z => z.1 && z.2).length

def rowRate (x : (ℕ × ℚ × ℚ) × (List Bool × List Bool)) : ℚ :=
  if x.1.1 < degree x.2 then x.1.2.1*(1+x.1.2.2) else x.1.2.1

def rawU (x : Raw) : List ℚ :=
  x.2.flatMap fun row =>
    let p := rowRate (x.1.1,(x.1.2,row))
    p :: x.1.2.map (fun _ => p)

@[fun_prop] theorem rawB_poly : Poly rawB := by unfold rawB; apply Poly.list_map <;> fun_prop
@[fun_prop] theorem degree_poly : Poly degree := by
  unfold degree
  apply Poly.comp Poly.list_length
  apply Poly.list_filter <;> fun_prop
@[fun_prop] theorem rowRate_poly : Poly rowRate := by unfold rowRate; fun_prop
@[fun_prop] theorem rawU_poly : Poly rawU := by
  unfold rawU
  apply Poly.list_flatMap
  · have hh : Poly (fun y : Raw × List Bool =>
      y.1.1.2.map fun _ => rowRate (y.1.1.1,(y.1.1.2,y.2))) := by apply Poly.list_map <;> fun_prop
    fun_prop
  · fun_prop

private theorem length_filter {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length = (xs.map (fun x => if p x then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih,Nat.add_comm]

theorem degree_eq (x : Input) (h : Fin (x.m*x.Δ)) :
    degree (x.raw.1.2,List.ofFn fun i => decide ((slot x.m x.Δ i,slot x.m x.Δ h) ∈ x.G)) =
      (outgoing x.A x.G (slot x.m x.Δ h)).card := by
  let e := slot x.m x.Δ
  let S := outgoing x.A x.G (e h)
  have hc : S.card = ∑ z, if z ∈ S then 1 else 0 := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  calc
    _ = ∑ i, if e i ∈ S then 1 else 0 := by
      simp only [degree,Input.raw,Gaussian.ListOperation.zip_ofFn,length_filter,List.map_ofFn,
        Function.comp_def,List.sum_ofFn,Bool.and_eq_true,decide_eq_true_eq,S,outgoing,mem_filter,e]
    _ = ∑ z, if z ∈ S then 1 else 0 := e.sum_comp (fun z => if z ∈ S then (1:ℕ) else 0)
    _ = _ := hc.symm

theorem rawB_eq (x : Input) : rawB x.raw = List.ofFn x.bal.input.p := by
  simp only [rawB,Input.raw,List.map_ofFn,Function.comp_def]
  rfl

theorem ofFn_prod {m n : ℕ} {α : Type*} (f : Fin m → Fin n → α) :
    (List.ofFn fun i => List.ofFn fun j => f i j).flatten =
      List.ofFn (fun k : Fin (m*n) => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
  have inv (i : Fin m) (j : Fin n) (h : i.val*n+j.val < m*n) :
      finProdFinEquiv.symm (⟨i.val*n+j.val,h⟩ : Fin (m*n)) = (i,j) := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    change i.val*n+j.val=j.val+n*i.val
    ring
  rw [List.ofFn_mul (fun k : Fin (m*n) => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)]
  simp only [inv]

theorem rawU_eq (x : Input) : rawU x.raw = List.ofFn x.unbal.input.p := by
  let e := slot x.m x.Δ
  let w (h : Fin (x.m*x.Δ)) := if x.Δ < (outgoing x.A x.G (e h)).card then x.p*(1+x.φ) else x.p
  have hr (h : Fin (x.m*x.Δ)) :
      rowRate (x.raw.1.1,(x.raw.1.2,List.ofFn fun i => decide ((e i,e h) ∈ x.G))) = w h := by
    unfold rowRate
    rw [degree_eq]
    rfl
  change rawU x.raw = List.ofFn (fun i : Fin ((x.m*x.Δ)*(x.m*x.Δ+1)) => w (finProdFinEquiv.symm i).1)
  rw [← ofFn_prod (fun h (_ : Fin (x.m*x.Δ+1)) => w h)]
  change ((List.ofFn fun h => List.ofFn fun i => decide ((e i,e h) ∈ x.G)).flatMap _) = _
  rw [List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext h
  change rowRate _ :: x.raw.1.2.map (fun _ => rowRate _) = _
  rw [hr]
  simp only [Input.raw,List.map_ofFn,Function.comp_def,List.ofFn_const,List.replicate_succ]

#print axioms degree_eq
#print axioms rawB_poly
#print axioms rawU_poly
#print axioms rawU_eq
end KMeansPhysicalCopies.FullBranches
