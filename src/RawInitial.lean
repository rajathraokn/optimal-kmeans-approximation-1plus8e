import RawObjective

namespace KMeansStarPlan
open KMeansLinkedGrid KMeansStageA KMeansChordObjective KMeansBundleClosing
open scoped BigOperators
variable {ι κ : Type*} [LinearOrder ι]

omit [LinearOrder ι] in
theorem term_sum (box y : Point ι) (b : Quadratic ι) (ts : List (Term ι)) :
    (aggregate box b ts).eval y=b.eval y+(ts.map (fun t =>
      t.weight*(square box t.coeff t.shift t.indices).eval y)).sum := by
  induction ts with
  | nil => simp [aggregate]
  | cons t ts ih => simp only [aggregate,eval_plus,eval_scale,ih,List.map_cons,List.sum_cons]; ring

omit [LinearOrder ι] in
theorem starting_linear (J : RawObjective ι κ) (β q : Point ι)
    (each : ∀ i p,p*(⌊q i⌋₊:ℚ)+(p/β i)*start β q i=p*q i) :
    (markedBase (J.offset q) (J.slopes β)).eval (start β q)=J.fixed+
      (J.linear.map (fun t => t.item.2*q t.item.1)).sum := by
  simp only [markedBase,Quadratic.eval,RawObjective.offset,RawObjective.slopes,List.map_map,Function.comp_def,
    List.map_nil,List.sum_nil,add_zero]
  have sum (l : List (Marked κ (ι × ℚ))) :
      (l.map (fun t => t.item.2*(⌊q t.item.1⌋₊:ℚ))).sum+
        (l.map (fun t => (t.item.2/β t.item.1)*start β q t.item.1)).sum =
        (l.map (fun t => t.item.2*q t.item.1)).sum := by
    induction l with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons]
      linarith only [ih,each t.item.1 t.item.2]
  rw [add_assoc,sum]

/-- Every diagonal uncertainty is charged exactly to its own term.
There is no independence assumption on different clients' supports. -/
theorem RawObjective.initial_bound (J : RawObjective ι κ) (β q : Point ι)
    (linear : ∀ i p,p*(⌊q i⌋₊:ℚ)+(p/β i)*start β q i=p*q i)
    (each : ∀ t ∈ J.squares,
      let a := statistic t.support β q t.g t.center t.weight
      t.weight*(square (width β q) a.coeff a.shift a.indices).eval (start β q) ≤
        t.weight*(t.g*(∑ i ∈ t.support,q i)-t.center)^2+t.weight*(t.g^2*(∑ i ∈ t.support,q i))) :
    (aggregate (width β q) (markedBase (J.offset q) (J.slopes β)) ((J.terms β q).map Marked.item)).eval (start β q)≤
      J.charge (fun _ => q)+J.noise q := by
  let val := fun t : MassTerm ι κ =>
    let a := statistic t.support β q t.g t.center t.weight
    t.weight*(square (width β q) a.coeff a.shift a.indices).eval (start β q)
  let realCost := fun t : MassTerm ι κ => t.weight*(t.g*(∑ i ∈ t.support,q i)-t.center)^2
  let diag := fun t : MassTerm ι κ => t.weight*(t.g^2*(∑ i ∈ t.support,q i))
  have total (l : List (MassTerm ι κ)) (h : ∀ t ∈ l,val t≤realCost t+diag t) :
      (l.map val).sum≤(l.map realCost).sum+(l.map diag).sum := by
    induction l with
    | nil => simp
    | cons t ts ih =>
      have head := h t (by simp)
      have rest := ih (fun i hi => h i (by simp [hi]))
      simp only [List.map_cons,List.sum_cons]
      linarith only [head,rest]
  have bound := total J.squares each
  rw [term_sum,starting_linear J β q linear]
  simp only [RawObjective.terms,List.map_map,Function.comp_def,RawObjective.charge,RawObjective.noise]
  change _+(J.squares.map val).sum≤_+(J.squares.map realCost).sum+(J.squares.map diag).sum
  linarith only [bound]

#print axioms RawObjective.initial_bound
end KMeansStarPlan
