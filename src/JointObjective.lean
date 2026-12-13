import ClientObjectives

namespace KMeansStarPlan
open KMeansLinkedGrid
open scoped BigOperators

def RawObjective.add (J K : RawObjective ι κ) : RawObjective ι κ :=
  ⟨J.fixed+K.fixed,J.linear++K.linear,J.squares++K.squares⟩

def RawObjective.scale (w : ℚ) (J : RawObjective ι κ) : RawObjective ι κ :=
  ⟨w*J.fixed,J.linear.map (fun t => ⟨t.mark,t.item.1,w*t.item.2⟩),
    J.squares.map (fun t => {t with weight:=w*t.weight})⟩

def RawObjective.sum : List (RawObjective ι κ) → RawObjective ι κ
  | [] => ⟨0,[],[]⟩
  | J::rest => J.add (RawObjective.sum rest)

theorem RawObjective.charge_add (J K : RawObjective ι κ) (x : Option κ → Point ι) :
    (J.add K).charge x=J.charge x+K.charge x := by
  simp [RawObjective.add,RawObjective.charge]; ring

theorem RawObjective.noise_add (J K : RawObjective ι κ) (q : Point ι) :
    (J.add K).noise q=J.noise q+K.noise q := by simp [RawObjective.add,RawObjective.noise]

private theorem distribute (l : List α) (w : ℚ) (f : α → ℚ) :
    (l.map (fun t => w*f t)).sum=w*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

theorem RawObjective.charge_scale (w : ℚ) (J : RawObjective ι κ) (x : Option κ → Point ι) :
    (J.scale w).charge x=w*J.charge x := by
  simp only [RawObjective.scale,RawObjective.charge,List.map_map,Function.comp_def,mul_assoc,distribute,mul_add]

theorem RawObjective.noise_scale (w : ℚ) (J : RawObjective ι κ) (q : Point ι) :
    (J.scale w).noise q=w*J.noise q := by
  simp only [RawObjective.scale,RawObjective.noise,List.map_map,Function.comp_def,mul_assoc,distribute]

theorem RawObjective.charge_sum (l : List (RawObjective ι κ)) (x : Option κ → Point ι) :
    (RawObjective.sum l).charge x=(l.map (·.charge x)).sum := by
  induction l with
  | nil => simp [RawObjective.sum,RawObjective.charge]
  | cons a xs ih => simp only [RawObjective.sum,charge_add,List.map_cons,List.sum_cons,ih]

theorem RawObjective.noise_sum (l : List (RawObjective ι κ)) (q : Point ι) :
    (RawObjective.sum l).noise q=(l.map (·.noise q)).sum := by
  induction l with
  | nil => rfl
  | cons a xs ih => simp only [RawObjective.sum,noise_add,List.map_cons,List.sum_cons,ih]

/-- GP.14, including the zero-deficit branch, as a single polynomial on
the actual nominal and target counts. -/
def jointObjective [LinearOrder X] (C : Finset X) (client : X → RawObjective ι κ) (pen : RawObjective ι κ)
    (Ω γ total : ℚ) :=
  ((RawObjective.sum ((C.sort (· ≤ ·)).map client)).scale (1/Ω)).add (pen.scale (if total=0 then 0 else 4/(γ*total)))

theorem joint_value [LinearOrder X] (C : Finset X) (client : X → RawObjective ι κ) (pen : RawObjective ι κ)
    (Ω γ total : ℚ) (x : Option κ → Point ι) :
    (jointObjective C client pen Ω γ total).charge x =
      (∑ j ∈ C,(client j).charge x)/Ω+(if total=0 then 0 else 4/(γ*total))*pen.charge x := by
  simp only [jointObjective,RawObjective.charge_add,RawObjective.charge_scale,RawObjective.charge_sum,
    List.map_map,Function.comp_def,sorted_sum]; ring

/-- If every client's initial charge plus its diagonal correction
fits its floored LP budget, summing cannot increase the fractional loss. -/
theorem joint_start [LinearOrder X] (C : Finset X) (client : X → RawObjective ι κ) (pen : RawObjective ι κ)
    (Ω γ total h : ℚ) (q : Point ι) (V : X → ℚ) (norm : Ω=∑ j ∈ C,V j) (op : 0<Ω)
    (each : ∀ j ∈ C,(client j).charge (fun _ => q)+(client j).noise q≤(1+h/4)*V j)
    (bound : (if total=0 then 0 else 4/(γ*total))*(pen.charge (fun _ => q)+pen.noise q)≤h/4) :
    let J := jointObjective C client pen Ω γ total
    J.charge (fun _ => q)+J.noise q≤1+h/2 := by
  let k := if total=0 then 0 else 4/(γ*total)
  have cost := Finset.sum_le_sum each
  rw [← Finset.mul_sum,← norm] at cost
  have cmp := div_le_div_of_nonneg_right cost op.le
  rw [mul_div_cancel_right₀ _ op.ne',Finset.sum_add_distrib,add_div] at cmp
  dsimp only
  rw [joint_value]
  simp only [jointObjective,RawObjective.noise_add,RawObjective.noise_scale,RawObjective.noise_sum,
    List.map_map,Function.comp_def,sorted_sum]
  change _+k*pen.charge _+((1/Ω)*_+k*pen.noise q)≤_
  change k*(pen.charge (fun _ => q)+pen.noise q)≤h/4 at bound
  rw [mul_add] at bound
  linarith only [cmp,bound,show (1/Ω)*(∑ j ∈ C,(client j).noise q)=(∑ j ∈ C,(client j).noise q)/Ω by ring]

#print axioms joint_start
end KMeansStarPlan
