import CountStatistics

namespace KMeansStarPlan
open KMeansLinkedGrid KMeansStageA KMeansChordObjective KMeansSignedGrid
open scoped BigOperators
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

/-- A marked squared mass term w(g ∑ X_e − v)² in unnormalized counts. -/
structure MassTerm (ι κ : Type*) where
  mark : Option κ
  support : Finset ι
  g : ℚ
  center : ℚ
  weight : ℚ

structure RawObjective (ι κ : Type*) where
  fixed : ℚ
  linear : List (Marked κ (ι × ℚ))
  squares : List (MassTerm ι κ)

def RawObjective.charge (J : RawObjective ι κ) (x : Option κ → Point ι) :=
  J.fixed+(J.linear.map (fun t => t.item.2*x t.mark t.item.1)).sum+
    (J.squares.map (fun t => t.weight*(t.g*(∑ i ∈ t.support,x t.mark i)-t.center)^2)).sum

def RawObjective.offset (J : RawObjective ι κ) (q : Point ι) :=
  J.fixed+(J.linear.map (fun t => t.item.2*(⌊q t.item.1⌋₊:ℚ))).sum

def RawObjective.slopes (J : RawObjective ι κ) (β : Point ι) : List (Marked κ (ι × ℚ)) :=
  J.linear.map (fun t => ⟨t.mark,t.item.1,t.item.2/β t.item.1⟩)

def RawObjective.terms (J : RawObjective ι κ) (β q : Point ι) : List (Marked κ (Term ι)) :=
  J.squares.map fun t => ⟨t.mark,statistic t.support β q t.g t.center t.weight⟩

omit [LinearOrder ι] [LinearOrder κ] in
private theorem sum_pair (l : List α) (f g : α → ℚ) :
    (l.map (fun t => f t+g t)).sum=(l.map f).sum+(l.map g).sum := by
  induction l with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring

/-- Translating the raw-count polynomial into a normalized marked
objective preserves the charge of every integral activation table. -/
theorem RawObjective.represented (J : RawObjective ι κ) (D : ι → Finset κ) (β q : Point ι)
    (n : Counts ι κ) (bp : ∀ i,0<β i) :
    markedValue (J.offset q) (J.slopes β) (J.terms β q) (n.coordinate D β q)=
      J.charge (fun m i => (n.observe D m i:ℚ)) := by
  let f := fun t : Marked κ (ι × ℚ) => t.item.2*(⌊q t.item.1⌋₊:ℚ)
  let v := fun t : Marked κ (ι × ℚ) => t.item.2/β t.item.1*n.coordinate D β q t.mark t.item.1
  have point (t : Marked κ (ι × ℚ)) (_ : t ∈ J.linear) :
      f t+v t=t.item.2*(n.observe D t.mark t.item.1:ℚ) := by
    dsimp only [f,v,Counts.coordinate]
    field_simp [(bp t.item.1).ne']
    ring
  have lin := (sum_pair J.linear f v).symm.trans (congrArg List.sum (List.map_congr_left point))
  have sq (t : MassTerm ι κ) (_ : t ∈ J.squares) :
      let a := statistic t.support β q t.g t.center t.weight
      t.weight*(a.shift+affineValue a.coeff (n.coordinate D β q t.mark) a.indices)^2=
        t.weight*(t.g*(∑ i ∈ t.support,(n.observe D t.mark i:ℚ))-t.center)^2 :=
    congrArg (fun z => t.weight*z^2) (observed_statistic n t.support D β q _ _ _ t.mark (fun i _ => bp i))
  simp only [markedValue,RawObjective.terms,RawObjective.offset,RawObjective.slopes,RawObjective.charge,
    List.map_map,Function.comp_def,statistic] at ⊢
  dsimp only [statistic] at sq
  rw [List.map_congr_left sq]
  change ((J.fixed+(J.linear.map f).sum)+(J.linear.map v).sum)+_=_ 
  rw [add_assoc J.fixed,lin]

/-- Maximum diagonal chord error incurred at the initial raw counts.
Each client or penalty term pays its own support mass, even when supports overlap. -/
def RawObjective.noise (J : RawObjective ι κ) (q : Point ι) :=
  (J.squares.map (fun t => t.weight*(t.g^2*(∑ i ∈ t.support,q i)))).sum

#print axioms RawObjective.represented
end KMeansStarPlan
