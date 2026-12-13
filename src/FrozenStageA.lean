import StageA

/-! GP.16–17 for the *same* chord objective as the linked Stage A
moves. Target and nominal choices can differ between summands, even for
linear costs with identical numerical coefficients. -/
namespace KMeansFrozenStageA
open KMeansLinkedGrid KMeansChordObjective KMeansSpecialStar
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι] {d : ℕ} [NeZero d]

def amplitude (e : ι) (a : Point ι) (l : List ι) := if e ∈ l then a e else 0
def update (e : ι) (u y : Point ι) (bit : ℚ) : Point ι := fun i => if i=e then u i*bit else y i

theorem affine_update (e : ι) (u a y : Point ι) (bit : ℚ) (l : List ι) (nd : l.Nodup) :
    affineValue a (update e u y bit) l=affineValue a y l+amplitude e a l*(u e*bit-y e) := by
  induction l with
  | nil => simp [affineValue,amplitude]
  | cons i l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    change a i*update e u y bit i+affineValue a (update e u y bit) l =
      a i*y i+affineValue a y l+amplitude e a (i::l)*(u e*bit-y e)
    rw [ih tail]
    by_cases h : i=e
    · subst i
      simp [update,amplitude,fresh]
      ring
    · simp [update,amplitude,h,Ne.symm h]
      ring

theorem one_error (e : ι) (u a y : Point ι) (l : List ι) (nd : l.Nodup)
    (ends : ∀ i ∈ l,i≠e → y i=0 ∨ y i=u i) :
    error u a y l=(amplitude e a l)^2*y e*(u e-y e) := by
  induction l with
  | nil => simp [error,amplitude]
  | cons i l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have recb := ih tail (fun i hi => ends i (List.mem_cons_of_mem _ hi))
    change (a i)^2*y i*(u i-y i)+error u a y l = _
    rw [recb]
    by_cases h : i=e
    · subst i; simp [amplitude,fresh]
    · rcases ends i (by simp) h with h'|h' <;> simp [h',amplitude,h,Ne.symm h]

structure Linear (ι : Type*) (d : ℕ) where
  coordinate : ι
  slope : ℚ
  selector : Choice d

structure Square (ι : Type*) (d : ℕ) where
  term : Term ι
  selector : Choice d

def base (c : ℚ) (linear : List (Linear ι d)) : Quadratic ι :=
  ⟨c,linear.map (fun v => (v.coordinate,v.slope)),[]⟩

def linearAtom (e : ι) (u y : Point ι) (t : Linear ι d) : CostTerm d :=
  if t.coordinate=e then ⟨t.selector,0,t.slope*u e,0⟩ else ⟨t.selector,t.slope*y t.coordinate,0,0⟩

def squareAtom (e : ι) (u y : Point ι) (s : Square ι d) : CostTerm d :=
  let t := s.term
  let a := amplitude e t.coeff t.indices
  let b := t.shift+affineValue t.coeff y t.indices - a*y e
  let m := a*u e
  ⟨s.selector,t.weight*b^2,2*t.weight*b*m,t.weight*m^2⟩

def atoms (e : ι) (u y : Point ι) (linear : List (Linear ι d)) (squares : List (Square ι d)) :=
  linear.map (linearAtom e u y) ++ squares.map (squareAtom e u y)

def realized (e : ι) (u y : Point ι) (ξ c : ℚ) (linear : List (Linear ι d))
    (squares : List (Square ι d)) (h : Bool) (r : Fin d) (k : Bool) :=
  let val := fun mark => update e u y (indicator ξ mark h r k)
  c+(linear.map (fun t => t.slope*val t.selector t.coordinate)).sum+
    (squares.map (fun s => s.term.weight*(s.term.shift+
      affineValue s.term.coeff (val s.selector) s.term.indices)^2)).sum

theorem realized_eq (e : ι) (u y : Point ι) (ξ c : ℚ) (linear : List (Linear ι d))
    (squares : List (Square ι d)) (nd : ∀ t ∈ squares,t.term.indices.Nodup) (h : Bool) (r : Fin d) (k : Bool) :
    realized e u y ξ c linear squares h r k=frozen ξ c (atoms e u y linear squares) h r k := by
  have lin (t : Linear ι d) : t.slope*update e u y (indicator ξ t.selector h r k) t.coordinate =
      atom ξ (linearAtom e u y t) h r k := by
    by_cases eq : t.coordinate=e
    · simp [update,linearAtom,eq,atom]; ring
    · simp [update,linearAtom,eq,atom]
  have sq (s : Square ι d) (hs : s ∈ squares) : s.term.weight*(s.term.shift+
      affineValue s.term.coeff (update e u y (indicator ξ s.selector h r k)) s.term.indices)^2=
      atom ξ (squareAtom e u y s) h r k := by
    rw [affine_update _ _ _ _ _ _ (nd s hs)]
    dsimp [atom,squareAtom]
    ring
  simp only [realized,frozen,atoms,List.map_append,List.map_map,Function.comp_def,List.sum_append]
  rw [List.map_congr_left (fun t _ => lin t),List.map_congr_left sq]
  ring

omit [NeZero d] in
theorem chord_eq (e : ι) (u y : Point ι) (ξ c : ℚ) (linear : List (Linear ι d))
    (squares : List (Square ι d)) (frac : y e=u e*ξ)
    (nd : ∀ s ∈ squares,s.term.indices.Nodup)
    (ends : ∀ s ∈ squares,∀ i ∈ s.term.indices,i≠e → y i=0 ∨ y i=u i) :
    chord ξ c (atoms e u y linear squares)=
      actual (base c linear) (squares.map Square.term) y+variance u (squares.map Square.term) y := by
  let eval := fun (t : CostTerm d) => t.constant+t.linear*ξ+t.quadratic*ξ
  have lin (t : Linear ι d) : eval (linearAtom e u y t)=t.slope*y t.coordinate := by
    by_cases eq : t.coordinate=e
    · simp [eval,linearAtom,eq,frac]; ring
    · simp [eval,linearAtom,eq]
  have sq (s : Square ι d) (hs : s ∈ squares) :
      eval (squareAtom e u y s) =
        s.term.weight*(s.term.shift+affineValue s.term.coeff y s.term.indices)^2+
          s.term.weight*error u s.term.coeff y s.term.indices := by
    rw [one_error e _ _ _ _ (nd s hs) (ends s hs)]
    dsimp only [eval,squareAtom]
    rw [frac]
    ring
  have combine (v : List (Square ι d)) : (v.map (fun s => s.term.weight*(s.term.shift+
      affineValue s.term.coeff y s.term.indices)^2+s.term.weight*error u s.term.coeff y s.term.indices)).sum =
      (v.map (fun s => s.term.weight*(s.term.shift+affineValue s.term.coeff y s.term.indices)^2)).sum+
      (v.map (fun s => s.term.weight*error u s.term.coeff y s.term.indices)).sum := by
    induction v with
    | nil => simp
    | cons t l ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  change c+((atoms e u y linear squares).map eval).sum=_
  simp only [atoms,List.map_append,List.map_map,List.sum_append,Function.comp_def,
    actual,base,Quadratic.eval,List.map_nil,List.sum_nil,add_zero,variance]
  rw [List.map_congr_left (fun t _ => lin t),List.map_congr_left sq,combine]
  ring

/-- An executable choice of special-star activation counts attains the
actual Stage A objective at or below the linked-rounding chord. -/
theorem settle_stage_a (e : ι) (u y : Point ι) (ξ c flag : ℚ) (lo : 0<ξ) (hi : ξ<1) (hf : flag≤1)
    (linear : List (Linear ι d)) (squares : List (Square ι d)) (frac : y e=u e*ξ)
    (nd : ∀ s ∈ squares,s.term.indices.Nodup)
    (ends : ∀ s ∈ squares,∀ i ∈ s.term.indices,i≠e → y i=0 ∨ y i=u i) :
    let z := settle ξ (frozen ξ c (atoms e u y linear squares))
    let W := window d (length ξ d z.1) z.2.1
    realized e u y ξ c linear squares z.1 z.2.1 z.2.2≤(aggregate u (base c linear) (squares.map Square.term)).eval y ∧
    (W.card=⌊(d:ℚ)*ξ⌋₊ ∨ W.card=⌈(d:ℚ)*ξ⌉₊) ∧ flag*(1-ξ)+(d:ℚ)*ξ-W.card < 2 := by
  obtain ⟨cost,size,raw⟩ := settlement ξ c flag lo hi hf (atoms e u y linear squares)
  refine ⟨?_,size,raw⟩
  rw [realized_eq e u y ξ c linear squares nd,eval_aggregate,← chord_eq e u y ξ c linear squares frac nd ends]
  exact cost

#print axioms settle_stage_a
end KMeansFrozenStageA
