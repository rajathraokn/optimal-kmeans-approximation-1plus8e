import PivotPhysical

namespace KMeansPhysicalCopies
open KMeansRounding
open private KMeansPhysicalCopies.recipients KMeansPhysicalCopies.recipients_eq
  KMeansPhysicalCopies.balancedSet KMeansPhysicalCopies.balancedSet_eq
  KMeansPhysicalCopies.unbalancedSet KMeansPhysicalCopies.unbalancedSet_eq from PivotTransition
variable {F : Type*} {Δ : ℕ} [DecidableEq F] [LinearOrder (Copy F Δ)] [LinearOrder (Action F Δ)]

private def bigSources (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) :=
  A.filter fun h => B*(Δ:ℚ) < (KMeansPhysicalCopies.recipients A G h).card

omit [DecidableEq F] [LinearOrder (Action F Δ)] in
private theorem big_eq (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) : bigSources A G B = heavy A G B := by
  ext h
  simp [bigSources,heavy,KMeansPhysicalCopies.recipients_eq]

private def selected (A : Finset (Copy F Δ)) (G : Graph F Δ) (raw : Finset (Copy F Δ)) :=
  let Z := KMeansPhysicalCopies.balancedSet A G
  let out := KMeansPhysicalCopies.recipients A G
  Z.filter fun h => h ∈ raw ∧ Disjoint raw ((Z.erase h).filter fun j => ¬ Disjoint (out h) (out j))

omit [LinearOrder (Action F Δ)] in
private theorem selected_eq (A : Finset (Copy F Δ)) (G : Graph F Δ) (raw : Finset (Copy F Δ)) :
    selected A G raw = balanceSelect A G raw := by
  ext h
  simp only [selected,balanceSelect,Finset.mem_filter]
  simp [clean,conflicts,Finset.disjoint_left,KMeansPhysicalCopies.balancedSet_eq,KMeansPhysicalCopies.recipients_eq]

private def targets (A : Finset (Copy F Δ)) (G : Graph F Δ) (e : Action F Δ) :=
  match e.2 with
  | none => KMeansPhysicalCopies.recipients A G e.1
  | some i => (KMeansPhysicalCopies.recipients A G e.1) ∩ {i}

omit [LinearOrder (Action F Δ)] in
private theorem targets_eq (A : Finset (Copy F Δ)) (G : Graph F Δ) (e : Action F Δ) :
    targets A G e = chunk A G e := by
  cases h : e.2 with
  | none => simp [targets,chunk,h,KMeansPhysicalCopies.recipients_eq]
  | some i => ext x; simp [targets,chunk,h,KMeansPhysicalCopies.recipients_eq]

/-- The erased copies and the sites receiving a fresh set of slots. -/
def effects (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) :
    Sample F Δ → Finset (Copy F Δ) × Finset F
  | .inl raw =>
    let sel := selected A G raw
    (sel.biUnion (KMeansPhysicalCopies.recipients A G),(bigSources A G B ∪ sel).image Prod.fst)
  | .inr raw =>
    let sel := raw ∩ KMeansPhysicalCopies.unbalancedSet A G B
    (sel.biUnion (targets A G),(bigSources A G B).image Prod.fst ∪ sel.image (fun e => e.1.1))

omit [LinearOrder (Action F Δ)] in
theorem effects_eq (A : Finset (Copy F Δ)) (G : Graph F Δ) (B : ℚ) (w : Sample F Δ) :
    effects A G B w = (erasedAt A G B w,resetAt A G B w) := by
  cases w with
  | inl raw =>
    apply Prod.ext <;> ext x <;>
      simp [effects,erasedAt,resetAt,eraseBalanced,resetBalanced,selected_eq,big_eq,KMeansPhysicalCopies.recipients_eq]
  | inr raw =>
    apply Prod.ext <;> ext x <;>
      simp [effects,erasedAt,resetAt,eraseUnbalanced,resetUnbalanced,targets_eq,big_eq,KMeansPhysicalCopies.unbalancedSet_eq]

def refill (A erased : Finset (Copy F Δ)) (sites : Finset F) :=
  (A \ erased) ∪ sites.biUnion (fun f => {f} ×ˢ (Finset.univ : Finset (Fin Δ)))

def keep (orig erased : Finset (Copy F Δ)) (sites : Finset F) :=
  (orig \ erased).filter fun i => i.1 ∉ sites

omit [LinearOrder (Copy F Δ)] [LinearOrder (Action F Δ)] in
theorem refill_eq (A erased : Finset (Copy F Δ)) (sites : Finset F) :
    refill A erased sites = nextActive A erased sites := by
  ext i
  simp [refill,nextActive,slots]

omit [LinearOrder (Copy F Δ)] [LinearOrder (Action F Δ)] in
theorem keep_eq (orig erased : Finset (Copy F Δ)) (sites : Finset F) :
    keep orig erased sites = oldSurvivors orig erased sites := by
  ext i
  simp [keep,oldSurvivors]

end KMeansPhysicalCopies
