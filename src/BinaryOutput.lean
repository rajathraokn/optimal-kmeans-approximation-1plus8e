import BinaryMetric
import PreparedInput

namespace KMeansHistory
open KMeansPhysicalCopies

def Decoded.distance (D : Decoded) (i j : Fin D.n) : ℚ :=
  (D.matrix[i.val]?.getD [])[j.val]?.getD 0

def Decoded.checked (D : Decoded) : Option MetricInput :=
  if h : 0<D.k ∧ D.k≤D.facilities.card ∧
      (∀ i,D.distance i i=0) ∧ (∀ i j,D.distance i j=D.distance j i) ∧
      (∀ i j k,D.distance i k≤D.distance i j+D.distance j k) ∧
      (∀ i j,D.distance i j=0 → i=j) then
    some ⟨D.n,D.distance,D.clients,D.facilities,D.k,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩
  else none

def decodeInput (bits : List Bool) : Option MetricInput := (decodeTable bits).bind Decoded.checked

theorem decodeInput_encode (I : MetricInput) : decodeInput I.encode=some I := by
  let D : Decoded := ⟨I.n,I.k,I.clients,I.facilities,I.matrix⟩
  have eq : D.distance=I.d := by
    funext i j
    simp [Decoded.distance,D,MetricInput.matrix,List.getElem?_ofFn,i.isLt,j.isLt]
  have ok : 0<D.k ∧ D.k≤D.facilities.card ∧ (∀ i,D.distance i i=0) ∧
      (∀ i j,D.distance i j=D.distance j i) ∧ (∀ i j k,D.distance i k≤D.distance i j+D.distance j k) ∧
      (∀ i j,D.distance i j=0 → i=j) := by
    rw [eq]
    exact ⟨I.positive,I.capacity,I.diagonal,I.symmetry,I.triangle,I.separated⟩
  rw [decodeInput,decodeTable_encode]
  change D.checked=some I
  rw [Decoded.checked,dif_pos ok]
  congr 1
  cases I
  simp_all [D]

/-- Lift an input-level selection procedure to a total function on bit strings. -/
def runOnBits (select : MetricInput → List Bool) (bits : List Bool) : List Bool :=
  ((decodeInput bits).map select).getD []

theorem runOnBits_encode (select : MetricInput → List Bool) (I : MetricInput) :
    runOnBits select I.encode=select I := by simp [runOnBits,decodeInput_encode]

noncomputable section
/-- The mask guarantee on binary words. Its remaining inputs are the restricted
grid construction and the global comparison certificate. -/
theorem binary_prepared_bound (ε : ℝ) (he : 0<ε) (E : FixedAccuracy ε)
    (L : (I : MetricInput) → Finset (Fin I.n) → Type*)
    [∀ I G,LinearOrder (L I G)] [∀ I G,Fintype (L I G)]
    (build : ∀ I : MetricInput,I.GridBuilder E (L I)) (boxes : KMeansKernel.remaining) :
    let f := runOnBits (fun I => I.preparedMask E (L I) (build I))
    ∀ I : MetricInput, let out := f I.encode
      let S := readMask I.n out
      out.length=I.n ∧ S ⊆ I.facilities ∧ S.card=I.k ∧
        ∀ O ⊆ I.facilities,O.card=I.k → (rationalCost I.d I.clients S:ℝ)≤
          (1+8/Real.exp 1+ε)*(rationalCost I.d I.clients O:ℝ) := by
  dsimp only
  intro I
  rw [runOnBits_encode]
  exact I.prepared_output E he (L I) (build I) boxes

#print axioms decodeInput_encode
#print axioms binary_prepared_bound
end
end KMeansHistory
