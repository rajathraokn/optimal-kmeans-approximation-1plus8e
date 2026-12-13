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

noncomputable section
#print axioms decodeInput_encode
end
end KMeansHistory
