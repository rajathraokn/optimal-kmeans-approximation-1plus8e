import OpenAIPhysicalRoundInput
import ClaudeStateLayoutBridge

namespace KMeansPhysicalCopies.GraphFromState
open KMeansRounding OAI.MetricKMedian Binary Binary.Automatic

private theorem pair_length {A B : Type} [Coding A] [Coding B] (a : A) (b : B) :
    (enc (a,b)).length = 2*(enc a).length+1+(enc b).length := encodePair_length _ _ _

private theorem word_length (x : List Bool) : (enc x).length = 3*x.length :=
  BooleanLists.length x

/-- A common polynomial bounds the encoded request for every dimension and
copy count. L bounds the dimensions and each individual encoded scalar. -/
theorem PhysicalInput.length_bound (x : PhysicalInput d) (L : ℕ)
    (hm : x.m ≤ L) (hn : x.n ≤ L) (hd : d ≤ L)
    (hdBits : (enc d).length ≤ L)
    (hh : ∀ i j, (enc (x.geom.d i j)).length ≤ L)
    (hg : (enc (1/(d:ℚ))).length ≤ L) (hτ : (enc x.clock.τ).length ≤ L)
    (hp : (enc x.clock.p).length ≤ L) (hφ : (enc x.clock.φ).length ≤ L) :
    (encodeRequest x.request).length ≤ 100*(L+1)^3 := by
  let row (i : Fin x.m) := List.ofFn (x.geom.d i)
  have hr (i : Fin x.m) : (enc (row i)).length ≤ x.m*(2*L+1) := by
    have bound := EncodedList.length_bound enc (row i) L (by intro q h; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h; exact hh i j)
    change (encodeList enc (row i)).length ≤ _
    simpa only [row,List.length_ofFn] using bound
  have hM : (enc (List.ofFn row)).length ≤ x.m*(2*(x.m*(2*L+1))+1) := by
    have bound := EncodedList.length_bound enc (List.ofFn row) (x.m*(2*L+1)) (by intro r h; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h; exact hr i)
    change (encodeList enc (List.ofFn row)).length ≤ _
    simpa only [List.length_ofFn] using bound
  have masklen : (RationalPhysicalKernel.CopyList.view x.st.active).length = x.m*d := by
    simp only [RationalPhysicalKernel.CopyList.view,SparseGraph.ListOperation.setView,List.length_ofFn]
  have wordlen : x.request.val.word.length = (x.n+1)*(x.m*d) := by
    have eq : x.request.val.word = KMeansRuntime.StateWord.stateWord x.st := x.word_eq.trans (KMeansRuntime.StateWord.stateWord_eq_layout x.st).symm
    rw [eq,KMeansRuntime.StateWord.stateWord_length]
  change (enc ((((((1/(d:ℚ),x.clock.τ),d),List.ofFn row),RationalPhysicalKernel.CopyList.view x.st.active),
    (x.clock.p,x.clock.φ),x.request.val.word))).length ≤ _
  simp only [pair_length,word_length,masklen,wordlen]
  calc
    _ ≤ 2*(2*(2*(2*(2*L+1+L)+1+L)+1+L*(2*(L*(2*L+1))+1))+1+3*(L*L))+1+
          (2*(2*L+1+L)+1+3*((L+1)*(L*L))) := by gcongr; exact hM.trans (by gcongr)
    _ ≤ _ := by ring_nf; omega

#print axioms PhysicalInput.length_bound
end KMeansPhysicalCopies.GraphFromState
