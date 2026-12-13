import OpenAIBinaryWordReader
import OpenAIGridStarTables

namespace KMeansLP.GridEncoding
open KMeansHistory KMeansLP.GridGeometry
open OAI.MetricKMedian Binary Binary.Automatic Preparation
open OAI.MetricKMedianRecovery.BitMachine KMeansPhysicalCopies.MachineInterop
noncomputable section

namespace RepWord
open RationalRepresentatives.Program

/-- Fill missing entries with zero and trim excess entries to the mask size. -/
def ofLists (n : ℕ) (vs : List ℚ) (ds : List (List ℚ)) (M : ℚ) (bs : List Bool) : Input :=
  ⟨n,fun i => vs[i.val]?.getD 0,
    fun i j => (ds[i.val]?.getD [])[j.val]?.getD 0,M,
    Finset.univ.filter (fun i : Fin n => bs[i.val]?.getD false = true)⟩

def restore (v : RationalRepresentatives.Program.Raw) : Input := ofLists v.2.length v.1.1 v.1.2.1 v.1.2.2 v.2


def square (v : RationalRepresentatives.Program.Raw) : RationalRepresentatives.Program.Raw :=
  let ids := List.range v.2.length
  ((ids.map (fun i => v.1.1[i]?.getD 0),
    ids.map (fun i => ids.map (fun j => (v.1.2.1[i]?.getD [])[j]?.getD 0)),v.1.2.2),v.2)

@[fun_prop] theorem square_poly : Poly square := by
  have ids : Poly (fun v : RationalRepresentatives.Program.Raw => List.range v.2.length) :=
    Poly.comp Poly.list_indices (g := fun v : RationalRepresentatives.Program.Raw => v.2) (by fun_prop)
  have vs : Poly (fun v : RationalRepresentatives.Program.Raw => (List.range v.2.length).map (fun i => v.1.1[i]?.getD 0)) := by
    apply Poly.list_map <;> first | exact ids | fun_prop
  have ds : Poly (fun v : RationalRepresentatives.Program.Raw => (List.range v.2.length).map (fun i =>
      (List.range v.2.length).map (fun j => (v.1.2.1[i]?.getD [])[j]?.getD 0))) := by
    apply Poly.list_map
    · apply Poly.list_map
      · fun_prop
      · exact Poly.comp ids (g := fun z : RationalRepresentatives.Program.Raw × ℕ => z.1) (by fun_prop)
    · exact ids
  exact Poly.pair (Poly.pair vs (Poly.pair ds (by fun_prop))) (by fun_prop)

private theorem reg (n : ℕ) {α : Type} (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem <;> simp

theorem square_eq (v : RationalRepresentatives.Program.Raw) : square v = (restore v).raw := by
  simp only [square,Input.raw,restore,ofLists,reg]
  refine Prod.ext ?_ ?_
  · rfl
  change v.2 = SparseGraph.ListOperation.setView _
  apply List.ext_getElem
  · simp [SparseGraph.ListOperation.setView]
  · intro j h1 h2
    simp [SparseGraph.ListOperation.setView]

theorem restore_exact (x : Input) : restore x.raw = x := by
  rcases x with ⟨n,R,d,M,S⟩
  change ofLists (SparseGraph.ListOperation.setView S).length (List.ofFn R)
    (List.ofFn (fun i => List.ofFn (d i))) M (SparseGraph.ListOperation.setView S) = _
  have hn : (SparseGraph.ListOperation.setView S).length = n := List.length_ofFn
  rw [hn]
  have hr (i : Fin n) : (List.ofFn R)[i.val]?.getD 0 = R i := by simp
  have hd (i j : Fin n) : ((List.ofFn fun a => List.ofFn (d a))[i.val]?.getD [])[j.val]?.getD 0 = d i j := by simp
  have hu : Finset.univ.filter (fun i : Fin n => (SparseGraph.ListOperation.setView S)[i.val]?.getD false = true) = S := by
    ext i; simp [SparseGraph.ListOperation.setView]
  simp only [ofLists,hr,hd,hu]

def restoreProgram : PolyProgram enc Input.encode restore :=
  square_poly.program.recode id (fun _ => rfl) (fun v => congrArg enc (square_eq v))

def choose (v : RationalRepresentatives.Program.Raw) :=
  let x := restore v
  SparseGraph.ListOperation.setView (RationalRepresentatives.select x.d x.R x.M x.n x.U)

@[fun_prop] theorem choose_poly : Poly choose := ⟨restoreProgram.comp RationalRepresentatives.Program.program⟩
end RepWord

def geometryOf (M : ℚ) (v : GridEncoding.Raw) : GeometryData := (v,RepWord.choose (repRaw M v))
@[fun_prop] theorem geometryOf_poly (M : ℚ) : Poly (geometryOf M) :=
  Poly.pair (by fun_prop) (Poly.comp RepWord.choose_poly (repRaw_poly M))

theorem geometryOf_exact (x : Instance) (h M : ℚ) : geometryOf M (x.view h) = encodedGeometry x h M := by
  unfold geometryOf
  rw [repRaw_exact]
  unfold RepWord.choose
  rw [RepWord.restore_exact]
  rfl

def starContext (h M δ γ : ℚ) (w : List Bool) :=
  enc (starTables δ γ (geometryOf M (WordReader.read (α:=GridEncoding.Raw) (gridInput h w))))

def prepareWordProgram {β : Type} [Coding β] (h : ℚ) (f : GridEncoding.Raw → β)
    (pf : Binary.PolyProgram enc enc f) :
    PolyComputes (fun w => enc (f (WordReader.read (α:=GridEncoding.Raw) (gridInput h w)))) := by
  let next := totalProgram (α:=GridEncoding.Raw) (β:=β) (f:=f) pf
  exact PolyComputes.comp (f:=gridInput h) (g:=fun u => enc (f (WordReader.read u))) (gridInputMachine h) next

theorem starsPolynomial (δ γ : ℚ) : Poly (starTables δ γ) :=
  Poly.pair (directRows_poly δ) (Poly.pair (pairRows_poly δ) (extraRows_poly δ γ))

def starsFromRaw (M δ γ : ℚ) : GridEncoding.Raw → StarTables := fun v => starTables δ γ (geometryOf M v)

def starsFromRawProgram (M δ γ : ℚ) : Binary.PolyProgram enc enc (starsFromRaw M δ γ) :=
  (Poly.comp (starsPolynomial δ γ) (geometryOf_poly M)).program

def starContextMachine (h M δ γ : ℚ) : PolyComputes (starContext h M δ γ) :=
  prepareWordProgram h (starsFromRaw M δ γ) (starsFromRawProgram M δ γ)

theorem starContext_exact (x : Instance) (h M δ γ : ℚ) : starContext h M δ γ x.query =
    enc (starTables δ γ (encodedGeometry x h M)) := by
  have eq : x.query = x.word := (word_queryCode x).symm
  rw [starContext,eq,gridInput_exact,WordReader.read_enc,geometryOf_exact]

#print axioms starContextMachine
#print axioms starContext_exact
end
end KMeansLP.GridEncoding
