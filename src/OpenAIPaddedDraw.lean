import OpenAIRoundProbability

namespace KMeansPhysicalCopies.GraphFromState
open KMeansHistory KMeansRuntime OAI.MetricKMedian Binary Binary.Automatic

abbrev AtCopies (d : ℕ) := {r : Request // r.state.Δ=d}
abbrev encodeRequest {d} (r : AtCopies d) := enc r.val.raw

noncomputable def bitsNeeded (r : Request) (d p q : ℕ) := Nat.log2 (ticketDen (r.law d p q))+1

noncomputable def clippedInput (d p q : ℕ) :
    PolyProgram (encodePair (encodeRequest (d:=d)) id) (encodePair encodeRequest id)
    (fun z : AtCopies d × List Bool => (z.1,z.2.take (bitsNeeded z.1.val d p q))) := by
  let width : PolyProgram encodeRequest Nat.bits (fun r : AtCopies d => bitsNeeded r.val d p q) :=
    (((widthProgram d p q).comp BooleanLists.packProgram).comp Poly.list_length.program).recode
      Subtype.val (fun _ => rfl) (fun r => congrArg Nat.bits (Ticket.bits_length_log2 (ticketDen_pos _)))
  have ht : Poly (fun t : ℕ × List Bool => t.2.take t.1) :=
    Poly.comp Poly.list_take (Poly.pair Poly.snd Poly.fst)
  let cut := ((width.product BooleanLists.packProgram).comp ht.program).comp BooleanLists.unpackProgram
  exact ((PolyProgram.fst encodeRequest id).fanout cut).congr _ (fun _ => rfl)

noncomputable def fixedDraw (d p q : ℕ) :
    PolyProgram (encodePair (encodeRequest (d:=d)) id) id
    (fun z : AtCopies d × List Bool =>
      Sampler.encodeOutcome (z.1.val.pick d p q (z.2.take (bitsNeeded z.1.val d p q)))) :=
  (clippedInput d p q).comp (drawProgram d p q)

private theorem prefix_average (f : List Bool → ℝ) (b W : ℕ) (fits : b ≤ W) :
    (∑ s : Fin W → Bool, f ((List.ofFn s).take b))/(2:ℝ)^W =
      (∑ s : Fin b → Bool, f (List.ofFn s))/(2:ℝ)^b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le fits
  rw [← (Fin.appendEquiv (α:=Bool) b k).sum_comp (fun s => f ((List.ofFn s).take b)),Fintype.sum_prod_type]
  have cut (x : Fin b → Bool) (y : Fin k → Bool) :
      (List.ofFn ((Fin.appendEquiv b k) (x,y))).take b = List.ofFn x := by
    change (List.ofFn (Fin.append x y)).take b = _
    rw [List.ofFn_fin_append]
    simpa only [List.length_ofFn] using (List.take_left (l₁:=List.ofFn x) (l₂:=List.ofFn y))
  simp_rw [cut]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← Finset.mul_sum,pow_add]
  field_simp

noncomputable def budget (d p q : ℕ) : Polynomial ℕ := (widthProgram d p q).sizeBound

theorem fixed_exact (r : AtCopies d) (p q : ℕ) (f : Option (List Bool) → ℝ) (zero : f none=0) :
    let l := r.val.law d p q
    let W := (budget d p q).eval (encodeRequest r).length
    let b := bitsNeeded r.val d p q
    (∑ s : Fin W → Bool, f (r.val.pick d p q ((List.ofFn s).take b)))/(2:ℝ)^W =
      (ticketDen l:ℝ)/(2:ℝ)^b * expect l (fun s => f (some s)) := by
  dsimp only [budget,bitsNeeded,encodeRequest]
  rw [prefix_average (fun bs => f (r.val.pick d p q bs)) _ _ (r.val.width_bound d p q)]
  exact r.val.exact_block d p q f zero

theorem fixed_accepts_half (r : AtCopies d) (p q : ℕ) :
    let W := (budget d p q).eval (encodeRequest r).length
    let b := bitsNeeded r.val d p q
    (1/2:ℝ) ≤ (∑ s : Fin W → Bool, if (r.val.pick d p q ((List.ofFn s).take b)).isSome then (1:ℝ) else 0)/(2:ℝ)^W := by
  dsimp only [budget,bitsNeeded,encodeRequest]
  rw [prefix_average (fun bs => if (r.val.pick d p q bs).isSome then (1:ℝ) else 0) _ _ (r.val.width_bound d p q)]
  exact r.val.accepts_half d p q

#print axioms fixedDraw
#print axioms fixed_exact
#print axioms fixed_accepts_half
end KMeansPhysicalCopies.GraphFromState
