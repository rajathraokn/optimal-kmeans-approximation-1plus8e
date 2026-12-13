import ClaudeTicketMachine
import ClaudeSamplerMachine

/-!
# The ticket table handed to the fair-bit sampler

OpenAI's pinned Lean 4.34.1. This file joins the ticket track (`ClaudeTicketMachine`) and the
sampler track (`ClaudeSamplerMachine`).

* `rowsWord_eq_tableWord`: both tracks write a ticket table as the same word.
* `ticketBlock_computes`, `ticketBlock_pack`, `ticketBlock_runs`: the ticket machine
  builds the table from the weight stream of the encoded atoms, and OpenAI's inverse-CDF search
  (`blockRun`) draws one block of fair bits from it. The output is the encoded row that `pick`
  selects, within the composed time polynomial at a length fixed by the size of the atoms
  (`AtomsFit`) and the block length.
* `ticketRetry_computes`, `ticketRetry_pack`, `ticketRetry_runs`: the same with
  retries over a list of blocks (`retryRun`); the first in-range block decides.
* `weightsTable_computes`, `weightsTable_hyps`: a polynomial-time generator of the weight stream
  followed by the ticket machine is a table machine in the sense of the hypotheses of the sampler's
  paths and of `samplerRun_frame`, with rows `ticketTableOf (atomsOf g t v)`, when the atoms keep
  the invariant (`hclosed`). The sampler's table machine therefore reduces to a machine that writes
  the weight stream. Its equation is required at every round `t`, while the path folds only `R g`
  rows per attempt, so `atomsOf` is chosen to be the coded round law for `t < R g` and a fixed step
  (the identity atom `[(1, v)]`) for later rounds.
* `samplerRun_frame_ticket`, `samplerTicket_computes`, `samplerTicket_time_of`,
  `samplerTicketMachine`: the whole sampler machine `samplerRun` with the ticket machine as its
  table machine. Its output on `frameWord e ++ bits` is the collected answer word with rows
  `ticketTableOf (atomsOf g t v)`, from the equations of the other components and of a
  weight-stream generator `genM`, within one time polynomial at `2 |e| + 1 + |bits|`.
-/

namespace KMeansRuntime.Compose
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open KMeansRuntime

/-- Composition with the composite written as a lambda, so that machine types stay beta-normal. -/
private noncomputable def ap {f g : List Bool → List Bool} (hg : PolyComputes g)
    (hf : PolyComputes f) : PolyComputes (fun x => g (f x)) :=
  hf.comp hg

/-- The ticket track's table word is the sampler track's table word. -/
theorem rowsWord_eq_tableWord (rows : List (ℕ × List Bool)) :
    Ticket.rowsWord rows = Sampler.tableWord rows := rfl

/-! ## One block drawn from the built table -/

/-- The machine that reads `pairBits (weight stream, block)`, builds the ticket table and draws
one block from it: `Ticket.withTableWord Sampler.blockRun`. -/
noncomputable abbrev ticketBlock_computes : PolyComputes (Ticket.withTableWord Sampler.blockRun) :=
  Ticket.withTableWord_computes Sampler.blockRun_computes

/-- **One block from the weights.** The composed machine returns the encoded outcome of the row of
the ticket table of the atoms that `pick` selects on the number of the block. -/
theorem ticketBlock_pack (atoms : List (ℚ × List Bool)) (t : List Bool) :
    Ticket.withTableWord Sampler.blockRun (pairBits (Ticket.weightStreamWord atoms, t)) =
      Sampler.encodeOutcome (Sampler.pick (Ticket.ticketTableOf atoms) (Sampler.fairValue t)) := by
  rw [Ticket.withTableWord_pair, rowsWord_eq_tableWord, Sampler.blockRun_pack]

/-- **Time of one block.** For atoms with at most `S` rows, numerators and denominators below
`2 ^ B` and outcome words of at most `L` bits, the composed machine halts with the output of
`ticketBlock_pack` within its time polynomial at `2 (S (8 B + 2 L + 8) + 1) + 1 + |t|`. -/
noncomputable def ticketBlock_runs {S B L : ℕ} {atoms : List (ℚ × List Bool)}
    (h : Ticket.AtomsFit S B L atoms) (t : List Bool) :
    Turing.TM2OutputsInTime ticketBlock_computes.program.machine
      (pairBits (Ticket.weightStreamWord atoms, t))
      (some (Sampler.encodeOutcome
        (Sampler.pick (Ticket.ticketTableOf atoms) (Sampler.fairValue t))))
      (ticketBlock_computes.time.eval (2 * (S * (8 * B + 2 * L + 8) + 1) + 1 + t.length)) := by
  have run := Ticket.withTableWord_runs Sampler.blockRun_computes h t
  rw [rowsWord_eq_tableWord, Sampler.blockRun_pack] at run
  exact run

/-! ## Retries over a list of blocks -/

/-- The machine that reads `pairBits (weight stream, encoded list of blocks)`, builds the ticket
table and retries block by block: `Ticket.withTableWord Sampler.retryRun`. -/
noncomputable abbrev ticketRetry_computes : PolyComputes (Ticket.withTableWord Sampler.retryRun) :=
  Ticket.withTableWord_computes Sampler.retryRun_computes

/-- **Retries from the weights.** The composed machine returns the encoded outcome of the first
block whose number is in range, or the empty word when no block is. -/
theorem ticketRetry_pack (atoms : List (ℚ × List Bool)) (ts : List (List Bool)) :
    Ticket.withTableWord Sampler.retryRun (pairBits (Ticket.weightStreamWord atoms, WordList.encode ts)) =
      Sampler.encodeOutcome (Sampler.retryBlocks (Ticket.ticketTableOf atoms) ts) := by
  rw [Ticket.withTableWord_pair, rowsWord_eq_tableWord, Sampler.retryRun_pack]

noncomputable def ticketRetry_runs {S B L : ℕ} {atoms : List (ℚ × List Bool)}
    (h : Ticket.AtomsFit S B L atoms) (ts : List (List Bool)) :
    Turing.TM2OutputsInTime ticketRetry_computes.program.machine
      (pairBits (Ticket.weightStreamWord atoms, WordList.encode ts))
      (some (Sampler.encodeOutcome (Sampler.retryBlocks (Ticket.ticketTableOf atoms) ts)))
      (ticketRetry_computes.time.eval
        (2 * (S * (8 * B + 2 * L + 8) + 1) + 1 + (WordList.encode ts).length)) := by
  have run := Ticket.withTableWord_runs Sampler.retryRun_computes h (WordList.encode ts)
  rw [rowsWord_eq_tableWord, Sampler.retryRun_pack] at run
  exact run

/-! ## The ticket machine as the sampler's table machine -/

/-- A generator of the weight stream followed by the ticket machine. -/
noncomputable def weightsTable_computes {gen : List Bool → List Bool} (hgen : PolyComputes gen) :
    PolyComputes (fun x => Ticket.weightsTableWord (gen x)) :=
  ap Ticket.weightsTableWord_computes hgen

/-- Every row of the ticket table of a list of atoms carries the outcome word of an atom. -/
theorem mem_ticketTableOf {atoms : List (ℚ × List Bool)} {p : ℕ × List Bool}
    (hp : p ∈ Ticket.ticketTableOf atoms) : ∃ a ∈ atoms, a.2 = p.2 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  exact ⟨a, ha, rfl⟩

/-- **The table hypotheses of the sampler from a weight-stream generator.** Suppose that, for a
query word `g`, the generator `gen` writes from `pairBits (c g, pairBits (t.bits, v))` the weight
stream of the atoms `atomsOf g t v` on every word `v` of the invariant `valid g`, and that these
atoms carry words of the invariant. Then, with rows `ticketTableOf (atomsOf g t v)`, the generator
followed by the ticket machine satisfies the two table hypotheses of `samplerRun_frame` (and of
the sampler's path machines): rows keep the invariant, and the machine writes the table word. -/
theorem weightsTable_hyps {gen c : List Bool → List Bool} {valid : List Bool → List Bool → Prop}
    {atomsOf : List Bool → ℕ → List Bool → List (ℚ × List Bool)} {g : List Bool}
    (hgen : ∀ t v, valid g v →
      gen (pairBits (c g, pairBits (t.bits, v))) = Ticket.weightStreamWord (atomsOf g t v))
    (hclosed : ∀ t v, valid g v → ∀ a ∈ atomsOf g t v, valid g a.2) :
    (∀ t v, valid g v → ∀ p ∈ Ticket.ticketTableOf (atomsOf g t v), valid g p.2) ∧
      (∀ t v, valid g v →
        Ticket.weightsTableWord (gen (pairBits (c g, pairBits (t.bits, v)))) =
          Sampler.tableWord (Ticket.ticketTableOf (atomsOf g t v))) := by
  refine ⟨fun t v hv p hp => ?_, fun t v hv => ?_⟩
  · obtain ⟨a, ha, hap⟩ := mem_ticketTableOf hp
    rw [← hap]
    exact hclosed t v hv a ha
  · rw [hgen t v hv, Ticket.weightsTableWord_weightStreamWord, rowsWord_eq_tableWord]

/-! ## The sampler machine with the ticket machine as its table machine -/

/-- **The sampler machine with the ticket machine.** `samplerRun_frame` with the table machine
`fun x => weightsTableWord (genM x)`. The hypotheses on the table machine become hypotheses on a
weight-stream generator `genM`, which must write `weightStreamWord (atomsOf g t v)` on the words
`v` of the invariant `valid g`, with atoms carrying words of the invariant. The rows of round `t`
at state word `v` are `ticketTableOf (atomsOf g t v)`. -/
theorem samplerRun_frame_ticket
    {ctxM gsM shapeM easyM prepM pshapeM genM centersM finM : List Bool → List Bool}
    {hardB passB : List Bool → Bool}
    (e : List Bool) (gs : List (List Bool)) (M : ℕ)
    (hgs : gsM e = WordList.encode gs) (hshape : shapeM e = BinarySeed.shape [gs.length, M])
    (valid : List Bool → List Bool → Prop) (a : List Bool → List Bool)
    (atomsOf : List Bool → ℕ → List Bool → List (ℚ × List Bool)) (c d : List Bool → List Bool)
    (pass : List Bool → List Bool → Bool) (centersOf : List Bool → List Bool → List Bool)
    (B : List Bool → ℕ) (cap : List Bool → List Bool) (R W fuel : List Bool → ℕ)
    (hhard : ∀ g ∈ gs, hardB (pairBits (ctxM e, g)) = true →
      valid g (a g) ∧ (∀ t v, valid g v → ∀ p ∈ atomsOf g t v, valid g p.2) ∧
      (∀ t v, valid g v →
        genM (pairBits (c g, pairBits (t.bits, v))) = Ticket.weightStreamWord (atomsOf g t v)) ∧
      (∀ v, passB (pairBits (d g, v)) = pass g v) ∧
      (∀ v, centersM (pairBits (d g, v)) = centersOf g v) ∧
      (∀ v, valid g v → v.length ≤ B g) ∧ 2 * R g + 1 + B g ≤ (cap g).length ∧
      prepM (pairBits (ctxM e, g)) = pairBits (pairBits (cap g, pairBits (BinarySeed.shape [R g, W g],
        pairBits (pairBits (a g, c g), a g))), d g) ∧
      pshapeM (pairBits (ctxM e, g)) = BinarySeed.shape [fuel g, R g * W g])
    (bits : List Bool) :
    Sampler.samplerRun ctxM gsM shapeM hardB easyM prepM pshapeM
        (fun x => Ticket.weightsTableWord (genM x)) centersM passB finM
        (Sampler.frameWord e ++ bits) =
      ((Sampler.collectWith (Sampler.samplerAnswer (fun g => hardB (pairBits (ctxM e, g)))
          (fun g => easyM (pairBits (ctxM e, g)))
          (fun g t v => Ticket.ticketTableOf (atomsOf g t v)) a pass centersOf R W fuel)
          gs (Sampler.chunkRows M gs.length bits)).map
        (fun xs => finM (WordList.encode (xs.map pairBits)))).getD [] := by
  refine Sampler.samplerRun_frame e gs M hgs hshape valid a
    (fun g t v => Ticket.ticketTableOf (atomsOf g t v)) c d pass centersOf B cap R W fuel
    (fun g hg hh => ?_) bits
  obtain ⟨ha, hclosed, hgen, hpass, hcenters, hB, hcap, hprep, hpshape⟩ := hhard g hg hh
  obtain ⟨hrows, htable⟩ := weightsTable_hyps (gen := genM) (c := c) hgen hclosed
  exact ⟨ha, hrows, htable, hpass, hcenters, hB, hcap, hprep, hpshape⟩

/-- The sampler machine with the ticket machine as its table machine, from polynomial-time
components, the weight-stream generator `genM` among them. -/
noncomputable def samplerTicket_computes
    {ctxM gsM shapeM easyM prepM pshapeM genM centersM finM : List Bool → List Bool}
    {hardB passB : List Bool → Bool}
    (hc : PolyComputes ctxM) (hg : PolyComputes gsM) (hs : PolyComputes shapeM)
    (hh : PolyComputes (fun y => [hardB y])) (he : PolyComputes easyM)
    (hpm : PolyComputes prepM) (hsm : PolyComputes pshapeM) (hgen : PolyComputes genM)
    (hcm : PolyComputes centersM) (hpb : PolyComputes (fun y => [passB y]))
    (hfin : PolyComputes finM) :
    PolyComputes (Sampler.samplerRun ctxM gsM shapeM hardB easyM prepM pshapeM
      (fun x => Ticket.weightsTableWord (genM x)) centersM passB finM) :=
  Sampler.samplerRun_computes hc hg hs hh he hpm hsm (weightsTable_computes hgen) hcm hpb hfin

/-- **Time of the sampler machine with the ticket machine.** Under the hypotheses of
`samplerRun_frame_ticket`, the machine halts with that output within its time polynomial at the
length `2 |e| + 1 + |bits|` of `frameWord e ++ bits`. -/
noncomputable def samplerTicket_time_of
    {ctxM gsM shapeM easyM prepM pshapeM genM centersM finM : List Bool → List Bool}
    {hardB passB : List Bool → Bool}
    (hc : PolyComputes ctxM) (hg : PolyComputes gsM) (hs : PolyComputes shapeM)
    (hh : PolyComputes (fun y => [hardB y])) (he : PolyComputes easyM)
    (hpm : PolyComputes prepM) (hsm : PolyComputes pshapeM) (hgen : PolyComputes genM)
    (hcm : PolyComputes centersM) (hpb : PolyComputes (fun y => [passB y]))
    (hfin : PolyComputes finM)
    (e : List Bool) (gs : List (List Bool)) (M : ℕ)
    (hgs : gsM e = WordList.encode gs) (hshape : shapeM e = BinarySeed.shape [gs.length, M])
    (valid : List Bool → List Bool → Prop) (a : List Bool → List Bool)
    (atomsOf : List Bool → ℕ → List Bool → List (ℚ × List Bool)) (c d : List Bool → List Bool)
    (pass : List Bool → List Bool → Bool) (centersOf : List Bool → List Bool → List Bool)
    (B : List Bool → ℕ) (cap : List Bool → List Bool) (R W fuel : List Bool → ℕ)
    (hhard : ∀ g ∈ gs, hardB (pairBits (ctxM e, g)) = true →
      valid g (a g) ∧ (∀ t v, valid g v → ∀ p ∈ atomsOf g t v, valid g p.2) ∧
      (∀ t v, valid g v →
        genM (pairBits (c g, pairBits (t.bits, v))) = Ticket.weightStreamWord (atomsOf g t v)) ∧
      (∀ v, passB (pairBits (d g, v)) = pass g v) ∧
      (∀ v, centersM (pairBits (d g, v)) = centersOf g v) ∧
      (∀ v, valid g v → v.length ≤ B g) ∧ 2 * R g + 1 + B g ≤ (cap g).length ∧
      prepM (pairBits (ctxM e, g)) = pairBits (pairBits (cap g, pairBits (BinarySeed.shape [R g, W g],
        pairBits (pairBits (a g, c g), a g))), d g) ∧
      pshapeM (pairBits (ctxM e, g)) = BinarySeed.shape [fuel g, R g * W g])
    (bits : List Bool) :
    Turing.TM2OutputsInTime
      (samplerTicket_computes hc hg hs hh he hpm hsm hgen hcm hpb hfin).program.machine
      (Sampler.frameWord e ++ bits)
      (some (((Sampler.collectWith (Sampler.samplerAnswer (fun g => hardB (pairBits (ctxM e, g)))
          (fun g => easyM (pairBits (ctxM e, g)))
          (fun g t v => Ticket.ticketTableOf (atomsOf g t v)) a pass centersOf R W fuel)
          gs (Sampler.chunkRows M gs.length bits)).map
        (fun xs => finM (WordList.encode (xs.map pairBits)))).getD []))
      ((samplerTicket_computes hc hg hs hh he hpm hsm hgen hcm hpb hfin).time.eval
        (2 * e.length + 1 + bits.length)) := by
  have h := (samplerTicket_computes hc hg hs hh he hpm hsm hgen hcm hpb hfin).outputs
    (Sampler.frameWord e ++ bits)
  rw [samplerRun_frame_ticket e gs M hgs hshape valid a atomsOf c d pass centersOf B cap R W fuel
    hhard bits] at h
  simp only [List.length_append, Sampler.frameWord_length] at h
  exact h

/-- The sampler machine with the ticket machine as a polynomial-time Turing machine on words, with
tape alphabet `Bool`. -/
noncomputable def samplerTicketMachine
    {ctxM gsM shapeM easyM prepM pshapeM genM centersM finM : List Bool → List Bool}
    {hardB passB : List Bool → Bool}
    (hc : PolyComputes ctxM) (hg : PolyComputes gsM) (hs : PolyComputes shapeM)
    (hh : PolyComputes (fun y => [hardB y])) (he : PolyComputes easyM)
    (hpm : PolyComputes prepM) (hsm : PolyComputes pshapeM) (hgen : PolyComputes genM)
    (hcm : PolyComputes centersM) (hpb : PolyComputes (fun y => [passB y]))
    (hfin : PolyComputes finM) :
    Turing.TM2ComputableInPolyTime id id
      (Sampler.samplerRun ctxM gsM shapeM hardB easyM prepM pshapeM
        (fun x => Ticket.weightsTableWord (genM x)) centersM passB finM) :=
  (samplerTicket_computes hc hg hs hh he hpm hsm hgen hcm hpb hfin).toTM2

theorem samplerTicketMachine_finite
    {ctxM gsM shapeM easyM prepM pshapeM genM centersM finM : List Bool → List Bool}
    {hardB passB : List Bool → Bool}
    (hc : PolyComputes ctxM) (hg : PolyComputes gsM) (hs : PolyComputes shapeM)
    (hh : PolyComputes (fun y => [hardB y])) (he : PolyComputes easyM)
    (hpm : PolyComputes prepM) (hsm : PolyComputes pshapeM) (hgen : PolyComputes genM)
    (hcm : PolyComputes centersM) (hpb : PolyComputes (fun y => [passB y]))
    (hfin : PolyComputes finM) :
    ∀ a, Finite ((samplerTicketMachine hc hg hs hh he hpm hsm hgen hcm hpb hfin).tm.Γ a) :=
  fun _ => inferInstanceAs (Finite Bool)

#print axioms rowsWord_eq_tableWord
#print axioms ticketBlock_pack
#print axioms ticketBlock_runs
#print axioms ticketRetry_pack
#print axioms ticketRetry_runs
#print axioms weightsTable_computes
#print axioms weightsTable_hyps
#print axioms samplerRun_frame_ticket
#print axioms samplerTicket_computes
#print axioms samplerTicket_time_of
#print axioms samplerTicketMachine
#print axioms samplerTicketMachine_finite

end KMeansRuntime.Compose
