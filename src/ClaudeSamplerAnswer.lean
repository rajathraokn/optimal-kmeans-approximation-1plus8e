import ClaudeSamplerSource

/-!
# The sampler's answer to one query: toolchain-neutral definition

Same-source file, checked with OpenAI's pinned Lean 4.34.1 and with the project's Lean 4.20.1.
It imports only `ClaudeSamplerSource`.

* `segmentAnswer` is the answer of the sampler machine to a query word `g` on its seed segment
  `seg`. For a hard query, it is the centers word of the first passing attempt of `retryPaths`,
  started from the word `a g`, which is also the fallback word. Otherwise, it is the word `easy g`.
  This is the body of the Lean 4.34.1 `samplerAnswer` of `ClaudeSamplerMachine`
  (`ClaudeAnswerCompose.samplerAnswer_eq`). The output formula of the sampler machine can
  therefore be stated on both toolchains (`ClaudeSamplerFrame.samplerRun_of_frame`).
* `collectWith_fst`: a successful collection lists its queries in order. `collectWith_ne_nil`:
  for a nonempty query list, a successful collection is nonempty.
-/

namespace KMeansRuntime.Sampler

universe v

/-- The answer of the sampler machine to the query word `g` on the segment `seg`. For a hard query,
it is the centers word of `retryPaths` on the attempts of the segment, from the start word `a g`
(also the fallback word). Otherwise, it is the word `easy g`. -/
def segmentAnswer (hard : List Bool → Bool) (easy : List Bool → List Bool)
    (rowsOf : List Bool → Nat → List Bool → List (Nat × List Bool)) (a : List Bool → List Bool)
    (pass : List Bool → List Bool → Bool) (centersOf : List Bool → List Bool → List Bool)
    (R W fuel : List Bool → Nat) (g seg : List Bool) : Option (List Bool) :=
  if hard g then
    (retryPaths (rowsOf g) (a g) (a g) (pass g) (attemptRows (W g) (R g) (fuel g) seg)).map
      (centersOf g)
  else some (easy g)

/-- A successful collection lists its queries in order. -/
theorem collectWith_fst {G A : Type v} (f : G → List Bool → Option A) :
    ∀ (gs : List G) (ss : List (List Bool)) (xs : List (G × A)),
      collectWith f gs ss = some xs → xs.map Prod.fst = gs
  | [], _, xs, h => by
    have h' : some [] = some xs := h
    cases h'
    rfl
  | _ :: _, [], xs, h => by
    have h' : none = some xs := h
    nomatch h'
  | g :: gs, s :: ss, xs, h => by
    unfold collectWith at h
    split at h
    · nomatch h
    · rename_i x _
      cases hc : collectWith f gs ss with
      | none =>
        rw [hc] at h
        nomatch h
      | some ys =>
        rw [hc] at h
        have h' : some ((g, x) :: ys) = some xs := h
        cases h'
        show g :: ys.map Prod.fst = g :: gs
        rw [collectWith_fst f gs ss ys hc]

/-- For a nonempty query list, a successful collection is nonempty. -/
theorem collectWith_ne_nil {G A : Type v} (f : G → List Bool → Option A) {gs : List G}
    {ss : List (List Bool)} {xs : List (G × A)} (h : collectWith f gs ss = some xs)
    (hgs : gs ≠ []) : xs ≠ [] := by
  intro hx
  apply hgs
  rw [← collectWith_fst f gs ss xs h, hx]
  rfl

#print axioms segmentAnswer
#print axioms collectWith_fst
#print axioms collectWith_ne_nil

end KMeansRuntime.Sampler
