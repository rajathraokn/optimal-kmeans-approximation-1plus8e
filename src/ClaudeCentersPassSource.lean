import ClaudeCentersSource

/-!
# The pass test on the centers mask (same source)

Compiled from the same source on the project's Lean 4.20.1 and on OpenAI's pinned Lean 4.34.1;
definitions only.

The project's test is `trialPass P d C G k c β L u =
P.eligible G k c u && decide (rationalCost d C (P.centers u) ≤ β * L)`, where `P.eligible G k c u`
says that `P.centers u` is nonempty, inside `G` and has at most `k + c` points. On the mask `cm` of
the centers this is `passWord p cm` for a pass context `p`.

* `PassCtx`: the mask of the restriction, the number `k + c` of slots, the client mask, the rows of
  the distances and the bound `β * L`.
* `eligibleWord g b cm`: some bit of `cm` is set (`someBit`), every set bit of `cm` is set in `g`
  (`insideBits`) and at most `b` bits of `cm` are set (`fewBits`).
* `leastOf qs`: the least value of a list of rationals, `none` for the empty list; a left fold of
  `leastStep`.
* `clientCostOf dist cm j`: the square of the least distance `dist[j][i]` over the points `i` set
  in `cm`, zero without points; `costOf dist cl cm`: its sum over the clients `j` set in `cl`.
* `passWord p cm`: eligibility and `costOf p.dist p.clients cm ≤ p.bound`.
* `passCtxWord p`: the context word of the machine `ClaudeCentersPassMachine`; rationals are written
  as `KMeansLP.QueryInput.ratWord`, each row of distances as the concatenation of its words.
-/

namespace KMeansRuntime.Centers

/-- The data of the pass test besides the centers. -/
structure PassCtx where
  /-- The mask of the restriction. -/
  restr : List Bool
  /-- The largest number of centers. -/
  slots : Nat
  /-- The client mask. -/
  clients : List Bool
  /-- The rows of the distances: `dist[j][i]` is the distance from client `j` to point `i`. -/
  dist : List (List ℚ)
  /-- The bound of the cost. -/
  bound : ℚ

/-- Some bit is set. -/
def someBit (cm : List Bool) : Bool := cm.any id

/-- Every set bit of `cm` is set in `g`. -/
def insideBits (cm g : List Bool) : Bool := !meets cm (g.map not)

/-- At most `b` bits are set. -/
def fewBits (b : Nat) (cm : List Bool) : Bool := decide ((members cm).length ≤ b)

/-- The eligibility test of a centers mask. -/
def eligibleWord (g : List Bool) (b : Nat) (cm : List Bool) : Bool :=
  someBit cm && insideBits cm g && fewBits b cm

/-- One step of the least value: keep the earlier value unless the new one is smaller. -/
def leastStep (acc : Option ℚ) (q : ℚ) : Option ℚ :=
  match acc with
  | none => some q
  | some a => if a ≤ q then some a else some q

/-- The least value of a list, `none` for the empty list. -/
def leastOf (qs : List ℚ) : Option ℚ := qs.foldl leastStep none

/-- The square of the least distance from client `j` to the points set in `cm` (zero without
points). -/
def clientCostOf (dist : List (List ℚ)) (cm : List Bool) (j : Nat) : ℚ :=
  ((leastOf ((members cm).map (fun i => (dist.getD j []).getD i 0))).getD 0) ^ 2

/-- The cost of the points set in `cm` for the clients set in `cl`. -/
def costOf (dist : List (List ℚ)) (cl cm : List Bool) : ℚ :=
  ((members cl).map (clientCostOf dist cm)).sum

/-- The pass test of a centers mask. -/
def passWord (p : PassCtx) (cm : List Bool) : Bool :=
  eligibleWord p.restr p.slots cm && decide (costOf p.dist p.clients cm ≤ p.bound)

/-- The context word of the pass test. -/
def passCtxWord (p : PassCtx) : List Bool :=
  pairW p.restr (pairW (unary p.slots) (pairW p.clients
    (pairW (wordsW (p.dist.map (fun r => (r.map KMeansLP.QueryInput.ratWord).flatten)))
      (KMeansLP.QueryInput.ratWord p.bound))))

#print axioms someBit
#print axioms insideBits
#print axioms fewBits
#print axioms eligibleWord
#print axioms leastStep
#print axioms leastOf
#print axioms clientCostOf
#print axioms costOf
#print axioms passWord
#print axioms passCtxWord

end KMeansRuntime.Centers
