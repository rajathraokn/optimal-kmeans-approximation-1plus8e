import ClaudeBranchSource
import ClaudeTicketMachine

/-!
# Bit-row machines for the branch successor

OpenAI's pinned Lean 4.34.1 only. Polynomial-time machines, built from the upstream machine library
and `ClaudeFieldLib`, for the bit-row operations of `ClaudeBranchSource`. Every machine reads one
input word, a nest of `pairBits`, and has a correctness theorem on the encoded arguments.

* `bit1_computes`, `bit2_computes`: boolean operations of head bits, as one-bit words;
* `zipBits op`: `pairBits (u, v) ↦ List.zipWith op u v` (`zipBits_eq`);
* `mapBits op`: `pairBits (c, u) ↦ u.map (op (hdB c))` (`mapBits_eq`);
* `ones`: the set bits of a row in unary, `List.replicate (countRow u) true` (`ones_eq`);
* `chunksM`: `pairBits (L, w) ↦ WordList.encode (chunks L.length w)` (`chunksM_eq`);
* `orRowsM`: `pairBits (z, WordList.encode rows) ↦ orRows z rows` (`orRowsM_eq`);
* `spreadM`: `pairBits (D, s) ↦ spread D.length s` (`spreadM_eq`);
* `recRowsM`: `pairBits (a, WordList.encode rows) ↦ WordList.encode (recRows a rows)`
  (`recRowsM_eq`).
-/

namespace KMeansRuntime.Branch
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
open KMeansLP.FieldMachines

/-- Composition in application order. -/
noncomputable def apB {f g : List Bool → List Bool} (hg : PolyComputes g)
    (hf : PolyComputes f) : PolyComputes (fun x => g (f x)) :=
  hf.comp hg

/-! ## Bits and lists -/

theorem hdB_single (b : Bool) : hdB [b] = b := rfl

theorem firstBit_eq_hdB (w : List Bool) : firstBit w = hdB w := by
  cases w <;> rfl

theorem flatten_map_single {α : Type*} (f : α → Bool) (l : List α) :
    (l.map fun x => [f x]).flatten = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.flatten_cons, ih, List.singleton_append, List.map_cons]

theorem zip_map_both {α β : Type*} (f : α → List Bool) (g : β → List Bool) (l1 : List α)
    (l2 : List β) :
    ((l1.map f).zip (l2.map g)).map pairBits =
      (l1.zip l2).map (fun p => pairBits (f p.1, g p.2)) := by
  induction l1 generalizing l2 with
  | nil => rfl
  | cons a l1 ih =>
    cases l2 with
    | nil => rfl
    | cons b l2 => simp only [List.map_cons, List.zip_cons_cons, ih]

theorem zip_map_fst {α : Type*} (f : α → List Bool) (l1 : List α) (l2 : List (List Bool)) :
    ((l1.map f).zip l2).map pairBits = (l1.zip l2).map (fun p => pairBits (f p.1, p.2)) := by
  induction l1 generalizing l2 with
  | nil => rfl
  | cons a l1 ih =>
    cases l2 with
    | nil => rfl
    | cons b l2 => simp only [List.map_cons, List.zip_cons_cons, ih]

theorem map_zip_eq_zipWith {α β γ : Type*} (G : α × β → γ) (l1 : List α) (l2 : List β) :
    (l1.zip l2).map G = List.zipWith (fun a b => G (a, b)) l1 l2 := by
  induction l1 generalizing l2 with
  | nil => rfl
  | cons a l1 ih =>
    cases l2 with
    | nil => rfl
    | cons b l2 => simp only [List.zip_cons_cons, List.map_cons, List.zipWith_cons_cons, ih]

theorem flatten_zipWith_single {α β : Type*} (op : α → β → Bool) (l1 : List α) (l2 : List β) :
    (List.zipWith (fun a b => [op a b]) l1 l2).flatten = List.zipWith op l1 l2 := by
  induction l1 generalizing l2 with
  | nil => rfl
  | cons a l1 ih =>
    cases l2 with
    | nil => rfl
    | cons b l2 =>
      rw [List.zipWith_cons_cons, List.flatten_cons, ih, List.singleton_append,
        List.zipWith_cons_cons]

theorem countRow_cons_true (u : List Bool) : countRow (true :: u) = countRow u + 1 := by
  simp [countRow]

theorem countRow_cons_false (u : List Bool) : countRow (false :: u) = countRow u := by
  simp [countRow]

theorem anyRow_eq_countRow (u : List Bool) : anyRow u = !decide (countRow u = 0) := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    cases b
    · rw [countRow_cons_false, ← ih]
      rfl
    · rw [countRow_cons_true]
      simp [anyRow]

theorem eqB_replicate (a b : ℕ) :
    eqB (List.replicate a true) (List.replicate b true) = decide (a = b) := by
  unfold eqB
  by_cases h : a = b
  · subst h
    simp
  · have hne : List.replicate a true ≠ List.replicate b true := fun e =>
      h (by simpa using congrArg List.length e)
    simp [h, hne]

theorem dropWords_replicate (c k : ℕ) :
    decide (dropWords (pairBits (List.replicate c true, List.replicate k true)) = []) =
      decide (k ≤ c) := by
  simp [dropWords, extractPrefix_pairBits, discardPrefix_pairBits]
  omega

/-! ## Boolean operations of head bits -/

/-- A boolean operation of the head bits of two computed words, as a one-bit word. -/
noncomputable def bit2_computes (op : Bool → Bool → Bool) {f g : List Bool → List Bool}
    (hf : PolyComputes f) (hg : PolyComputes g) :
    PolyComputes (fun x => [op (hdB (f x)) (hdB (g x))]) := by
  have h := (hdB_computes hf).cond
    ((hdB_computes hg).cond (const_computes [op true true]) (const_computes [op true false]))
    ((hdB_computes hg).cond (const_computes [op false true]) (const_computes [op false false]))
  convert h using 1
  funext x
  generalize hdB (f x) = a
  generalize hdB (g x) = b
  cases a <;> cases b <;> rfl

/-- A boolean operation of the head bit of a computed word, as a one-bit word. -/
noncomputable def bit1_computes (op : Bool → Bool) {f : List Bool → List Bool}
    (hf : PolyComputes f) : PolyComputes (fun x => [op (hdB (f x))]) := by
  have h := (hdB_computes hf).cond (const_computes [op true]) (const_computes [op false])
  convert h using 1
  funext x
  generalize hdB (f x) = a
  cases a <;> rfl

/-! ## Pairwise operations and maps of bit rows -/

/-- The pairwise operation `op` of two bit rows: on `pairBits (u, v)`, `List.zipWith op u v`. -/
noncomputable def zipBits (op : Bool → Bool → Bool) (x : List Bool) : List Bool :=
  concatWords (WordList.mapWith
    (fun y => [op (hdB (extractPrefix (discardPrefix y))) (hdB (discardPrefix (discardPrefix y)))])
    (pairBits ([], WordList.Zip.run (pairBits (explode (extractPrefix x),
      explode (discardPrefix x))))))

noncomputable def zipBits_computes (op : Bool → Bool → Bool) : PolyComputes (zipBits op) :=
  concatWords_computes (apB (WordList.mapWith_computes
    (bit2_computes op (apB extractPrefix_computes discardPrefix_computes)
      (apB discardPrefix_computes discardPrefix_computes)))
    ((const_computes []).pair (apB WordList.Zip.run_computes
      ((explode_computes extractPrefix_computes).pair (explode_computes discardPrefix_computes)))))

theorem zipBits_eq (op : Bool → Bool → Bool) (u v : List Bool) :
    zipBits op (pairBits (u, v)) = List.zipWith op u v := by
  rw [zipBits, extractPrefix_pairBits, discardPrefix_pairBits, explode_eq, explode_eq,
    WordList.Zip.run_encode, WordList.mapWith_encode, concatWords_encode, zip_map_both,
    List.map_map, map_zip_eq_zipWith]
  simp only [Function.comp_apply, extractPrefix_pairBits, discardPrefix_pairBits, hdB_single]
  exact flatten_zipWith_single op u v

/-- Maps `op (hdB c)` over a bit row: on `pairBits (c, u)`, `u.map (op (hdB c))`. -/
noncomputable def mapBits (op : Bool → Bool → Bool) (x : List Bool) : List Bool :=
  concatWords (WordList.mapWith (fun y => [op (hdB (extractPrefix y)) (hdB (discardPrefix y))])
    (pairBits (extractPrefix x, explode (discardPrefix x))))

noncomputable def mapBits_computes (op : Bool → Bool → Bool) : PolyComputes (mapBits op) :=
  concatWords_computes (apB (WordList.mapWith_computes
    (bit2_computes op extractPrefix_computes discardPrefix_computes))
    (extractPrefix_computes.pair (explode_computes discardPrefix_computes)))

theorem mapBits_eq (op : Bool → Bool → Bool) (c u : List Bool) :
    mapBits op (pairBits (c, u)) = u.map (op (hdB c)) := by
  rw [mapBits, extractPrefix_pairBits, discardPrefix_pairBits, explode_eq, WordList.mapWith_encode,
    concatWords_encode, List.map_map]
  simp only [Function.comp_def, extractPrefix_pairBits, discardPrefix_pairBits, hdB_single]
  exact flatten_map_single (op (hdB c)) u

/-! ## Counting set bits in unary -/

/-- The set bits of a bit row, as a unary word. -/
noncomputable def ones (x : List Bool) : List Bool :=
  concatWords (WordList.mapWith (fun y => if hdB (discardPrefix y) = true then [true] else [])
    (pairBits ([], explode x)))

noncomputable def ones_computes : PolyComputes ones :=
  concatWords_computes (apB (WordList.mapWith_computes
    ((hdB_computes discardPrefix_computes).cond (const_computes [true]) (const_computes [])))
    ((const_computes []).pair (explode_computes id_computes)))

theorem flatten_ones (u : List Bool) :
    (u.map fun b => if b = true then [true] else []).flatten =
      List.replicate (countRow u) true := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    cases b
    · rw [List.map_cons, List.flatten_cons, ih, countRow_cons_false]
      rfl
    · rw [List.map_cons, List.flatten_cons, ih, countRow_cons_true, List.replicate_succ]
      rfl

theorem ones_eq (u : List Bool) : ones u = List.replicate (countRow u) true := by
  rw [ones, explode_eq, WordList.mapWith_encode, concatWords_encode, List.map_map]
  simp only [Function.comp_def, discardPrefix_pairBits, hdB_single]
  exact flatten_ones u

/-! ## Cutting a word into blocks -/

/-- One step of cutting a word into blocks of `|L|` bits. The state is
`pairBits (L, pairBits (fuel, pairBits (rest, acc)))`: unless `fuel` or `rest` is empty, a step
moves the next block of `rest` onto the reversed word list `acc` and spends one bit of `fuel`. -/
def chunkStep (s : List Bool) : List Bool :=
  if extractPrefix (discardPrefix s) = [] then s
  else if extractPrefix (discardPrefix (discardPrefix s)) = [] then s
  else pairBits (extractPrefix s, pairBits ((extractPrefix (discardPrefix s)).tail,
    pairBits (dropWords (pairBits (extractPrefix s,
      extractPrefix (discardPrefix (discardPrefix s)))),
      WordList.cons (UnaryTake.takeWords (pairBits (extractPrefix s,
        extractPrefix (discardPrefix (discardPrefix s)))))
        (discardPrefix (discardPrefix (discardPrefix s))))))

noncomputable def chunkStep_computes : PolyComputes chunkStep := by
  have hF := apB extractPrefix_computes discardPrefix_computes
  have hR := apB extractPrefix_computes (apB discardPrefix_computes discardPrefix_computes)
  have hA := apB discardPrefix_computes (apB discardPrefix_computes discardPrefix_computes)
  have hn := extractPrefix_computes.pair ((apB tail_computes hF).pair
    ((dropWords_computes extractPrefix_computes hR).pair
      (WordList.cons_computes (apB UnaryTake.takeWords_computes (extractPrefix_computes.pair hR))
        hA)))
  have h := (apB isEmpty_computes hF).cond id_computes
    ((apB isEmpty_computes hR).cond id_computes hn)
  convert h using 1
  funext s
  simp only [chunkStep, decide_eq_true_eq, id_eq]

theorem chunkStep_fuel_nil (L rest acc : List Bool) :
    chunkStep (pairBits (L, pairBits ([], pairBits (rest, acc)))) =
      pairBits (L, pairBits ([], pairBits (rest, acc))) := by
  simp [chunkStep, extractPrefix_pairBits, discardPrefix_pairBits]

theorem chunkStep_rest_nil (L f acc : List Bool) :
    chunkStep (pairBits (L, pairBits (f, pairBits ([], acc)))) =
      pairBits (L, pairBits (f, pairBits ([], acc))) := by
  simp [chunkStep, extractPrefix_pairBits, discardPrefix_pairBits]

theorem chunkStep_go (L f rest acc : List Bool) (hf : f ≠ []) (hr : rest ≠ []) :
    chunkStep (pairBits (L, pairBits (f, pairBits (rest, acc)))) =
      pairBits (L, pairBits (f.tail, pairBits (rest.drop L.length,
        WordList.cons (rest.take L.length) acc))) := by
  simp [chunkStep, extractPrefix_pairBits, discardPrefix_pairBits, hf, hr, dropWords,
    UnaryTake.takeWords]

theorem chunkStep_iterate_length (L : List Bool) (j : ℕ) : ∀ f rest acc : List Bool,
    (chunkStep^[j] (pairBits (L, pairBits (f, pairBits (rest, acc))))).length =
      (pairBits (L, pairBits (f, pairBits (rest, acc)))).length := by
  induction j with
  | zero => intro f rest acc; rfl
  | succ j ih =>
    intro f rest acc
    rw [Function.iterate_succ_apply]
    by_cases hf : f = []
    · subst hf
      rw [chunkStep_fuel_nil]
      exact ih [] rest acc
    · by_cases hr : rest = []
      · subst hr
        rw [chunkStep_rest_nil]
        exact ih f [] acc
      · rw [chunkStep_go L f rest acc hf hr, ih]
        have h1 := List.length_pos_iff.mpr hf
        simp only [pairBits_length, WordList.length_cons, List.length_tail, List.length_drop,
          List.length_take]
        omega

theorem chunkStep_iterate_acc (L f : List Bool) : ∀ (rest : List Bool)
    (acc : List (List Bool)) (j : ℕ), f.length ≤ j →
    discardPrefix (discardPrefix (discardPrefix
      (chunkStep^[j] (pairBits (L, pairBits (f, pairBits (rest, WordList.encode acc))))))) =
      WordList.encode ((chunksAux L.length f.length rest).reverse ++ acc) := by
  induction f with
  | nil =>
    intro rest acc j _
    rw [Function.iterate_fixed (chunkStep_fuel_nil L rest _) j]
    simp only [discardPrefix_pairBits, List.length_nil, chunksAux, List.reverse_nil,
      List.nil_append]
  | cons b f ih =>
    intro rest acc j hj
    cases rest with
    | nil =>
      rw [Function.iterate_fixed (chunkStep_rest_nil L _ _) j]
      simp only [discardPrefix_pairBits, List.length_cons, chunksAux, List.reverse_nil,
        List.nil_append]
    | cons c r =>
      simp only [List.length_cons] at hj
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Function.iterate_succ_apply, chunkStep_go L (b :: f) (c :: r) _ (List.cons_ne_nil _ _)
        (List.cons_ne_nil _ _), List.tail_cons]
      have e : WordList.cons ((c :: r).take L.length) (WordList.encode acc) =
          WordList.encode ((c :: r).take L.length :: acc) := rfl
      rw [e, ih _ _ j (by omega)]
      simp only [List.length_cons, chunksAux, List.reverse_cons, List.append_assoc,
        List.singleton_append]

/-- Cuts a word into blocks of `|L|` bits: on `pairBits (L, w)`, the word list of
`chunks L.length w`. -/
noncomputable def chunksM (x : List Bool) : List Bool :=
  WordList.reverse (discardPrefix (discardPrefix (discardPrefix
    (BoundedIteration.polynomialRun chunkStep Polynomial.X Polynomial.X
      (pairBits (extractPrefix x, pairBits (discardPrefix x, pairBits (discardPrefix x, []))))))))

noncomputable def chunksM_computes : PolyComputes chunksM := by
  have h := apB WordList.reverse_computes (apB discardPrefix_computes (apB discardPrefix_computes
    (apB discardPrefix_computes
      (apB (BoundedIteration.polynomialRun_computes chunkStep_computes Polynomial.X Polynomial.X)
        (extractPrefix_computes.pair (discardPrefix_computes.pair
          (discardPrefix_computes.pair (const_computes []))))))))
  exact h

theorem chunksM_eq (L w : List Bool) :
    chunksM (pairBits (L, w)) = WordList.encode (chunks L.length w) := by
  have hrun := BoundedIteration.polynomialRun_eq chunkStep Polynomial.X Polynomial.X
    (pairBits (L, pairBits (w, pairBits (w, []))))
    (fun j _ => by
      rw [Polynomial.eval_X]
      exact (chunkStep_iterate_length L j w w []).le)
  have hj : w.length ≤ Polynomial.eval (pairBits (L, pairBits (w, pairBits (w, [])))).length
      Polynomial.X := by
    rw [Polynomial.eval_X]
    simp only [pairBits_length, List.length_nil]
    omega
  have hacc : discardPrefix (discardPrefix (discardPrefix
      (chunkStep^[Polynomial.eval (pairBits (L, pairBits (w, pairBits (w, [])))).length
        Polynomial.X] (pairBits (L, pairBits (w, pairBits (w, []))))))) =
      WordList.encode ((chunksAux L.length w.length w).reverse ++ []) :=
    chunkStep_iterate_acc L w w [] _ hj
  rw [chunksM, extractPrefix_pairBits, discardPrefix_pairBits, hrun, hacc, List.append_nil,
    WordList.reverse_encode, List.reverse_reverse]
  rfl

/-! ## The or of a list of rows -/

/-- One step of `orRows` as called by `WordList.Fold.run`: on `pairBits (ctx, pairBits (row, acc))`,
the accumulator or-ed with the row. -/
noncomputable def orStep (y : List Bool) : List Bool :=
  zipBits (fun a b => a || b) (pairBits (discardPrefix (discardPrefix y),
    extractPrefix (discardPrefix y)))

noncomputable def orStep_computes : PolyComputes orStep := by
  have h := apB (zipBits_computes (fun a b => a || b))
    ((apB discardPrefix_computes discardPrefix_computes).pair
      (apB extractPrefix_computes discardPrefix_computes))
  exact h

/-- `orRows z rows`, on `pairBits (z, WordList.encode rows)`. -/
noncomputable def orRowsM (x : List Bool) : List Bool :=
  WordList.Fold.run orStep Polynomial.X (WordList.Fold.pack (discardPrefix x) [] (extractPrefix x))

noncomputable def orRowsM_computes : PolyComputes orRowsM := by
  have h := apB (WordList.Fold.run_computes orStep_computes Polynomial.X)
    (WordList.Fold.pack_computes discardPrefix_computes (const_computes []) extractPrefix_computes)
  exact h

theorem foldl_orStep (rows : List (List Bool)) (z : List Bool) :
    rows.foldl (WordList.Fold.operation orStep []) z = orRows z rows := by
  induction rows generalizing z with
  | nil => rfl
  | cons r rows ih =>
    rw [List.foldl_cons, ih]
    simp only [orRows, List.foldl_cons, WordList.Fold.operation, orStep, discardPrefix_pairBits,
      extractPrefix_pairBits, zipBits_eq, orRow]

theorem orRows_length_le (rows : List (List Bool)) (z : List Bool) :
    (orRows z rows).length ≤ z.length := by
  induction rows generalizing z with
  | nil => exact le_rfl
  | cons r rows ih =>
    have h := ih (orRow z r)
    have h2 : (orRow z r).length ≤ z.length := by
      simp only [orRow, List.length_zipWith]
      omega
    simp only [orRows, List.foldl_cons] at h ⊢
    omega

theorem orRowsM_eq (z : List Bool) (rows : List (List Bool)) :
    orRowsM (pairBits (z, WordList.encode rows)) = orRows z rows := by
  rw [orRowsM, extractPrefix_pairBits, discardPrefix_pairBits,
    WordList.Fold.run_encode orStep Polynomial.X [] z rows z.length]
  · exact foldl_orStep rows z
  · intro n
    rw [foldl_orStep]
    exact orRows_length_le _ z
  · rw [Polynomial.eval_X, WordList.Fold.length_pack]

/-! ## Spreading the or of a block over the block -/

/-- One block of `spread`, as called by `mapWith`: on `pairBits (ctx, b)`, the block filled with
its or. -/
noncomputable def spreadOp (y : List Bool) : List Bool :=
  if decide (ones (discardPrefix y) = []) = true then
    mapBits (fun _ _ => false) (pairBits ([], discardPrefix y))
  else mapBits (fun _ _ => true) (pairBits ([], discardPrefix y))

noncomputable def spreadOp_computes : PolyComputes spreadOp :=
  (apB isEmpty_computes (apB ones_computes discardPrefix_computes)).cond
    (apB (mapBits_computes (fun _ _ => false)) ((const_computes []).pair discardPrefix_computes))
    (apB (mapBits_computes (fun _ _ => true)) ((const_computes []).pair discardPrefix_computes))

theorem spreadOp_eq (c b : List Bool) :
    spreadOp (pairBits (c, b)) = b.map (fun _ => anyRow b) := by
  rw [spreadOp, discardPrefix_pairBits, ones_eq, mapBits_eq, mapBits_eq, anyRow_eq_countRow]
  by_cases h : countRow b = 0
  · simp [h]
  · simp [h]

/-- `spread D.length s`, on `pairBits (D, s)`. -/
noncomputable def spreadM (x : List Bool) : List Bool :=
  concatWords (WordList.mapWith spreadOp (pairBits ([], chunksM x)))

noncomputable def spreadM_computes : PolyComputes spreadM :=
  concatWords_computes (apB (WordList.mapWith_computes spreadOp_computes)
    ((const_computes []).pair chunksM_computes))

theorem spreadM_eq (D s : List Bool) : spreadM (pairBits (D, s)) = spread D.length s := by
  rw [spreadM, chunksM_eq, WordList.mapWith_encode, concatWords_encode]
  simp only [spreadOp_eq]
  rfl

/-! ## Received rows -/

/-- `recRows a rows`, on `pairBits (a, WordList.encode rows)`. -/
noncomputable def recRowsM (x : List Bool) : List Bool :=
  WordList.mapWith (zipBits (fun a b => a && b)) x

noncomputable def recRowsM_computes : PolyComputes recRowsM :=
  WordList.mapWith_computes (zipBits_computes (fun a b => a && b))

theorem recRowsM_eq (a : List Bool) (rows : List (List Bool)) :
    recRowsM (pairBits (a, WordList.encode rows)) = WordList.encode (recRows a rows) := by
  rw [recRowsM, WordList.mapWith_encode]
  simp only [zipBits_eq]
  rfl

end KMeansRuntime.Branch

#print axioms KMeansRuntime.Branch.apB
#print axioms KMeansRuntime.Branch.bit1_computes
#print axioms KMeansRuntime.Branch.bit2_computes
#print axioms KMeansRuntime.Branch.zipBits_computes
#print axioms KMeansRuntime.Branch.zipBits_eq
#print axioms KMeansRuntime.Branch.mapBits_computes
#print axioms KMeansRuntime.Branch.mapBits_eq
#print axioms KMeansRuntime.Branch.ones_computes
#print axioms KMeansRuntime.Branch.ones_eq
#print axioms KMeansRuntime.Branch.chunkStep_computes
#print axioms KMeansRuntime.Branch.chunksM_computes
#print axioms KMeansRuntime.Branch.chunksM_eq
#print axioms KMeansRuntime.Branch.orRowsM_computes
#print axioms KMeansRuntime.Branch.orRowsM_eq
#print axioms KMeansRuntime.Branch.spreadM_computes
#print axioms KMeansRuntime.Branch.spreadM_eq
#print axioms KMeansRuntime.Branch.recRowsM_computes
#print axioms KMeansRuntime.Branch.recRowsM_eq
#print axioms KMeansRuntime.Branch.eqB_replicate
#print axioms KMeansRuntime.Branch.dropWords_replicate
#print axioms KMeansRuntime.Branch.anyRow_eq_countRow
