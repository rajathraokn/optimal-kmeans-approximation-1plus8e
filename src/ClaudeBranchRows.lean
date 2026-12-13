import ClaudeBranchBits

/-!
# Row machines for the branch successor

OpenAI's pinned Lean 4.34.1 only. Polynomial-time machines for the row functions of
`ClaudeBranchSource` that read the received rows of the active copies. Unary numbers are words
`List.replicate n true`; word lists are `WordList.encode`.

* `balRowM`: `pairBits (1^Δ, pairBits (a, encode recs)) ↦ balRow Δ a recs` (`balRowM_eq`);
* `bigRowM`: `pairBits (1^cap, pairBits (a, encode recs)) ↦ bigRow cap a recs` (`bigRowM_eq`);
* `selBalM`: `pairBits (cand, encode recs) ↦ selBal cand recs` (`selBalM_eq`);
* `erasedBalM`: `pairBits (1^N, pairBits (sel, encode recs)) ↦ erasedBal N sel recs`
  (`erasedBalM_eq`);
* `unbalFireM`: the word list of `unbalFire a bal big recs blks` (`unbalFireM_eq`);
* `unbalSitesM`: `unbalSites a bal big blks` (`unbalSitesM_eq`).
-/

namespace KMeansRuntime.Branch
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
open KMeansLP.FieldMachines

/-! ## Balanced and big rows -/

/-- One entry of `balRow`, as called by `mapWith`: on `pairBits (D, pairBits ([ah], r))`. -/
noncomputable def balOp (y : List Bool) : List Bool :=
  [hdB (extractPrefix (discardPrefix y)) &&
    hdB [eqB (ones (discardPrefix (discardPrefix y))) (extractPrefix y)]]

noncomputable def balOp_computes : PolyComputes balOp := by
  have h := bit2_computes (fun a b => a && b) (apB extractPrefix_computes discardPrefix_computes)
    (eqB_computes (apB ones_computes (apB discardPrefix_computes discardPrefix_computes))
      extractPrefix_computes)
  exact h

/-- `balRow D.length a recs`, on `pairBits (D, pairBits (a, WordList.encode recs))`. -/
noncomputable def balRowM (x : List Bool) : List Bool :=
  concatWords (WordList.mapWith balOp (pairBits (extractPrefix x,
    WordList.Zip.run (pairBits (explode (extractPrefix (discardPrefix x)),
      discardPrefix (discardPrefix x))))))

noncomputable def balRowM_computes : PolyComputes balRowM := by
  have h := concatWords_computes (apB (WordList.mapWith_computes balOp_computes)
    (extractPrefix_computes.pair (apB WordList.Zip.run_computes
      ((explode_computes (apB extractPrefix_computes discardPrefix_computes)).pair
        (apB discardPrefix_computes discardPrefix_computes)))))
  exact h

theorem balRowM_eq (Δ : ℕ) (a : List Bool) (recs : List (List Bool)) :
    balRowM (pairBits (List.replicate Δ true, pairBits (a, WordList.encode recs))) =
      balRow Δ a recs := by
  rw [balRowM]
  simp only [extractPrefix_pairBits, discardPrefix_pairBits]
  rw [explode_eq, WordList.Zip.run_encode, WordList.mapWith_encode, concatWords_encode,
    zip_map_fst, List.map_map, map_zip_eq_zipWith]
  simp only [Function.comp_apply, balOp, extractPrefix_pairBits, discardPrefix_pairBits,
    hdB_single, ones_eq, eqB_replicate]
  exact flatten_zipWith_single _ a recs

/-- One entry of `bigRow`, as called by `mapWith`: on `pairBits (C, pairBits ([ah], r))`. -/
noncomputable def bigOp (y : List Bool) : List Bool :=
  [hdB (extractPrefix (discardPrefix y)) &&
    hdB [decide (dropWords (pairBits (ones (discardPrefix (discardPrefix y)),
      extractPrefix y)) = [])]]

noncomputable def bigOp_computes : PolyComputes bigOp := by
  have h := bit2_computes (fun a b => a && b) (apB extractPrefix_computes discardPrefix_computes)
    (apB isEmpty_computes (dropWords_computes
      (apB ones_computes (apB discardPrefix_computes discardPrefix_computes))
      extractPrefix_computes))
  exact h

/-- `bigRow C.length a recs`, on `pairBits (C, pairBits (a, WordList.encode recs))`. -/
noncomputable def bigRowM (x : List Bool) : List Bool :=
  concatWords (WordList.mapWith bigOp (pairBits (extractPrefix x,
    WordList.Zip.run (pairBits (explode (extractPrefix (discardPrefix x)),
      discardPrefix (discardPrefix x))))))

noncomputable def bigRowM_computes : PolyComputes bigRowM := by
  have h := concatWords_computes (apB (WordList.mapWith_computes bigOp_computes)
    (extractPrefix_computes.pair (apB WordList.Zip.run_computes
      ((explode_computes (apB extractPrefix_computes discardPrefix_computes)).pair
        (apB discardPrefix_computes discardPrefix_computes)))))
  exact h

theorem bigRowM_eq (cap : ℕ) (a : List Bool) (recs : List (List Bool)) :
    bigRowM (pairBits (List.replicate cap true, pairBits (a, WordList.encode recs))) =
      bigRow cap a recs := by
  rw [bigRowM]
  simp only [extractPrefix_pairBits, discardPrefix_pairBits]
  rw [explode_eq, WordList.Zip.run_encode, WordList.mapWith_encode, concatWords_encode,
    zip_map_fst, List.map_map, map_zip_eq_zipWith]
  simp only [Function.comp_apply, bigOp, extractPrefix_pairBits, discardPrefix_pairBits,
    hdB_single, ones_eq, dropWords_replicate]
  exact flatten_zipWith_single _ a recs

/-! ## Selection of balanced candidates -/

/-- The encoding of an item `(i, c, r)` of `selBal`. -/
def itemEnc (p : ℕ × Bool × List Bool) : List Bool := pairBits (p.1.bits, pairBits ([p.2.1], p.2.2))

/-- The items of `selBal`, on `pairBits (cand, WordList.encode recs)`. -/
noncomputable def itemsM (x : List Bool) : List Bool :=
  WordList.Zip.run (pairBits (WordList.Indices.run (discardPrefix x),
    WordList.Zip.run (pairBits (explode (extractPrefix x), discardPrefix x))))

noncomputable def itemsM_computes : PolyComputes itemsM := by
  have h := apB WordList.Zip.run_computes
    ((apB WordList.Indices.run_computes discardPrefix_computes).pair
      (apB WordList.Zip.run_computes
        ((explode_computes extractPrefix_computes).pair discardPrefix_computes)))
  exact h

theorem itemsM_eq (cand : List Bool) (recs : List (List Bool)) :
    itemsM (pairBits (cand, WordList.encode recs)) =
      WordList.encode (((List.range recs.length).zip (cand.zip recs)).map itemEnc) := by
  rw [itemsM, extractPrefix_pairBits, discardPrefix_pairBits, WordList.Indices.run_encode,
    explode_eq, WordList.Zip.run_encode, zip_map_fst, WordList.Zip.run_encode, zip_map_both]
  rfl

theorem eqB_bits (a b : ℕ) : eqB a.bits b.bits = decide (a = b) := by
  unfold eqB
  by_cases h : a = b
  · subst h
    simp
  · have hne : a.bits ≠ b.bits := fun e => h (by rw [← value_bits a, ← value_bits b, e])
    simp [h, hne]

theorem isEmpty_ones (v : List Bool) :
    decide (List.replicate (countRow v) true = []) = !anyRow v := by
  rw [anyRow_eq_countRow]
  simp

/-- The conflict test of `selBal`, on `pairBits (itemEnc x, itemEnc y)`. -/
noncomputable def conflictOp (z : List Bool) : List Bool :=
  [!hdB [hdB (extractPrefix (discardPrefix (discardPrefix z))) &&
      !hdB [eqB (extractPrefix (discardPrefix z)) (extractPrefix (extractPrefix z))]] ||
    hdB [decide (ones (zipBits (fun a b => a && b) (pairBits (discardPrefix (discardPrefix
      (extractPrefix z)), discardPrefix (discardPrefix (discardPrefix z))))) = [])]]

noncomputable def conflictOp_computes : PolyComputes conflictOp := by
  have hc := bit2_computes (fun c e => c && !e)
    (apB extractPrefix_computes (apB discardPrefix_computes discardPrefix_computes))
    (eqB_computes (apB extractPrefix_computes discardPrefix_computes)
      (apB extractPrefix_computes extractPrefix_computes))
  have hr := apB isEmpty_computes (apB ones_computes (apB (zipBits_computes (fun a b => a && b))
    ((apB discardPrefix_computes (apB discardPrefix_computes extractPrefix_computes)).pair
      (apB discardPrefix_computes (apB discardPrefix_computes discardPrefix_computes)))))
  have h := bit2_computes (fun p q => !p || q) hc hr
  exact h

theorem conflictOp_eq (x y : ℕ × Bool × List Bool) :
    conflictOp (pairBits (itemEnc x, itemEnc y)) =
      [!(y.2.1 && !decide (y.1 = x.1)) || !anyRow (andRow x.2.2 y.2.2)] := by
  simp only [conflictOp, itemEnc, extractPrefix_pairBits, discardPrefix_pairBits, hdB_single,
    eqB_bits, zipBits_eq, ones_eq, isEmpty_ones, andRow]

theorem all_ones_not {α : Type*} (P : α → Bool) (l : List α) :
    decide (List.replicate (countRow ((l.map P).map fun b => !b)) true = []) = l.all P := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.all_cons]
    generalize P a = b
    cases b
    · rw [Bool.not_false, countRow_cons_true]
      simp
    · rw [Bool.not_true, countRow_cons_false, ih]
      rfl

/-- One entry of `selBal`, as called by `mapWith`: on `pairBits (items word, itemEnc x)`. -/
noncomputable def selOp (y : List Bool) : List Bool :=
  [hdB (extractPrefix (discardPrefix (discardPrefix y))) &&
    hdB [decide (ones (mapBits (fun _ b => !b) (pairBits ([], concatWords (WordList.mapWith
      conflictOp (pairBits (discardPrefix y, extractPrefix y)))))) = [])]]

noncomputable def selOp_computes : PolyComputes selOp := by
  have hall := apB isEmpty_computes (apB ones_computes (apB (mapBits_computes (fun _ b => !b))
    ((const_computes []).pair (concatWords_computes (apB
      (WordList.mapWith_computes conflictOp_computes)
      (discardPrefix_computes.pair extractPrefix_computes))))))
  have h := bit2_computes (fun a b => a && b)
    (apB extractPrefix_computes (apB discardPrefix_computes discardPrefix_computes)) hall
  exact h

theorem selOp_eq (items : List (ℕ × Bool × List Bool)) (x : ℕ × Bool × List Bool) :
    selOp (pairBits (WordList.encode (items.map itemEnc), itemEnc x)) =
      [x.2.1 && conflictFree items x] := by
  simp only [selOp, extractPrefix_pairBits, discardPrefix_pairBits]
  rw [WordList.mapWith_encode, concatWords_encode, List.map_map]
  simp only [Function.comp_def, conflictOp_eq, flatten_map_single, mapBits_eq, ones_eq,
    all_ones_not]
  simp only [itemEnc, extractPrefix_pairBits, discardPrefix_pairBits, hdB_single]
  rfl

/-- `selBal cand recs`, on `pairBits (cand, WordList.encode recs)`. -/
noncomputable def selBalM (x : List Bool) : List Bool :=
  concatWords (WordList.mapWith selOp (pairBits (itemsM x, itemsM x)))

noncomputable def selBalM_computes : PolyComputes selBalM := by
  have h := concatWords_computes (apB (WordList.mapWith_computes selOp_computes)
    (itemsM_computes.pair itemsM_computes))
  exact h

theorem selBalM_eq (cand : List Bool) (recs : List (List Bool)) :
    selBalM (pairBits (cand, WordList.encode recs)) = selBal cand recs := by
  rw [selBalM, itemsM_eq, WordList.mapWith_encode, concatWords_encode, List.map_map]
  simp only [Function.comp_def, selOp_eq]
  rw [flatten_map_single]
  rfl

/-! ## Erased copies of the balanced branch -/

/-- One masked row, as called by `mapWith`: on `pairBits (ctx, pairBits ([s], r))`. -/
noncomputable def maskOp (y : List Bool) : List Bool :=
  mapBits (fun s b => s && b) (discardPrefix y)

noncomputable def maskOp_computes : PolyComputes maskOp := by
  have h := apB (mapBits_computes (fun s b => s && b)) discardPrefix_computes
  exact h

/-- The masked rows `List.zipWith maskRow sel recs`, on `pairBits (sel, WordList.encode recs)`. -/
noncomputable def masksM (x : List Bool) : List Bool :=
  WordList.mapWith maskOp (pairBits ([], WordList.Zip.run (pairBits (explode (extractPrefix x),
    discardPrefix x))))

noncomputable def masksM_computes : PolyComputes masksM := by
  have h := apB (WordList.mapWith_computes maskOp_computes) ((const_computes []).pair
    (apB WordList.Zip.run_computes
      ((explode_computes extractPrefix_computes).pair discardPrefix_computes)))
  exact h

theorem masksM_eq (sel : List Bool) (recs : List (List Bool)) :
    masksM (pairBits (sel, WordList.encode recs)) =
      WordList.encode (List.zipWith maskRow sel recs) := by
  rw [masksM, extractPrefix_pairBits, discardPrefix_pairBits, explode_eq, WordList.Zip.run_encode,
    zip_map_fst, WordList.mapWith_encode, List.map_map, map_zip_eq_zipWith]
  simp only [Function.comp_apply, maskOp, discardPrefix_pairBits, mapBits_eq, hdB_single]
  rfl

/-- `erasedBal N sel recs`, on `pairBits (1^N, pairBits (sel, WordList.encode recs))`. -/
noncomputable def erasedBalM (x : List Bool) : List Bool :=
  orRowsM (pairBits (mapBits (fun _ _ => false) (pairBits ([], extractPrefix x)),
    masksM (discardPrefix x)))

noncomputable def erasedBalM_computes : PolyComputes erasedBalM := by
  have h := apB orRowsM_computes ((apB (mapBits_computes (fun _ _ => false))
    ((const_computes []).pair extractPrefix_computes)).pair (apB masksM_computes discardPrefix_computes))
  exact h

theorem erasedBalM_eq (N : ℕ) (sel : List Bool) (recs : List (List Bool)) :
    erasedBalM (pairBits (List.replicate N true, pairBits (sel, WordList.encode recs))) =
      erasedBal N sel recs := by
  rw [erasedBalM, extractPrefix_pairBits, discardPrefix_pairBits, masksM_eq, mapBits_eq,
    List.map_replicate, orRowsM_eq]
  rfl

/-! ## Fired copies and reset sites of the unbalanced branch -/

/-- The encoding of a triple of bits. -/
def tripleEnc (t : Bool × Bool × Bool) : List Bool := pairBits ([t.1], pairBits ([t.2.1], [t.2.2]))

/-- The triples of three bit rows, on `pairBits (a, pairBits (b, c))`. -/
noncomputable def triplesM (x : List Bool) : List Bool :=
  WordList.Zip.run (pairBits (explode (extractPrefix x), WordList.Zip.run (pairBits
    (explode (extractPrefix (discardPrefix x)), explode (discardPrefix (discardPrefix x))))))

noncomputable def triplesM_computes : PolyComputes triplesM := by
  have h := apB WordList.Zip.run_computes ((explode_computes extractPrefix_computes).pair
    (apB WordList.Zip.run_computes
      ((explode_computes (apB extractPrefix_computes discardPrefix_computes)).pair
        (explode_computes (apB discardPrefix_computes discardPrefix_computes)))))
  exact h

theorem triplesM_eq (a b c : List Bool) :
    triplesM (pairBits (a, pairBits (b, c))) =
      WordList.encode ((a.zip (b.zip c)).map tripleEnc) := by
  rw [triplesM]
  simp only [extractPrefix_pairBits, discardPrefix_pairBits]
  rw [explode_eq, explode_eq, explode_eq, WordList.Zip.run_encode, zip_map_both,
    WordList.Zip.run_encode, zip_map_both]
  rfl

theorem fireRow_eq_ite (ah bh gh : Bool) (blk : List Bool) :
    fireRow ah bh gh blk =
      if (ah && !bh) = true then
        (if gh = true then blk.tail else blk.tail.map (fun _ => firstBit blk))
      else blk.tail.map (fun _ => false) := by
  cases ah <;> cases bh <;> cases gh <;> simp [fireRow]

/-- The fire row of a block, on `pairBits (ctx, pairBits (tripleEnc t, pairBits (r, blk)))`. -/
noncomputable def fireRowW (y : List Bool) : List Bool :=
  if (hdB (extractPrefix (extractPrefix (discardPrefix y))) &&
      !hdB (extractPrefix (discardPrefix (extractPrefix (discardPrefix y))))) = true then
    (if hdB (discardPrefix (discardPrefix (extractPrefix (discardPrefix y)))) = true then
      (discardPrefix (discardPrefix (discardPrefix y))).tail
    else mapBits (fun c _ => c) (pairBits ([hdB (discardPrefix (discardPrefix (discardPrefix y)))],
      (discardPrefix (discardPrefix (discardPrefix y))).tail)))
  else mapBits (fun _ _ => false)
    (pairBits ([], (discardPrefix (discardPrefix (discardPrefix y))).tail))

noncomputable def fireRowW_computes : PolyComputes fireRowW := by
  have hT := apB extractPrefix_computes discardPrefix_computes
  have hah := apB extractPrefix_computes hT
  have hbh := apB extractPrefix_computes (apB discardPrefix_computes hT)
  have hgh := apB discardPrefix_computes (apB discardPrefix_computes hT)
  have hblk := apB discardPrefix_computes (apB discardPrefix_computes discardPrefix_computes)
  have h := (bit2_computes (fun a b => a && !b) hah hbh).cond
    ((hdB_computes hgh).cond (apB tail_computes hblk)
      (apB (mapBits_computes (fun c _ => c)) ((hdB_computes hblk).pair (apB tail_computes hblk))))
    (apB (mapBits_computes (fun _ _ => false)) ((const_computes []).pair (apB tail_computes hblk)))
  exact h

theorem fireRowW_eq (c : List Bool) (t : Bool × Bool × Bool) (r blk : List Bool) :
    fireRowW (pairBits (c, pairBits (tripleEnc t, pairBits (r, blk)))) =
      fireRow t.1 t.2.1 t.2.2 blk := by
  rw [fireRow_eq_ite, firstBit_eq_hdB]
  simp only [fireRowW, tripleEnc, extractPrefix_pairBits, discardPrefix_pairBits, hdB_single,
    mapBits_eq]

/-- One row of `unbalFire`, on `pairBits (ctx, pairBits (tripleEnc t, pairBits (r, blk)))`. -/
noncomputable def fireOp (y : List Bool) : List Bool :=
  zipBits (fun a b => a && b)
    (pairBits (extractPrefix (discardPrefix (discardPrefix y)), fireRowW y))

noncomputable def fireOp_computes : PolyComputes fireOp := by
  have h := apB (zipBits_computes (fun a b => a && b))
    ((apB extractPrefix_computes (apB discardPrefix_computes discardPrefix_computes)).pair
      fireRowW_computes)
  exact h

theorem fireOp_eq (c : List Bool) (t : Bool × Bool × Bool) (q : List Bool × List Bool) :
    fireOp (pairBits (c, pairBits (tripleEnc t, pairBits q))) =
      andRow q.1 (fireRow t.1 t.2.1 t.2.2 q.2) := by
  obtain ⟨r, blk⟩ := q
  rw [fireOp, fireRowW_eq]
  simp only [discardPrefix_pairBits, extractPrefix_pairBits, zipBits_eq, andRow]

/-- `unbalFire a bal big recs blks`, on
`pairBits (a, pairBits (bal, pairBits (big, pairBits (encode recs, encode blks))))`. -/
noncomputable def unbalFireM (x : List Bool) : List Bool :=
  WordList.mapWith fireOp (pairBits ([], WordList.Zip.run (pairBits
    (triplesM (pairBits (extractPrefix x, pairBits (extractPrefix (discardPrefix x),
      extractPrefix (discardPrefix (discardPrefix x))))),
     WordList.Zip.run (discardPrefix (discardPrefix (discardPrefix x)))))))

noncomputable def unbalFireM_computes : PolyComputes unbalFireM := by
  have h3 := apB triplesM_computes (extractPrefix_computes.pair
    ((apB extractPrefix_computes discardPrefix_computes).pair
      (apB extractPrefix_computes (apB discardPrefix_computes discardPrefix_computes))))
  have hp := apB WordList.Zip.run_computes
    (apB discardPrefix_computes (apB discardPrefix_computes discardPrefix_computes))
  have h := apB (WordList.mapWith_computes fireOp_computes)
    ((const_computes []).pair (apB WordList.Zip.run_computes (h3.pair hp)))
  exact h

theorem unbalFireM_eq (a bal big : List Bool) (recs blks : List (List Bool)) :
    unbalFireM (pairBits (a, pairBits (bal, pairBits (big, pairBits (WordList.encode recs,
      WordList.encode blks))))) = WordList.encode (unbalFire a bal big recs blks) := by
  rw [unbalFireM]
  simp only [extractPrefix_pairBits, discardPrefix_pairBits]
  rw [triplesM_eq, WordList.Zip.run_encode, WordList.Zip.run_encode, zip_map_both,
    WordList.mapWith_encode, List.map_map, map_zip_eq_zipWith]
  simp only [Function.comp_apply, fireOp_eq]
  rfl

/-- One entry of `unbalSites`, on `pairBits (ctx, pairBits (tripleEnc t, blk))`. -/
noncomputable def sitesOp (y : List Bool) : List Bool :=
  [hdB (discardPrefix (discardPrefix (extractPrefix (discardPrefix y)))) ||
    hdB [hdB [hdB (extractPrefix (extractPrefix (discardPrefix y))) &&
      !hdB (extractPrefix (discardPrefix (extractPrefix (discardPrefix y))))] &&
      hdB (discardPrefix (discardPrefix y))]]

noncomputable def sitesOp_computes : PolyComputes sitesOp := by
  have hT := apB extractPrefix_computes discardPrefix_computes
  have hah := apB extractPrefix_computes hT
  have hbh := apB extractPrefix_computes (apB discardPrefix_computes hT)
  have hgh := apB discardPrefix_computes (apB discardPrefix_computes hT)
  have hblk := apB discardPrefix_computes discardPrefix_computes
  have h := bit2_computes (fun g q => g || q) hgh
    (bit2_computes (fun p b => p && b) (bit2_computes (fun a b => a && !b) hah hbh) hblk)
  exact h

theorem sitesOp_eq (c : List Bool) (t : Bool × Bool × Bool) (blk : List Bool) :
    sitesOp (pairBits (c, pairBits (tripleEnc t, blk))) =
      [t.2.2 || (t.1 && !t.2.1 && firstBit blk)] := by
  rw [firstBit_eq_hdB]
  simp only [sitesOp, tripleEnc, extractPrefix_pairBits, discardPrefix_pairBits, hdB_single]

/-- `unbalSites a bal big blks`, on `pairBits (a, pairBits (bal, pairBits (big, encode blks)))`. -/
noncomputable def unbalSitesM (x : List Bool) : List Bool :=
  concatWords (WordList.mapWith sitesOp (pairBits ([], WordList.Zip.run (pairBits
    (triplesM (pairBits (extractPrefix x, pairBits (extractPrefix (discardPrefix x),
      extractPrefix (discardPrefix (discardPrefix x))))),
     discardPrefix (discardPrefix (discardPrefix x)))))))

noncomputable def unbalSitesM_computes : PolyComputes unbalSitesM := by
  have h3 := apB triplesM_computes (extractPrefix_computes.pair
    ((apB extractPrefix_computes discardPrefix_computes).pair
      (apB extractPrefix_computes (apB discardPrefix_computes discardPrefix_computes))))
  have h := concatWords_computes (apB (WordList.mapWith_computes sitesOp_computes)
    ((const_computes []).pair (apB WordList.Zip.run_computes (h3.pair
      (apB discardPrefix_computes (apB discardPrefix_computes discardPrefix_computes))))))
  exact h

theorem unbalSitesM_eq (a bal big : List Bool) (blks : List (List Bool)) :
    unbalSitesM (pairBits (a, pairBits (bal, pairBits (big, WordList.encode blks)))) =
      unbalSites a bal big blks := by
  rw [unbalSitesM]
  simp only [extractPrefix_pairBits, discardPrefix_pairBits]
  rw [triplesM_eq, WordList.Zip.run_encode, zip_map_fst, WordList.mapWith_encode,
    concatWords_encode, List.map_map, map_zip_eq_zipWith]
  simp only [Function.comp_apply, sitesOp_eq]
  exact flatten_zipWith_single _ _ _

end KMeansRuntime.Branch

#print axioms KMeansRuntime.Branch.balRowM_computes
#print axioms KMeansRuntime.Branch.balRowM_eq
#print axioms KMeansRuntime.Branch.bigRowM_computes
#print axioms KMeansRuntime.Branch.bigRowM_eq
#print axioms KMeansRuntime.Branch.itemsM_eq
#print axioms KMeansRuntime.Branch.conflictOp_eq
#print axioms KMeansRuntime.Branch.selOp_eq
#print axioms KMeansRuntime.Branch.selBalM_computes
#print axioms KMeansRuntime.Branch.selBalM_eq
#print axioms KMeansRuntime.Branch.masksM_eq
#print axioms KMeansRuntime.Branch.erasedBalM_computes
#print axioms KMeansRuntime.Branch.erasedBalM_eq
#print axioms KMeansRuntime.Branch.triplesM_eq
#print axioms KMeansRuntime.Branch.fireRowW_eq
#print axioms KMeansRuntime.Branch.fireOp_eq
#print axioms KMeansRuntime.Branch.unbalFireM_computes
#print axioms KMeansRuntime.Branch.unbalFireM_eq
#print axioms KMeansRuntime.Branch.unbalSitesM_computes
#print axioms KMeansRuntime.Branch.unbalSitesM_eq
