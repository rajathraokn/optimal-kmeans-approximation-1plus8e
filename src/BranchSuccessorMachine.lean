import ClaudeBranchRows

/-! Binary machines for the physical state update, for both kinds of sampled actions.
The threshold cap is read in binary; testing it against a row count never expands it in unary. -/
namespace KMeansRuntime.Branch

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic KMeansLP.FieldMachines

private abbrev Word := List Bool
private abbrev unary (n : ℕ) := List.replicate n true

private noncomputable def zipRows {u v : Word → Word} (op : Bool → Bool → Bool)
    (hu : PolyComputes u) (hv : PolyComputes v) :
    PolyComputes (fun x => List.zipWith op (u x) (v x)) := by
  simpa only [zipBits_eq] using apB (zipBits_computes op) (hu.pair hv)

private noncomputable def notBits {w : Word → Word} (hw : PolyComputes w) :
    PolyComputes (fun x => notRow (w x)) := by
  simpa only [mapBits_eq, notRow] using
    apB (mapBits_computes (fun _ b => !b)) ((const_computes []).pair hw)

private noncomputable def takeN {n : Word → ℕ} {w : Word → Word}
    (hn : PolyComputes (fun x => unary (n x))) (hw : PolyComputes w) :
    PolyComputes (fun x => (w x).take (n x)) := by
  simpa only [UnaryTake.takeWords, extractPrefix_pairBits, discardPrefix_pairBits,
    List.length_replicate] using apB UnaryTake.takeWords_computes (hn.pair hw)

private noncomputable def dropN {n : Word → ℕ} {w : Word → Word}
    (hn : PolyComputes (fun x => unary (n x))) (hw : PolyComputes w) :
    PolyComputes (fun x => (w x).drop (n x)) := by
  simpa only [dropWords, extractPrefix_pairBits, discardPrefix_pairBits, List.length_replicate]
    using dropWords_computes hn hw

private noncomputable def splitRows {n : Word → ℕ} {w : Word → Word}
    (hn : PolyComputes (fun x => unary (n x))) (hw : PolyComputes w) :
    PolyComputes (fun x => WordList.encode (chunks (n x) (w x))) := by
  simpa only [chunksM_eq, List.length_replicate] using apB chunksM_computes (hn.pair hw)

private noncomputable def countBits {w : Word → Word} (hw : PolyComputes w) :
    PolyComputes (fun x => (countRow (w x)).bits) := by
  simpa only [UnaryResources.lengthBits_eq, ones_eq, List.length_replicate] using
    apB UnaryResources.lengthBits_computes (apB ones_computes hw)

private noncomputable def recsBits {a : Word → Word} {rs : Word → List Word}
    (ha : PolyComputes a) (hr : PolyComputes (fun x => WordList.encode (rs x))) :
    PolyComputes (fun x => WordList.encode (recRows (a x) (rs x))) := by
  simpa only [recRowsM_eq] using apB recRowsM_computes (ha.pair hr)

private noncomputable def bigTest (x : Word) : Bool :=
  hdB (extractPrefix (discardPrefix x)) &&
    decide (value (extractPrefix x) ≤ countRow (discardPrefix (discardPrefix x)))

private noncomputable def bigTest_computes : PolyComputes (fun x => [bigTest x]) := by
  have ha := hdB_computes (apB extractPrefix_computes discardPrefix_computes)
  have hc := NatOps.le extractPrefix_computes (countBits (apB discardPrefix_computes discardPrefix_computes))
  simpa only [value_bits, bigTest, hdB_single] using bit2_computes (· && ·) ha hc

private noncomputable def bigBits {cap : Word → ℕ} {a : Word → Word} {rs : Word → List Word}
    (hc : PolyComputes (fun x => (cap x).bits)) (ha : PolyComputes a)
    (hr : PolyComputes (fun x => WordList.encode (rs x))) :
    PolyComputes (fun x => bigRow (cap x) (a x) (rs x)) := by
  have hz := apB WordList.Zip.run_computes ((explode_computes ha).pair hr)
  have h := concatWords_computes (apB (WordList.mapWith_computes bigTest_computes) (hc.pair hz))
  convert h using 1
  funext x
  rw [explode_eq, WordList.Zip.run_encode, zip_map_fst, WordList.mapWith_encode, concatWords_encode,
    List.map_map, map_zip_eq_zipWith]
  simp only [Function.comp_apply, bigTest, extractPrefix_pairBits, discardPrefix_pairBits,
    hdB_single, value_bits]
  exact (flatten_zipWith_single _ _ _).symm

/-- Apply the erasure/reset mask to the active bits and every client row;
if fewer than Δ active copies survive, restore the original state. -/
noncomputable def succCore_computes {n d : Word → ℕ} {w erased sites : Word → Word}
    (hn : PolyComputes (fun x => unary (n x))) (hd : PolyComputes (fun x => unary (d x)))
    (hw : PolyComputes w) (he : PolyComputes erased) (hs : PolyComputes sites) :
    PolyComputes (fun x => succCore (n x) (d x) (w x) (erased x) (sites x)) := by
  have hr : PolyComputes (fun x => spread (d x) (sites x)) := by
    simpa only [spreadM_eq, List.length_replicate] using apB spreadM_computes (hd.pair hs)
  have hv := zipRows (· || ·) (zipRows (· && ·) (takeN hn hw) (notBits he)) hr
  have hk := zipRows (· && ·) (notBits he) (notBits hr)
  have hold := splitRows hn (dropN hn hw)
  have hop := zipRows (· && ·) discardPrefix_computes extractPrefix_computes
  have hrows := concatWords_computes (apB (WordList.mapWith_computes hop) (hk.pair hold))
  have hdBin := apB UnaryResources.lengthBits_computes hd
  have htest := NatOps.le hdBin (countBits hv)
  have h := htest.cond (hv.append hrows) hw
  convert h using 1
  funext x
  simp only [UnaryResources.lengthBits_eq, List.length_replicate, value_bits, decide_eq_true_eq,
    succCore, andRow, orRow, WordList.mapWith_encode, concatWords_encode,
    discardPrefix_pairBits, extractPrefix_pairBits]
  rfl

/-- Every state read in `succBal` and every intermediate Boolean row is computed from words. -/
noncomputable def succBal_computes {m d cap : Word → ℕ} {w gw sample : Word → Word}
    (hn : PolyComputes (fun x => unary (m x * d x))) (hd : PolyComputes (fun x => unary (d x)))
    (hc : PolyComputes (fun x => (cap x).bits)) (hw : PolyComputes w)
    (hg : PolyComputes gw) (hp : PolyComputes sample) :
    PolyComputes (fun x => succBal (m x) (d x) (cap x) (w x) (gw x) (sample x)) := by
  have ha := takeN hn hw
  have hr := recsBits ha (splitRows hn hg)
  have hb := apB balRowM_computes (hd.pair (ha.pair hr))
  simp only [balRowM_eq] at hb
  have hbig := bigBits hc ha hr
  have hsel := apB selBalM_computes ((zipRows (· && ·) hp hb).pair hr)
  simp only [selBalM_eq] at hsel
  have he := apB erasedBalM_computes (hn.pair (hsel.pair hr))
  simp only [erasedBalM_eq] at he
  exact succCore_computes hn hd hw he (zipRows (· || ·) hbig hsel)

noncomputable def succUnbal_computes {m d cap : Word → ℕ} {w gw sample : Word → Word}
    (hn : PolyComputes (fun x => unary (m x * d x))) (hd : PolyComputes (fun x => unary (d x)))
    (hc : PolyComputes (fun x => (cap x).bits)) (hw : PolyComputes w)
    (hg : PolyComputes gw) (hp : PolyComputes sample) :
    PolyComputes (fun x => succUnbal (m x) (d x) (cap x) (w x) (gw x) (sample x)) := by
  have ha := takeN hn hw
  have hr := recsBits ha (splitRows hn hg)
  have hb := apB balRowM_computes (hd.pair (ha.pair hr))
  simp only [balRowM_eq] at hb
  have hbig := bigBits hc ha hr
  have hn1 : PolyComputes (fun x => unary (m x * d x + 1)) := by
    simpa only [List.replicate_succ, List.singleton_append] using (const_computes [true]).append hn
  have hbl := splitRows hn1 hp
  have hf := apB unbalFireM_computes (ha.pair (hb.pair (hbig.pair (hr.pair hbl))))
  simp only [unbalFireM_eq] at hf
  have hs := apB unbalSitesM_computes (ha.pair (hb.pair (hbig.pair hbl)))
  simp only [unbalSitesM_eq] at hs
  have hz : PolyComputes (fun x => List.replicate (m x * d x) false) := by
    simpa only [mapBits_eq, List.map_replicate] using
      apB (mapBits_computes (fun _ _ => false)) ((const_computes []).pair hn)
  have he := apB orRowsM_computes (hz.pair hf)
  simp only [orRowsM_eq] at he
  exact succCore_computes hn hd hw he hs

#print axioms succCore_computes
#print axioms succBal_computes
#print axioms succUnbal_computes

end KMeansRuntime.Branch
