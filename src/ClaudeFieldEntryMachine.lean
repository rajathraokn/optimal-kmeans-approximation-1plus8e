import ClaudeFieldEntry

/-!
# Machines for the entry words and the row blocks

OpenAI's pinned Lean 4.34.1 only. Polynomial-time machines, in lifted form, for the word
functions of `ClaudeFieldEntry`: from machines for the arguments to a machine for the function
applied to them. They are built from `PolyComputes.cond`, the head-bit and word-equality machines,
OpenAI's rational arithmetic, `WordList.Lookup`, `WordList.mapWith` and `WordList.Indices`.
-/

namespace KMeansLP.FieldMachines
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
open KMeansLP.QueryInput

/-- Composition with the composite written as a lambda, so that machine types stay beta-normal
and free of `Function.comp`. -/
private noncomputable def ap {f g : List Bool → List Bool} (hg : PolyComputes g)
    (hf : PolyComputes f) : PolyComputes (fun x => g (f x)) :=
  hf.comp hg

noncomputable def tail_lift {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x => (f x).tail) := by
  exact hf.comp tail_computes

noncomputable def Aword_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => Aword (f x) (g x)) := by
  have t1 := tail_lift hf
  have t2 := tail_lift t1
  have t3 := tail_lift t2
  have t4 := tail_lift t3
  have t5 := tail_lift t4
  have vt := tail_lift hg
  have hv := hdB_computes hg
  have z := const_computes zW
  have p := const_computes p1W
  have m := const_computes m1W
  have cY := hv.cond ((eqB_computes vt t5).cond m z) z
  have cX := hv.cond z ((eqB_computes vt t5).cond m z)
  have cU := hv.cond ((eqB_computes vt t4).cond p z) z
  have cB := hv.cond p z
  have cL := hv.cond ((eqB_computes vt (ap discardPrefix_computes t2)).cond m z)
    ((eqB_computes vt t2).cond p z)
  have cS := hv.cond z ((eqB_computes (ap extractPrefix_computes vt) t1).cond m z)
  have h4 := (hdB_computes t4).cond cY cX
  have h3 := (hdB_computes t3).cond h4 cU
  have h2 := (hdB_computes t2).cond h3 cB
  have h1 := (hdB_computes t1).cond h2 cL
  have h0 := (hdB_computes hf).cond h1 cS
  exact h0

noncomputable def rhsKWord_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => rhsKWord (f x) (g x)) := by
  have t1 := tail_lift hg
  have t2 := tail_lift t1
  have t3 := tail_lift t2
  have hK0 := ap extractPrefix_computes (ap discardPrefix_computes hf)
  have hK : PolyComputes (fun x => ctxK (f x)) := hK0
  have h3 := (hdB_computes t3).cond (const_computes zW) (const_computes p1W)
  have h2 := (hdB_computes t2).cond h3 hK
  have h1 := (hdB_computes t1).cond h2 (const_computes zW)
  have h0 := (hdB_computes hg).cond h1 (const_computes m1W)
  exact h0

noncomputable def distW_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => distW (f x) (g x)) := by
  have hD := ap discardPrefix_computes (ap discardPrefix_computes hf)
  have hN0 := ap extractPrefix_computes hD
  have hF0 := ap discardPrefix_computes hD
  have hN : PolyComputes (fun x => ctxN (f x)) := hN0
  have hF : PolyComputes (fun x => ctxFlat (f x)) := hF0
  have hm := NatOps.mul hN (ap extractPrefix_computes hg)
  have ha := NatOps.add hm (ap discardPrefix_computes hg)
  simp only [value_bits] at ha
  have h0 := ap WordList.Lookup.run_computes (ha.pair hF)
  exact h0

noncomputable def objWord_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => objWord (f x) (g x)) := by
  have hd := distW_computes hf (tail_lift hg)
  have hs := ap BinaryRational.mulWords_computes (hd.pair hd)
  have h0 := (hdB_computes hg).cond (const_computes zW) (ap BinaryRational.negWords_computes hs)
  exact h0

noncomputable def jointWord_computes {f g h : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) (hh : PolyComputes h) :
    PolyComputes (fun x => jointWord (f x) (g x) (h x)) := by
  have r1 := tail_lift hg
  have r2 := tail_lift r1
  have r3 := tail_lift r2
  have r4 := tail_lift r3
  have vt := tail_lift hh
  have hv := hdB_computes hh
  have z := const_computes zW
  have cG := hv.cond (rhsKWord_computes hf vt)
    (ap BinaryRational.negWords_computes (objWord_computes hf vt))
  have cN := hv.cond ((eqB_computes r4 vt).cond (const_computes m1W) z) z
  have cD2 := hv.cond (ap BinaryRational.negWords_computes (Aword_computes vt r3)) z
  have cD1 := hv.cond (Aword_computes vt r2) z
  have cP := hv.cond z (Aword_computes r1 vt)
  have h3 := (hdB_computes r3).cond cG cN
  have h2 := (hdB_computes r2).cond h3 cD2
  have h1 := (hdB_computes r1).cond h2 cD1
  have h0 := (hdB_computes hg).cond h1 cP
  exact h0

noncomputable def smWord_computes {f g h : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) (hh : PolyComputes h) :
    PolyComputes (fun x => smWord (f x) (g x) (h x)) := by
  have ct := tail_lift hh
  have h0 := (hdB_computes hh).cond
    ((eqB_computes hg ct).cond (const_computes p1W) (const_computes zW))
    (jointWord_computes hf hg ct)
  exact h0

noncomputable def srWord_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => srWord (f x) (g x)) := by
  have r1 := tail_lift hg
  have r2 := tail_lift r1
  have r3 := tail_lift r2
  have h2 := (hdB_computes r2).cond (const_computes zW)
    (ap BinaryRational.negWords_computes (objWord_computes hf r3))
  have h1 := (hdB_computes r1).cond h2 (objWord_computes hf r2)
  have h0 := (hdB_computes hg).cond h1 (rhsKWord_computes hf r1)
  exact h0

noncomputable def scaleWord_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => scaleWord (f x) (g x)) := by
  have hQ0 := ap extractPrefix_computes hf
  have hQ : PolyComputes (fun x => ctxQ (f x)) := hQ0
  have h0 := (ap extractPrefix_computes (ap BinaryRational.mulWords_computes (hQ.pair hg))).pair
    (const_computes [true])
  exact h0

noncomputable def entryWord_computes {f g h : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) (hh : PolyComputes h) :
    PolyComputes (fun x => entryWord (f x) (g x) (h x)) := by
  have h0 := scaleWord_computes hf (smWord_computes hf hg hh)
  exact h0

noncomputable def rhsWord_computes {f g : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) : PolyComputes (fun x => rhsWord (f x) (g x)) := by
  have h0 := scaleWord_computes hf (srWord_computes hf hg)
  exact h0

noncomputable def entryF_computes : PolyComputes entryF := by
  have h0 := entryWord_computes (ap extractPrefix_computes extractPrefix_computes)
    (ap discardPrefix_computes extractPrefix_computes) discardPrefix_computes
  exact h0

noncomputable def rowF_computes : PolyComputes rowF := by
  have e2 := ap extractPrefix_computes extractPrefix_computes
  have hin := (e2.pair discardPrefix_computes).pair
    (ap discardPrefix_computes extractPrefix_computes)
  have h0 := (ap (WordList.mapWith_computes entryF_computes) hin).pair
    (rhsWord_computes e2 discardPrefix_computes)
  exact h0

noncomputable def block1_computes {f g h : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) (hh : PolyComputes h) :
    PolyComputes (fun x => block1 (f x) (g x) (h x)) := by
  have h0 := ap (WordList.mapWith_computes rowF_computes) ((hf.pair hg).pair hh)
  exact h0

noncomputable def block2_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x => block2 (f x)) := by
  have hne := ap BinaryRational.negWords_computes discardPrefix_computes
  have hin := ap (WordList.mapWith_computes hne)
    ((const_computes []).pair (ap extractPrefix_computes discardPrefix_computes))
  have hrow : PolyComputes negRowF :=
    hin.pair (ap BinaryRational.negWords_computes
      (ap discardPrefix_computes discardPrefix_computes))
  have h0 := ap (WordList.mapWith_computes hrow) ((const_computes []).pair hf)
  exact h0

noncomputable def block3_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x => block3 (f x)) := by
  have hue : PolyComputes unitEntryF :=
    (eqB_computes extractPrefix_computes discardPrefix_computes).cond
      (const_computes (intWord (-1))) (const_computes (intWord 0))
  have hur : PolyComputes unitRowF :=
    (ap (WordList.mapWith_computes hue) (discardPrefix_computes.pair extractPrefix_computes)).pair
      (const_computes (intWord 0))
  have hI := ap WordList.Indices.run_computes hf
  have h0 := ap (WordList.mapWith_computes hur) (hI.pair hI)
  exact h0

noncomputable def rowWordsOf_computes {f g h : List Bool → List Bool} (hf : PolyComputes f)
    (hg : PolyComputes g) (hh : PolyComputes h) :
    PolyComputes (fun x => rowWordsOf (f x) (g x) (h x)) := by
  have b1 := block1_computes hf hg hh
  have h0 := (b1.append (block2_computes b1)).append (block3_computes hg)
  exact h0

end KMeansLP.FieldMachines
