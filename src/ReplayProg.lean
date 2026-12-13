import ReplayJet
import Gap

/-! # The straight-line program: generic soundness and its real value

`gaps` is written once over an abstract `Ops`. Any relation preserved by the
operations is preserved by the whole program (proved by running the program
on proof-carrying values). Over the reals the program computes exactly the four
tangent gaps `physicalGap` of the project. -/
namespace KReplay
open KMeansCentered KMeansKernel KMeansIntegerReplay

structure OpsRel {A B : Type} (R : A → B → Prop) (oa : Ops A) (ob : Ops B) : Prop where
  add : ∀ {a b x y}, R a x → R b y → R (oa.add a b) (ob.add x y)
  sub : ∀ {a b x y}, R a x → R b y → R (oa.sub a b) (ob.sub x y)
  mul : ∀ {a b x y}, R a x → R b y → R (oa.mul a b) (ob.mul x y)
  sq : ∀ {a x}, R a x → R (oa.sq a) (ob.sq x)
  pos : ∀ {a x}, R a x → R (oa.pos a) (ob.pos x)
  one : R oa.one ob.one
  four : R oa.four ob.four
  eight : R oa.eight ob.eight
  nine : R oa.nine ob.nine

structure InsRel {A B : Type} (R : A → B → Prop) (ia : Ins A) (ib : Ins B) : Prop where
  x : R ia.x ib.x
  v : R ia.v ib.v
  U : R ia.U ib.U
  Z : R ia.Z ib.Z
  W : R ia.W ib.W
  J0 : R ia.J0 ib.J0
  J1 : R ia.J1 ib.J1
  tau : R ia.tau ib.tau
  mE : R ia.mE ib.mE
  mF : R ia.mF ib.mF
  V : R ia.V ib.V
  V' : R ia.V' ib.V'
  t : R ia.t ib.t
  t' : R ia.t' ib.t'

def FourRel {A B : Type} (R : A → B → Prop) (a : Four A) (b : Four B) : Prop :=
  R a.g00 b.g00 ∧ R a.g01 b.g01 ∧ R a.g10 b.g10 ∧ R a.g11 b.g11

def sigOps {A B : Type} {R : A → B → Prop} {oa : Ops A} {ob : Ops B} (hR : OpsRel R oa ob) :
    Ops {p : A × B // R p.1 p.2} where
  add a b := ⟨(oa.add a.1.1 b.1.1, ob.add a.1.2 b.1.2), hR.add a.2 b.2⟩
  sub a b := ⟨(oa.sub a.1.1 b.1.1, ob.sub a.1.2 b.1.2), hR.sub a.2 b.2⟩
  mul a b := ⟨(oa.mul a.1.1 b.1.1, ob.mul a.1.2 b.1.2), hR.mul a.2 b.2⟩
  sq a := ⟨(oa.sq a.1.1, ob.sq a.1.2), hR.sq a.2⟩
  pos a := ⟨(oa.pos a.1.1, ob.pos a.1.2), hR.pos a.2⟩
  one := ⟨(oa.one, ob.one), hR.one⟩
  four := ⟨(oa.four, ob.four), hR.four⟩
  eight := ⟨(oa.eight, ob.eight), hR.eight⟩
  nine := ⟨(oa.nine, ob.nine), hR.nine⟩

def sigIns {A B : Type} {R : A → B → Prop} {ia : Ins A} {ib : Ins B} (h : InsRel R ia ib) :
    Ins {p : A × B // R p.1 p.2} :=
  ⟨⟨(ia.x, ib.x), h.x⟩, ⟨(ia.v, ib.v), h.v⟩, ⟨(ia.U, ib.U), h.U⟩, ⟨(ia.Z, ib.Z), h.Z⟩,
   ⟨(ia.W, ib.W), h.W⟩, ⟨(ia.J0, ib.J0), h.J0⟩, ⟨(ia.J1, ib.J1), h.J1⟩, ⟨(ia.tau, ib.tau), h.tau⟩,
   ⟨(ia.mE, ib.mE), h.mE⟩, ⟨(ia.mF, ib.mF), h.mF⟩, ⟨(ia.V, ib.V), h.V⟩, ⟨(ia.V', ib.V'), h.V'⟩,
   ⟨(ia.t, ib.t), h.t⟩, ⟨(ia.t', ib.t'), h.t'⟩⟩

theorem gaps_rel {A B : Type} {R : A → B → Prop} {oa : Ops A} {ob : Ops B} (hR : OpsRel R oa ob)
    (e f : Bool) {ia : Ins A} {ib : Ins B} (hI : InsRel R ia ib) :
    FourRel R (gaps oa e f ia) (gaps ob e f ib) := by
  cases e <;> cases f
  · exact ⟨(gaps (sigOps hR) false false (sigIns hI)).g00.2, (gaps (sigOps hR) false false (sigIns hI)).g01.2, (gaps (sigOps hR) false false (sigIns hI)).g10.2, (gaps (sigOps hR) false false (sigIns hI)).g11.2⟩
  · exact ⟨(gaps (sigOps hR) false true (sigIns hI)).g00.2, (gaps (sigOps hR) false true (sigIns hI)).g01.2, (gaps (sigOps hR) false true (sigIns hI)).g10.2, (gaps (sigOps hR) false true (sigIns hI)).g11.2⟩
  · exact ⟨(gaps (sigOps hR) true false (sigIns hI)).g00.2, (gaps (sigOps hR) true false (sigIns hI)).g01.2, (gaps (sigOps hR) true false (sigIns hI)).g10.2, (gaps (sigOps hR) true false (sigIns hI)).g11.2⟩
  · exact ⟨(gaps (sigOps hR) true true (sigIns hI)).g00.2, (gaps (sigOps hR) true true (sigIns hI)).g01.2, (gaps (sigOps hR) true true (sigIns hI)).g10.2, (gaps (sigOps hR) true true (sigIns hI)).g11.2⟩

/-! ## Real semantics -/

noncomputable def rops : Ops ℝ := ⟨(·+·), (·-·), (·*·), fun x => x*x, fun x => max 0 x, 1, 4, 8, 9⟩

noncomputable def pops : Ops (ℝ × ℝ) :=
  ⟨fun a b => (a.1+b.1, a.2+b.2), fun a b => (a.1-b.1, a.2-b.2), fun a b => (a.1*b.1, a.2*b.2),
   fun a => (a.1*a.1, a.2*a.2), fun a => (max 0 a.1, max 0 a.2), (1,1), (4,4), (8,8), (9,9)⟩

def Ins.fst (i : Ins (ℝ × ℝ)) : Ins ℝ :=
  ⟨i.x.1, i.v.1, i.U.1, i.Z.1, i.W.1, i.J0.1, i.J1.1, i.tau.1, i.mE.1, i.mF.1, i.V.1, i.V'.1, i.t.1, i.t'.1⟩
def Ins.snd (i : Ins (ℝ × ℝ)) : Ins ℝ :=
  ⟨i.x.2, i.v.2, i.U.2, i.Z.2, i.W.2, i.J0.2, i.J1.2, i.tau.2, i.mE.2, i.mF.2, i.V.2, i.V'.2, i.t.2, i.t'.2⟩

theorem gaps_pair (e f : Bool) (i : Ins (ℝ × ℝ)) :
    (gaps pops e f i).g00 = ((gaps rops e f i.fst).g00, (gaps rops e f i.snd).g00) ∧
    (gaps pops e f i).g01 = ((gaps rops e f i.fst).g01, (gaps rops e f i.snd).g01) ∧
    (gaps pops e f i).g10 = ((gaps rops e f i.fst).g10, (gaps rops e f i.snd).g10) ∧
    (gaps pops e f i).g11 = ((gaps rops e f i.fst).g11, (gaps rops e f i.snd).g11) := by
  cases e <;> cases f <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Real inputs of the program at a point `p` with rational tangencies. -/
noncomputable def realIns (p : Fin 4 → ℝ) (e f : Bool) (t t' : ℚ) : Ins ℝ :=
  let x := p 0
  let U := p 2
  let Z := p 3
  let W := 1 - U - Z
  let τ := 21/25 * KMeansClock.moment 1 x
  ⟨x, p 1, U, Z, W, KMeansClock.moment 0 x, KMeansClock.moment 1 x, τ,
   KMeansFrozen.multiplier e (U/W), KMeansFrozen.multiplier f (Z/W),
   1/(1-τ*t), 1/(1-τ*t'), t, t'⟩

private theorem row_real (e : Bool) (U Z W a P y τ t : ℝ) :
    row rops e U Z W a P y τ t (1/(1-τ*t)) =
      (endpoint e false U Z W t τ a P y, endpoint e true U Z W t τ a P y) := by
  cases e <;> simp only [row, rops, endpoint, factor, Bool.false_eq_true, ite_false, ite_true,
    one_div] <;> ext <;> simp only [] <;> ring

theorem real_gaps (p : Fin 4 → ℝ) (e f : Bool) (t t' : ℚ) (hx : 0 ≤ p 0) (ht : t ≤ 1) (ht' : t' ≤ 1) :
    (gaps rops e f (realIns p e f t t')).g00 = physicalGap p e f false false t t' ∧
    (gaps rops e f (realIns p e f t t')).g01 = physicalGap p e f false true t t' ∧
    (gaps rops e f (realIns p e f t t')).g10 = physicalGap p e f true false t t' ∧
    (gaps rops e f (realIns p e f t t')).g11 = physicalGap p e f true true t t' := by
  obtain ⟨_, _, lo, hi⟩ := KMeansClock.envelopes (p 0) hx
  have m := KMeansClock.moment_clocks (p 0)
  have nz (r : ℚ) (hr : r ≤ 1) : 1 - 21/25 * KMeansClock.moment 1 (p 0) * (r:ℝ) ≠ 0 := by
    rw [← m.2]
    have rt : (r:ℝ) ≤ 1 := by exact_mod_cast hr
    have s0 : 0 ≤ 21/25 * KMeansClock.slope (p 0) := by positivity
    have := mul_le_mul_of_nonneg_left rt s0
    linarith
  have A := row_real e (p 2) (p 3) (1 - p 2 - p 3)
    (1 + 8 * KMeansClock.value (p 0) + 2 * (4 * KMeansClock.slope (p 0)) * ((1 - p 0) * p 1))
    (4 * KMeansClock.slope (p 0)) (p 0 + (1 - p 0) * p 1) (21/25 * KMeansClock.slope (p 0)) t
  have B := row_real f (p 3) (p 2) (1 - p 2 - p 3)
    (1 + 8 * KMeansClock.value (p 0) + 2 * (4 * KMeansClock.slope (p 0)) * ((1 - p 0) * p 1))
    (4 * KMeansClock.slope (p 0)) (p 0 + (1 - p 0) * p 1) (21/25 * KMeansClock.slope (p 0)) t'
  have n1 := nz t ht
  have n2 := nz t' ht'
  rw [← m.2] at n1 n2
  simp only [physicalGap, realSlots]
  rw [← endpoint_eq_tangent _ _ _ _ _ _ _ _ _ _ n1, ← endpoint_eq_tangent _ _ _ _ _ _ _ _ _ _ n1,
    ← endpoint_eq_tangent _ _ _ _ _ _ _ _ _ _ n2, ← endpoint_eq_tangent _ _ _ _ _ _ _ _ _ _ n2]
  have hv : KMeansClock.moment 0 (p 0) = 1 - KMeansClock.value (p 0) := by rw [m.1]; ring
  have hs : KMeansClock.moment 1 (p 0) = KMeansClock.slope (p 0) := m.2.symm
  simp only [gaps, realIns, hv, hs]
  have ea : (rops.add (rops.add rops.one (rops.mul rops.eight (rops.sub rops.one (1 - KMeansClock.value (p 0)))))
      (rops.mul (rops.add (rops.mul rops.four (KMeansClock.slope (p 0))) (rops.mul rops.four (KMeansClock.slope (p 0))))
        (rops.mul (rops.sub rops.one (p 0)) (p 1)))) =
      1 + 8 * KMeansClock.value (p 0) + 2 * (4 * KMeansClock.slope (p 0)) * ((1 - p 0) * p 1) := by
    simp only [rops]; ring
  have ey : rops.add (p 0) (rops.mul (rops.sub rops.one (p 0)) (p 1)) = p 0 + (1 - p 0) * p 1 := by
    simp only [rops]
  have eP : rops.mul rops.four (KMeansClock.slope (p 0)) = 4 * KMeansClock.slope (p 0) := by
    simp only [rops]
  have eW : (1:ℝ) - p 2 - p 3 = 1 - p 2 - p 3 := rfl
  rw [ea, ey, eP, A, B]
  simp only [rops]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end KReplay
