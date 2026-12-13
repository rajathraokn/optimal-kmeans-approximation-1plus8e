/-! # Integer replay of the centered interval evaluator (computational core)

This file mirrors `full-proof-audit/kernel/verify.cpp` operation by operation,
with one deliberate change: the clock enclosure at a dyadic point is widened by
one grid unit at the bottom (`f + [-1,1]` instead of `f + [0,1]`). It uses only
`Nat` arithmetic so that `decide +kernel` runs on GMP-accelerated literals.

Encoding. All quantities are integers at the grid scale `Q = 2^34`. An interval
`[l,h]` of integers is stored as the pair of naturals `L = K-l`, `H = K+h` with
`K = 2^100`. Truncated natural subtraction can only move `L` or `H` down, which
widens the represented interval, so every operation is sound without range
side conditions (see `ReplaySound.lean`). As long as no truncation happens, the
represented integers are exactly those of the C++ checker.

Nothing in this file is trusted: soundness is proved in `ReplaySound.lean`. -/
namespace KReplay

def K : Nat := 1267650600228229401496703205376      -- 2^100
def Q : Nat := 17179869184                           -- 2^34
def Q1 : Nat := Nat.sub Q 1
def QQ : Nat := Nat.mul Q Q
def KQ : Nat := Nat.mul K Q
def KK : Nat := Nat.mul K K
def KQKK : Nat := Nat.add KQ KK
def K2 : Nat := Nat.mul 2 K
def K12 : Nat := Nat.mul 12 K

/-- `ceil (x / Q)` for natural `x`. -/
@[inline] def cdivQ (x : Nat) : Nat := Nat.shiftRight (Nat.add x Q1) 34
@[inline] def shK (x : Nat) : Nat := Nat.shiftLeft x 100
@[inline] def nmin (a b : Nat) : Nat := cond (Nat.ble a b) a b
@[inline] def nmax (a b : Nat) : Nat := cond (Nat.ble a b) b a

/-- Encoded interval: represents `[K-L, H-K]` (grid units). -/
structure NI where
  L : Nat
  H : Nat
deriving Repr, DecidableEq

def NI.add (a b : NI) : NI := ⟨Nat.sub (Nat.add a.L b.L) K, Nat.sub (Nat.add a.H b.H) K⟩
def NI.sub (a b : NI) : NI := ⟨Nat.sub (Nat.add a.L b.H) K, Nat.sub (Nat.add a.H b.L) K⟩
def NI.neg (a : NI) : NI := ⟨a.H, a.L⟩

/-! Products. For encoded `a`, `b` with endpoints `l1 = K-a.L`, `h1 = a.H-K`, ...
`nXY` is `KQ - x*y` and `pXY` is `KQ + x*y` for the endpoint product `x*y`. -/
def nLL (a b : NI) : Nat := Nat.sub (Nat.add KQ (shK (Nat.add a.L b.L))) (Nat.add KK (Nat.mul a.L b.L))
def nLH (a b : NI) : Nat := Nat.sub (Nat.add KQKK (Nat.mul a.L b.H)) (shK (Nat.add a.L b.H))
def nHL (a b : NI) : Nat := Nat.sub (Nat.add KQKK (Nat.mul a.H b.L)) (shK (Nat.add a.H b.L))
def nHH (a b : NI) : Nat := Nat.sub (Nat.add KQ (shK (Nat.add a.H b.H))) (Nat.add KK (Nat.mul a.H b.H))
def pLL (a b : NI) : Nat := Nat.sub (Nat.add KQKK (Nat.mul a.L b.L)) (shK (Nat.add a.L b.L))
def pLH (a b : NI) : Nat := Nat.sub (Nat.add KQ (shK (Nat.add a.L b.H))) (Nat.add KK (Nat.mul a.L b.H))
def pHL (a b : NI) : Nat := Nat.sub (Nat.add KQ (shK (Nat.add a.H b.L))) (Nat.add KK (Nat.mul a.H b.L))
def pHH (a b : NI) : Nat := Nat.sub (Nat.add KQKK (Nat.mul a.H b.H)) (shK (Nat.add a.H b.H))

/-- Outward-rounded product `[floor(min p/Q), ceil(max p/Q)]` over the four
endpoint products `p`, as in the C++ `operator*`. -/
def NI.mulGen (a b : NI) : NI :=
  ⟨cdivQ (nmax (nmax (nLL a b) (nLH a b)) (nmax (nHL a b) (nHH a b))),
   cdivQ (nmax (nmax (pLL a b) (pLH a b)) (nmax (pHL a b) (pHH a b)))⟩

/-- Same result when both lower endpoints are nonnegative, with two products. -/
def NI.mul (a b : NI) : NI :=
  if Nat.ble a.L K && Nat.ble b.L K then ⟨cdivQ (nLL a b), cdivQ (pHH a b)⟩ else NI.mulGen a b

/-! Squares (C++ `square`): `sqN x = KQ - x^2`, `sqP x = KQ + x^2` where the
endpoint value is `x = K - L` (`sqNL`, `sqPL`) or `x = H - K` (`sqNH`, `sqPH`). -/
def sqNL (L : Nat) : Nat := Nat.sub (Nat.add KQ (Nat.mul 2 (Nat.mul K L))) (Nat.add KK (Nat.mul L L))
def sqPL (L : Nat) : Nat := Nat.sub (Nat.add KQKK (Nat.mul L L)) (Nat.mul 2 (Nat.mul L K))
def sqNH (H : Nat) : Nat := Nat.sub (Nat.add KQ (Nat.mul 2 (Nat.mul H K))) (Nat.add (Nat.mul H H) KK)
def sqPH (H : Nat) : Nat := Nat.sub (Nat.add KQKK (Nat.mul H H)) (Nat.mul 2 (Nat.mul H K))

def NI.sq (a : NI) : NI :=
  if Nat.blt a.H K then ⟨cdivQ (sqNH a.H), cdivQ (sqPL a.L)⟩
  else if Nat.blt K a.L then ⟨K, cdivQ (sqPH (nmax a.L a.H))⟩
  else ⟨cdivQ (sqNL a.L), cdivQ (sqPH a.H)⟩

/-- Reciprocal `[floor(Q^2/h), ceil(Q^2/l)]`; only used after checking `l > 0`. -/
def NI.inv (a : NI) : NI :=
  let l := Nat.sub K a.L
  let h := Nat.sub a.H K
  ⟨Nat.sub K (Nat.div QQ h), Nat.add K (Nat.div (Nat.sub (Nat.add QQ l) 1) l)⟩

def NI.pos (a : NI) : NI := ⟨nmin K a.L, nmax K a.H⟩
def NI.hull (a b : NI) : NI := ⟨nmax a.L b.L, nmax a.H b.H⟩
def NI.meet (a b : NI) : NI := ⟨nmin a.L b.L, nmin a.H b.H⟩
/-- `[floor(l/n), ceil(h/n)]` for `n ≥ 1`. -/
def NI.divint (a : NI) (n : Nat) : NI :=
  ⟨Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul n K) a.L) (Nat.sub n 1)) K) n,
   Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul n K) a.H) (Nat.sub n 1)) K) n⟩
/-- The point `[v,v]` for a natural `v ≤ K`. -/
def NI.pt (v : Nat) : NI := ⟨Nat.sub K v, Nat.add K v⟩
/-- The interval `[l,h]` for naturals. -/
def NI.ofNat (l h : Nat) : NI := ⟨Nat.sub K l, Nat.add K h⟩

def zero : NI := ⟨K, K⟩
def one : NI := NI.pt Q
/-- `h ≤ 0`. -/
def NI.nonpos (a : NI) : Bool := Nat.ble a.H K
/-- `l > 0`. -/
def NI.lpos (a : NI) : Bool := Nat.blt a.L K
/-- `max(-l,h)`, the largest magnitude. -/
def NI.absmax (a : NI) : Nat := Nat.sub (nmax a.L a.H) K

/-! ## Jets: value and four finite-difference coefficient intervals -/
structure J where
  v : NI
  d0 : NI
  d1 : NI
  d2 : NI
  d3 : NI

def J.lift (a : NI) : J := ⟨a, zero, zero, zero, zero⟩
def J.add (a b : J) : J := ⟨a.v.add b.v, a.d0.add b.d0, a.d1.add b.d1, a.d2.add b.d2, a.d3.add b.d3⟩
def J.sub (a b : J) : J := ⟨a.v.sub b.v, a.d0.sub b.d0, a.d1.sub b.d1, a.d2.sub b.d2, a.d3.sub b.d3⟩
def J.mul (a b : J) : J :=
  let av := a.v
  let bv := b.v
  ⟨av.mul bv, (a.d0.mul bv).add (av.mul b.d0), (a.d1.mul bv).add (av.mul b.d1),
    (a.d2.mul bv).add (av.mul b.d2), (a.d3.mul bv).add (av.mul b.d3)⟩
def J.sq (a : J) : J :=
  let t := a.v.add a.v
  ⟨a.v.sq, t.mul a.d0, t.mul a.d1, t.mul a.d2, t.mul a.d3⟩
def J.inv (a : J) : J :=
  let r := a.v.inv
  let g := r.sq.neg
  ⟨r, g.mul a.d0, g.mul a.d1, g.mul a.d2, g.mul a.d3⟩
def hz (a : NI) : NI := zero.hull a
def J.pos (a : J) : J :=
  if Nat.blt a.v.H K then J.lift a.v.pos
  else if Nat.blt a.v.L K then ⟨a.v.pos, a.d0, a.d1, a.d2, a.d3⟩
  else ⟨a.v.pos, hz a.d0, hz a.d1, hz a.d2, hz a.d3⟩

/-! ## The common straight-line program for the four tangent gaps -/
structure Ops (A : Type) where
  add : A → A → A
  sub : A → A → A
  mul : A → A → A
  sq : A → A
  pos : A → A
  one : A
  four : A
  eight : A
  nine : A

structure Ins (A : Type) where
  x : A
  v : A
  U : A
  Z : A
  W : A
  J0 : A
  J1 : A
  tau : A
  mE : A
  mF : A
  V : A
  V' : A
  t : A
  t' : A

structure Four (A : Type) where
  g00 : A
  g01 : A
  g10 : A
  g11 : A

def row {A : Type} (o : Ops A) (type : Bool) (U Z W a P y tau t V : A) : A × A :=
  let O := o.one
  let U2 := o.sq U
  let W2 := o.sq W
  let alpha := if type then o.sub O tau else O
  let K := o.mul alpha (o.add U Z)
  let base := o.add U (o.mul K V)
  let deriv := o.mul (o.mul (o.mul base K) tau) (o.sq V)
  let offset := o.mul (o.sub O t) (o.add deriv deriv)
  let edge0 := o.sub (o.sub (o.sq base) (o.pos (o.sub (o.sq Z) (o.mul a U2)))) (o.mul t offset)
  let line := o.add (o.mul a U2) (o.mul (o.mul (o.add P P) y) W2)
  let edge1 := o.add line (o.mul (o.sub O t) offset)
  if type then
    let correction := o.mul P (o.add W2 U2)
    (o.add edge0 correction, o.add edge1 (o.mul (o.sub O y) correction))
  else (edge0, edge1)

def gaps {A : Type} (o : Ops A) (e f : Bool) (i : Ins A) : Four A :=
  let O := o.one
  let w := o.mul (o.sub O i.x) i.v
  let y := o.add i.x w
  let Ic := o.sub O i.J0
  let P := o.mul o.four i.J1
  let a := o.add (o.add O (o.mul o.eight Ic)) (o.mul (o.add P P) w)
  let A := row o e i.U i.Z i.W a P y i.tau i.t i.V
  let B := row o f i.Z i.U i.W a P y i.tau i.t' i.V'
  let W2 := o.sq i.W
  let budget := o.add o.nine (o.mul (o.add P P) (o.sq w))
  let rhs := o.add (o.add (o.mul (o.add budget budget) W2) (o.mul i.mE (o.sub (o.sq i.Z) W2)))
    (o.mul i.mF (o.sub (o.sq i.U) W2))
  ⟨o.sub (o.add A.1 B.1) rhs, o.sub (o.add A.1 B.2) rhs, o.sub (o.add A.2 B.1) rhs,
    o.sub (o.add A.2 B.2) rhs⟩

def iops : Ops NI := ⟨NI.add, NI.sub, NI.mul, NI.sq, NI.pos, one, NI.pt (4*Q), NI.pt (8*Q), NI.pt (9*Q)⟩
def jops : Ops J := ⟨J.add, J.sub, J.mul, J.sq, J.pos, J.lift one, J.lift (NI.pt (4*Q)),
  J.lift (NI.pt (8*Q)), J.lift (NI.pt (9*Q))⟩

/-- `21/25` as in `divint(integer(21),25)`. -/
def c2125 : NI := (NI.pt (21*Q)).divint 25

/-! ## Clock moments: 16-term outward Horner evaluation plus remainder -/
def hornerStep (x : Nat) (k j : Nat) (f : NI) : NI :=
  (one.divint (k+j+1)).sub (((NI.pt x).mul f).divint (j+1))

def hornerLoop (x k : Nat) (n : Nat) (f : NI) : NI :=
  Nat.rec (motive := fun _ => NI → NI) (fun f => f) (fun j rec f => rec (hornerStep x k j f)) n f

/-- Enclosure of `J_k(x/Q)` (grid units): Horner value widened by one unit. -/
def moment (x k : Nat) : NI :=
  let f := hornerLoop x k 16 zero
  ⟨Nat.add f.L 1, Nat.add f.H 1⟩

structure M3 where
  m0 : NI
  m1 : NI
  m2 : NI

def moments (x : Nat) : M3 := ⟨moment x 0, moment x 1, moment x 2⟩

/-! ## Frozen multiplier table -/
structure Knot where
  r : NI
  v0 : NI
  v1 : NI
  s0 : NI
  s1 : NI

def Knot.val (k : Knot) (e : Bool) : NI := if e then k.v1 else k.v0
def Knot.slope (k : Knot) (e : Bool) : NI := if e then k.s1 else k.s0

/-- Encoding of a signed grid interval. -/
def enc (l h : Int) : NI := ⟨(K - l).toNat, (K + h).toNat⟩

/-- Integer enclosures of the 20 exact dyadic knots (from `knots.py`): position,
values for both types, and the slope of the segment starting at the knot. -/
def knotData : List (Int × Int × Int × Int × Int × Int × Int × Int × Int × Int) := [
(0,0,98097053040,98097053041,98097053040,98097053041,32641751449,32641751450,35218731827,35218731828),
(3435973836,3435973837,104625403330,104625403331,105140799406,105140799407,79886391705,79886391706,74732430950,74732430951),
(6871947673,6871947674,120602681671,120602681672,120087285596,120087285597,81604378624,81604378625,-30923764532,-30923764531),
(10307921510,10307921511,136923557396,136923557397,113902532689,113902532690,30923764531,30923764532,-8589934592,-8589934591),
(12025908428,12025908429,140015933849,140015933850,113043539230,113043539231,-29205777613,-29205777612,42949672959,42949672960),
(13743895347,13743895348,137095356088,137095356089,117338506526,117338506527,140874927308,140874927309,271441933107,271441933108),
(15461882265,15461882266,151182848819,151182848820,144482699837,144482699838,34359738367,34359738368,41231686041,41231686042),
(17179869184,17179869184,154618822656,154618822656,148605868441,148605868442,34359738367,34359738368,46385646796,46385646797),
(18897856102,18897856103,158054796492,158054796493,153244433121,153244433122,-25769803776,-25769803775,65283502899,65283502900),
(20615843020,20615843021,155477816115,155477816116,159772783411,159772783412,45812984490,45812984491,2290649224,2290649225),
(23192823398,23192823399,162349763788,162349763789,160116380794,160116380795,21761167633,21761167634,66428827511,66428827512),
(25769803776,25769803776,165613938933,165613938934,170080704921,170080704922,65283502899,65283502900,98956046499,98956046500),
(30064771072,30064771072,181934814658,181934814659,194819716546,194819716547,169049912770,169049912771,68719476736,68719476736),
(34359738368,34359738368,224197292851,224197292852,211999585730,211999585731,37795712204,37795712205,80745385164,80745385165),
(42949672960,42949672960,243095148953,243095148954,252372278312,252372278313,5153960755,5153960756,20272245637,20272245638),
(51539607552,51539607552,245672129331,245672129332,262508401131,262508401132,2920577761,2920577762,20272245637,20272245638),
(68719476736,68719476736,248592707092,248592707093,282780646768,282780646769,1374389534,1374389535,27144193310,27144193311),
(85899345920,85899345920,249967096627,249967096628,309924840079,309924840080,687194767,687194768,29463475650,29463475651),
(120259084288,120259084288,251341486161,251341486162,368851791380,368851791381,-30866498301,-30866498300,49478023249,49478023250),
(171798691840,171798691840,158741991260,158741991261,517285861130,517285861131,0,0,0,0)]

def mkKnot : Int × Int × Int × Int × Int × Int × Int × Int × Int × Int → Knot
  | (a,b,c,d,e,f,g,h,i,j) => ⟨enc a b, enc c d, enc e f, enc g h, enc i j⟩

/-- The table as literal encoded naturals (precomputed by `knots_eq`). -/
def knots : List Knot := knotData.map mkKnot

/-- Ratio `U/W` (grid units) clamped to `[0,11]`, outward. -/
def ratio (A W : NI) : NI :=
  let lo : Nat :=
    if Nat.ble W.H K then Nat.mul 11 Q
    else if Nat.ble (Nat.add (Nat.mul 11 W.H) A.L) K12 then Nat.mul 11 Q
    else if Nat.ble K A.L then 0
    else Nat.div (Nat.mul (Nat.sub K A.L) Q) (Nat.sub W.H K)
  let hi : Nat :=
    if Nat.ble K W.L then Nat.mul 11 Q
    else if Nat.ble K12 (Nat.add A.H (Nat.mul 11 W.L)) then Nat.mul 11 Q
    else Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.sub A.H K) Q) (Nat.sub K W.L)) 1) (Nat.sub K W.L)
  NI.ofNat lo hi

/-- Hull of values and slopes over all segments meeting `r`. -/
def walk (e : Bool) (r : NI) : List Knot → NI × NI → NI × NI
  | [], acc => acc
  | a :: rest, acc =>
    match rest with
    | [] => acc
    | b :: _ =>
      let acc' :=
        if Nat.blt (Nat.add a.r.L r.H) K2 then acc
        else if Nat.blt (Nat.add b.r.H r.L) K2 then acc
        else
          let loc : NI := ⟨nmin r.L a.r.L, nmin r.H b.r.H⟩
          let value := ((a.val e).add ((a.slope e).mul (loc.sub a.r))).meet ((a.val e).hull (b.val e))
          (acc.1.hull value, acc.2.hull (a.slope e))
      walk e r rest acc'

def lastKnot : Knot := mkKnot (171798691840,171798691840,158741991260,158741991261,517285861130,517285861131,0,0,0,0)
def emptyNI : NI := ⟨0, 0⟩

def multVS (e : Bool) (A W : NI) : NI × NI :=
  let r := ratio A W
  let start : NI × NI :=
    if Nat.blt (Nat.add lastKnot.r.L r.H) K2 then (emptyNI, emptyNI) else (lastKnot.val e, zero)
  walk e r knots start

/-- C++ `multiplier<I>`. Tail test: `r.hi ≥ knot19.lo`. -/
def multI (e : Bool) (A W : NI) : NI := (multVS e A W).1

/-- C++ `multiplier<Jet>`; `numIsU` says whether the numerator is coordinate 2. -/
def multJ (e : Bool) (A B W : NI) (numIsU : Bool) : J :=
  let vs := multVS e A W
  let s := vs.2
  if Nat.beq s.L K && Nat.beq s.H K then J.lift vs.1
  else
    let df := s.mul W.inv.sq
    let dA := df.mul (one.sub B)
    let dB := df.mul A
    if numIsU then ⟨vs.1, zero, zero, dA, dB⟩ else ⟨vs.1, zero, zero, dB, dA⟩

/-! ## Boxes, clocks and leaf tests -/
structure Box where
  xl : Nat
  xh : Nat
  vl : Nat
  vh : Nat
  ul : Nat
  uh : Nat
  zl : Nat
  zh : Nat
deriving Repr, DecidableEq

def mid (l h : Nat) : Nat := Nat.add l (Nat.div (Nat.sub h l) 2)

structure Clock where
  l : M3
  h : M3
  c : M3

def clockOf (b : Box) : Clock := ⟨moments b.xl, moments b.xh, moments (mid b.xl b.xh)⟩

def natIns (b : Box) (Cl Ch : M3) (e f : Bool) (t t' : Nat) : Ins NI × Bool :=
  let U := NI.ofNat b.ul b.uh
  let Z := NI.ofNat b.zl b.zh
  let W0 := (one.sub U).sub Z
  let W : NI := ⟨nmin W0.L K, W0.H⟩
  let J0 : NI := ⟨Ch.m0.L, Cl.m0.H⟩
  let J1 : NI := ⟨Ch.m1.L, Cl.m1.H⟩
  let tau := c2125.mul J1
  let d := one.sub (tau.mul (NI.pt t))
  let d' := one.sub (tau.mul (NI.pt t'))
  (⟨NI.ofNat b.xl b.xh, NI.ofNat b.vl b.vh, U, Z, W, J0, J1, tau, multI e U W, multI f Z W,
    d.inv, d'.inv, NI.pt t, NI.pt t'⟩, d.lpos && d'.lpos)

def jetIns (b : Box) (C : Clock) (e f : Bool) (t t' : Nat) : Ins J × Bool :=
  let Ub := NI.ofNat b.ul b.uh
  let Zb := NI.ofNat b.zl b.zh
  let x : J := ⟨NI.ofNat b.xl b.xh, one, zero, zero, zero⟩
  let v : J := ⟨NI.ofNat b.vl b.vh, zero, one, zero, zero⟩
  let U : J := ⟨Ub, zero, zero, one, zero⟩
  let Z : J := ⟨Zb, zero, zero, zero, one⟩
  let W := ((J.lift one).sub U).sub Z
  let J0 : J := ⟨⟨C.h.m0.L, C.l.m0.H⟩, ⟨C.l.m1.H, C.h.m1.L⟩, zero, zero, zero⟩
  let J1 : J := ⟨⟨C.h.m1.L, C.l.m1.H⟩, ⟨C.l.m2.H, C.h.m2.L⟩, zero, zero, zero⟩
  let tau := (J.lift c2125).mul J1
  let d := (J.lift one).sub (tau.mul (J.lift (NI.pt t)))
  let d' := (J.lift one).sub (tau.mul (J.lift (NI.pt t')))
  (⟨x, v, U, Z, W, J0, J1, tau, multJ e Ub Zb W.v true, multJ f Zb Ub W.v false, d.inv, d'.inv,
    J.lift (NI.pt t), J.lift (NI.pt t')⟩, d.v.lpos && d'.v.lpos && W.v.lpos)

def natTest (g : Four NI) : Bool := g.g00.nonpos && g.g01.nonpos && g.g10.nonpos && g.g11.nonpos

/-- Natural interval test on the whole box. -/
def natCheck (b : Box) (C : Clock) (e f : Bool) (t t' : Nat) : Bool :=
  let p := natIns b C.l C.h e f t t'
  p.2 && natTest (gaps iops e f p.1)

def centerBox (b : Box) : Box :=
  let x := mid b.xl b.xh
  let v := mid b.vl b.vh
  let u := mid b.ul b.uh
  let z := mid b.zl b.zh
  ⟨x, x, v, v, u, u, z, z⟩

def rad (l h : Nat) : Nat := let m := mid l h; nmax (Nat.sub m l) (Nat.sub h m)

/-- `c.hi*Q + Σ absmax(d_j) r_j ≤ 0`, or else the natural bound `n.hi ≤ 0`. -/
def cTest (n : NI) (g : J) (c : NI) (r0 r1 r2 r3 : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.mul c.H Q) (Nat.add (Nat.add (Nat.mul g.d0.absmax r0)
    (Nat.mul g.d1.absmax r1)) (Nat.add (Nat.mul g.d2.absmax r2) (Nat.mul g.d3.absmax r3)))) KQ
    || n.nonpos

/-- Centered test (requires `W.lo ≥ Q/512` as in the C++ checker). -/
def cenCheck (b : Box) (C : Clock) (e f : Bool) (t t' : Nat) : Bool :=
  let pn := natIns b C.l C.h e f t t'
  let pj := jetIns b C e f t t'
  let pc := natIns (centerBox b) C.c C.c e f t t'
  Nat.ble (Nat.add (Nat.mul 512 (Nat.add b.uh b.zh)) Q) (Nat.mul 512 Q) && pn.2 && pj.2 && pc.2 &&
    (let n := gaps iops e f pn.1
     let g := gaps jops e f pj.1
     let c := gaps iops e f pc.1
     let r0 := rad b.xl b.xh
     let r1 := rad b.vl b.vh
     let r2 := rad b.ul b.uh
     let r3 := rad b.zl b.zh
     cTest n.g00 g.g00 c.g00 r0 r1 r2 r3 && cTest n.g01 g.g01 c.g01 r0 r1 r2 r3 &&
     cTest n.g10 g.g10 c.g10 r0 r1 r2 r3 && cTest n.g11 g.g11 c.g11 r0 r1 r2 r3)

/-- Exterior of the ordered finite domain. -/
def extCheck (b : Box) (e f : Bool) : Bool :=
  Nat.ble Q (Nat.add b.ul b.zl) || (e == f && Nat.blt b.zh b.ul)

/-- The equality tube of type (0,0), as in the C++ `tube`. -/
def tubeCheck (b : Box) (e f : Bool) : Bool :=
  let Wl := Nat.sub Q (Nat.add b.uh b.zh)
  let Wh := Nat.sub Q (Nat.add b.ul b.zl)
  -- w.hi = ceil((Q - xl) * vh / Q) for x, v in [0,Q]
  let wh := cdivQ (Nat.mul (Nat.sub Q b.xl) b.vh)
  !e && !f && Nat.blt (Nat.add b.uh b.zh) Q && Nat.ble b.xl Q &&
    Nat.ble (Nat.mul wh 1000) (Nat.mul 31 Q) &&
    Nat.ble (Nat.mul 969 Wh) (Nat.mul 1000 b.ul) && Nat.ble (Nat.mul 1000 b.uh) (Nat.mul 1031 Wl) &&
    Nat.ble (Nat.mul 969 Wh) (Nat.mul 1000 b.zl) && Nat.ble (Nat.mul 1000 b.zh) (Nat.mul 1031 Wl)

/-! ## Tree data: preorder characters, as produced by `export_tree.py` -/
def digit (k : Nat) : Nat := Nat.sub k 33
def okDigit (k : Nat) : Bool := Nat.ble 33 k && Nat.ble k 96

/-- Tangent token: `Z` = 0, `O` = Q, `V` + four base-64 digits = n * 2^13. -/
def readTan : List Nat → Option (Nat × List Nat)
  | [] => none
  | c :: s =>
    if Nat.beq c 90 then some (0, s)
    else if Nat.beq c 79 then some (Q, s)
    else if Nat.beq c 86 then
      match s with
      | a :: b :: c :: d :: s =>
        if okDigit a && okDigit b && okDigit c && okDigit d then
          some (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (digit a) 64) (digit b)) 64)
            (digit c)) 64) (digit d)) 8192, s)
        else none
      | _ => none
    else none

def splitBox (b : Box) (axis : Nat) (right : Bool) : Box :=
  match axis with
  | 0 => let m := mid b.xl b.xh; if right then { b with xl := m } else { b with xh := m }
  | 1 => let m := mid b.vl b.vh; if right then { b with vl := m } else { b with vh := m }
  | 2 => let m := mid b.ul b.uh; if right then { b with ul := m } else { b with uh := m }
  | _ => let m := mid b.zl b.zh; if right then { b with zl := m } else { b with zh := m }

/-- Clock of a child: an `x` split computes two new midpoint moment triples. -/
def splitClock (b : Box) (C : Clock) (axis : Nat) (right : Bool) : Clock :=
  match axis with
  | 0 =>
    let m := mid b.xl b.xh
    if right then ⟨C.c, C.h, moments (mid m b.xh)⟩ else ⟨C.l, C.c, moments (mid b.xl m)⟩
  | _ => C

def leafCheck (e f : Bool) (b : Box) (C : Clock) (nat : Bool) (t t' : Nat) : Bool :=
  Nat.ble t Q && Nat.ble t' Q && (if nat then natCheck b C e f t t' else cenCheck b C e f t t')

/-- One step of the preorder walk; `rec` checks a subtree and returns the rest.
Tokens: 88 `X` exterior, 84 `T` tube, 77 `M` centered, 78 `N` natural, 65-68
`A`-`D` split on coordinate 0-3. -/
def step (e f : Bool) (rec : Box → Clock → List Nat → Option (List Nat))
    (b : Box) (C : Clock) : List Nat → Option (List Nat)
  | [] => none
  | c :: s =>
    if Nat.beq c 88 then (if extCheck b e f then some s else none)
    else if Nat.beq c 84 then (if tubeCheck b e f then some s else none)
    else if Nat.beq c 77 || Nat.beq c 78 then
      match readTan s with
      | none => none
      | some (t, s1) =>
        match readTan s1 with
        | none => none
        | some (t', s2) => if leafCheck e f b C (Nat.beq c 78) t t' then some s2 else none
    else if Nat.ble 65 c && Nat.blt c 69 then
      let axis := Nat.sub c 65
      match rec (splitBox b axis false) (splitClock b C axis false) s with
      | none => none
      | some s1 => rec (splitBox b axis true) (splitClock b C axis true) s1
    else none

/-- Depth-bounded check of a preorder tree. -/
def checkTree (e f : Bool) (fuel : Nat) : Box → Clock → List Nat → Option (List Nat) :=
  Nat.rec (motive := fun _ => Box → Clock → List Nat → Option (List Nat))
    (fun _ _ _ => none) (fun _ rec => step e f rec) fuel

/-- Accept a whole serialized subtree rooted at `b`. -/
def accepts (e f : Bool) (b : Box) (s : String) : Bool :=
  match checkTree e f 64 b (clockOf b) (s.toList.map Char.toNat) with
  | some [] => true
  | _ => false

/-- Skeleton walk: `H` marks a subtree proved separately; the hole boxes are
consumed in preorder from `holes`. -/
def stepSkel (e f : Bool)
    (rec : Box → Clock → List Nat × List Box → Option (List Nat × List Box))
    (b : Box) (C : Clock) : List Nat × List Box → Option (List Nat × List Box)
  | ([], _) => none
  | (c :: s, hs) =>
    if Nat.beq c 72 then
      match hs with
      | [] => none
      | h :: hs => if h == b then some (s, hs) else none
    else
      match step e f (fun _ _ _ => none) b C (c :: s) with
      | some s' => some (s', hs)
      | none =>
        if Nat.ble 65 c && Nat.blt c 69 then
          let axis := Nat.sub c 65
          match rec (splitBox b axis false) (splitClock b C axis false) (s, hs) with
          | none => none
          | some r => rec (splitBox b axis true) (splitClock b C axis true) r
        else none

def checkSkel (e f : Bool) (fuel : Nat) : Box → Clock → List Nat × List Box → Option (List Nat × List Box) :=
  Nat.rec (motive := fun _ => Box → Clock → List Nat × List Box → Option (List Nat × List Box))
    (fun _ _ _ => none) (fun _ rec => stepSkel e f rec) fuel

def acceptsSkel (e f : Bool) (b : Box) (s : String) (holes : List Box) : Bool :=
  match checkSkel e f 64 b (clockOf b) (s.toList.map Char.toNat, holes) with
  | some ([], []) => true
  | _ => false

def slabBox (i : Nat) : Box := ⟨Nat.mul i 536870912, Nat.mul (i+1) 536870912, 0, Q, 0, Q, 0, Q⟩

/-! ### Token-list entry points (added in the Lean 4.34.1 port)

On Lean 4.34.1 a `String` is a UTF-8 byte array, a string literal reaches the kernel as
`String.ofList` of its characters, and `String.toList` decodes the bytes again. Kernel reduction of
that round trip takes time and memory quadratic in the length (a 400-character literal already
needs 3 GB), so the shard and closing theorems of the 4.34.1 replay pass the token codes as a list
literal instead. These are `accepts` and `acceptsSkel` with the decoding step removed:
`accepts e f b s = acceptsN e f b (s.toList.map Char.toNat)` holds by `rfl`. -/

/-- `accepts` on the list of token codes. -/
def acceptsN (e f : Bool) (b : Box) (s : List Nat) : Bool :=
  match checkTree e f 64 b (clockOf b) s with
  | some [] => true
  | _ => false

/-- `acceptsSkel` on the list of token codes. -/
def acceptsSkelN (e f : Bool) (b : Box) (s : List Nat) (holes : List Box) : Bool :=
  match checkSkel e f 64 b (clockOf b) (s, holes) with
  | some ([], []) => true
  | _ => false

theorem accepts_eq_acceptsN (e f : Bool) (b : Box) (s : String) :
    accepts e f b s = acceptsN e f b (s.toList.map Char.toNat) := rfl

theorem acceptsSkel_eq_acceptsSkelN (e f : Bool) (b : Box) (s : String) (holes : List Box) :
    acceptsSkel e f b s holes = acceptsSkelN e f b (s.toList.map Char.toNat) holes := rfl

end KReplay
