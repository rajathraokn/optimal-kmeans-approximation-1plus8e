import ClockBounds
import KernelTube

/-! Exact Bernstein certificates for the two branches of the derivative at
q = 0. Coordinates x,v,t range over the unit cube. v and t represent the
two normalized radii, affinely mapped onto [969/1000,1031/1000]. -/
namespace KMeansTube
open KMeansClock KMeansFCI
noncomputable section

private def width : ℝ := 31/1000
private def coord (v : ℝ) : ℝ := (969+62*v)/1000

private def envelope (first : Bool) (x u z : ℝ) : ℝ :=
  (42/25)*slopeHi x*(2*u+z)*(u+z)-(2*u+z)^2+8*slopeHi x*(x+width)+
    (if first then (1+8*valueHi x+8*slopeHi x*width)*u^2 else z^2)

private def b2 (v a b c : ℝ) := (1-v)^2*a+2*v*(1-v)*b+v^2*c

private def b7 (x a b c d e f g h : ℝ) :=
  (1-x)^7*a+7*x*(1-x)^6*b+21*x^2*(1-x)^5*c+35*x^3*(1-x)^4*d+
  35*x^4*(1-x)^3*e+21*x^5*(1-x)^2*f+7*x^6*(1-x)*g+x^7*h

private def facilityTable (x v t : ℝ) :=
  b2 v
    (b2 t
      (b7 x 1343582385163200 1007869426804800 739576952041200 523865174393232
            349828493202888 209130952229560 95231162387925 2461688627475)
      (b7 x 1372196335003200 1042842032164800 780113380981200 569297768083632
            399590271526488 262736689211560 152262719654175 62554295091225)
      (b7 x 1401135764011200 1078302856276800 821280425809200 615486287141712
            450218773751208 317307530047960 210347059147425 123778026423975))
    (b2 t
      (b7 x 1405134170596800 1060531206235200 784207648618800 561206469772368
            380526729577512 233753257268440 114270964995825 16328793458775)
      (b7 x 1434500791012800 1096378536859200 825725600674800 607714568688528
            431447112026952 288591383341240 172600670132325 77778304774275)
      (b7 x 1464192890596800 1132714086235200 867874168618800 654978592972368
            483234218377512 344394613268440 231983157495825 140358940958775))
    (b2 t
      (b7 x 1469118912811200 1114813019476800 829730926609200 598785981029712
            410871937943208 257486205087960 131932704847425 28369354323975)
      (b7 x 1499238203803200 1151535075364800 872230401781200 646369585171632
            462950924518488 313556720251560 191560557854175 91175770491225)
      (b7 x 1529682973963200 1188745350004800 915360492841200 694709114681232
            515896634994888 370592339269560 252241193087925 155113311527475))

set_option maxHeartbeats 3200000 in
private theorem facility_identity (x v t : ℝ) :
    facilityTable x v t = -529200000000000*envelope true x (coord v) (coord t) := by
  unfold facilityTable b2 b7 envelope width coord valueHi slopeHi
  simp only [Bool.false_eq_true, if_false, if_true]
  ring

private theorem facility_bound (x v t : ℝ) (hx : 0 ≤ x) (hX : x ≤ 1)
    (hv : 0 ≤ v) (hV : v ≤ 1) (ht : 0 ≤ t) (hT : t ≤ 1) :
    envelope true x (coord v) (coord t) ≤ 0 := by
  have x' := sub_nonneg.mpr hX
  have v' := sub_nonneg.mpr hV
  have t' := sub_nonneg.mpr hT
  have h : 0 ≤ facilityTable x v t := by unfold facilityTable b2 b7; positivity
  linarith only [h, facility_identity x v t]

private def clientTable (x v t : ℝ) :=
  b2 v
    (b2 t
      (b7 x 140519775715200 134755847452800 132652410223200 133186985461152
            135638310969168 139475479098160 144306326974050 149811578770350)
      (b7 x 140201842939200 135073780228800 133526725357200 134550917070192
            137435161041528 141656725036360 146830154940675 152641511656725)
      (b7 x 139713033600000 135237110400000 134260677600000 135787016736000
            139115259024000 143731056880000 149255836650000 155381132550000))
    (b2 t
      (b7 x 150248518660800 145374802171200 144050300242800 145270338545808
            148327749902472 152703072243640 158013534959325 163947333643275)
      (b7 x 150005852942400 145780207473600 145022767688400 146741820677424
            150240460387416 155007557090920 160667177712975 166912957014825)
      (b7 x 149592310660800 146031010171200 145854872242800 148085470865808
            152036418782472 157205127843640 163222674209325 169788268393275))
    (b2 t
      (b7 x 160449206400000 156498249600000 155981162400000 157911725664000
            161597382576000 166530535120000 172338148350000 178716162450000)
      (b7 x 160281807739200 156991127428800 157051782157200 159490758318192
            163625953473528 168958258876360 175121605890675 181817476306725)
      (b7 x 159943532515200 157329402652800 157982039023200 160941959029152
            165537772281168 171279068538160 177806917174050 184828478170350))

set_option maxHeartbeats 3200000 in
private theorem client_identity (x v t : ℝ) :
    clientTable x v t = -52920000000000*envelope false x (coord v) (coord t) := by
  unfold clientTable b2 b7 envelope width coord valueHi slopeHi
  simp only [Bool.false_eq_true, if_false, if_true]
  ring

private theorem client_bound (x v t : ℝ) (hx : 0 ≤ x) (hX : x ≤ 1)
    (hv : 0 ≤ v) (hV : v ≤ 1) (ht : 0 ≤ t) (hT : t ≤ 1) :
    envelope false x (coord v) (coord t) ≤ 0 := by
  have x' := sub_nonneg.mpr hX
  have v' := sub_nonneg.mpr hV
  have t' := sub_nonneg.mpr hT
  have h : 0 ≤ clientTable x v t := by unfold clientTable b2 b7; positivity
  linarith only [h, client_identity x v t]

/-- The derivative sign required by the local checker, using the actual
integrals I(x), I'(x). The proof covers the whole outer box, including
x+w>1. Each of the two branches has a polynomial upper envelope. -/
theorem derivative_nonpositive (x w u z : ℝ) (hx : 0 ≤ x) (hX : x ≤ 1)
    (hw : 0 ≤ w) (hW : w ≤ 31/1000)
    (hu : |u-1| ≤ 31/1000) (hz : |z-1| ≤ 31/1000) :
    derivativeAtZero u z (21/25*KMeansClock.slope x) (1+8*value x+8*KMeansClock.slope x*w)
      (4*KMeansClock.slope x) (x+w) ≤ 0 := by
  obtain ⟨hI,hJ,hj,_⟩ := envelopes x hx
  obtain ⟨ul,uh⟩ := abs_le.mp hu
  obtain ⟨zl,zh⟩ := abs_le.mp hz
  let v := (1000*u-969)/62
  let t := (1000*z-969)/62
  have v0 : 0 ≤ v := by dsimp [v]; linarith
  have v1 : v ≤ 1 := by dsimp [v]; linarith
  have t0 : 0 ≤ t := by dsimp [t]; linarith
  have t1 : t ≤ 1 := by dsimp [t]; linarith
  have f := facility_bound x v t hx hX v0 v1 t0 t1
  have c := client_bound x v t hx hX v0 v1 t0 t1
  have uv : coord v = u := by dsimp [coord,v]; ring
  have zt : coord t = z := by dsimp [coord,t]; ring
  rw [uv,zt] at f c
  have u0 : 0 ≤ u := by linarith
  have z0 : 0 ≤ z := by linarith
  have jHi := hj.trans hJ
  have hsw := mul_le_mul hJ hW hw jHi
  have hxw := mul_le_mul hJ (add_le_add_right hW x) (add_nonneg hx hw) jHi
  have geom := mul_le_mul_of_nonneg_right hJ
    (show 0 ≤ (2*u+z)*(u+z) by positivity)
  have hopen : 1+8*value x+8*KMeansClock.slope x*w ≤ 1+8*valueHi x+8*slopeHi x*width := by
    dsimp [width]; linarith only [hI,hsw]
  have hcost := mul_le_mul_of_nonneg_right hopen (sq_nonneg u)
  unfold derivativeAtZero
  simp only [envelope, if_true, Bool.false_eq_true, if_false, width] at f c
  unfold width at hcost
  rcases le_total (z^2-(1+8*value x+8*KMeansClock.slope x*w)*u^2) 0 with h | h
  · rw [max_eq_left h]; linarith only [f,hcost,geom,hxw]
  · rw [max_eq_right h]; linarith only [c,geom,hxw]

/-- The complete local type-zero pair inequality at the manuscript clock.
All assumptions here are input ranges; there is no derivative oracle. -/
theorem explicit_tube_certificate (x w u z q q' : ℝ) (hx : 0 ≤ x) (hX : x ≤ 1)
    (hw : 0 ≤ w) (hW : w ≤ 31/1000) (hu : |u-1| ≤ 31/1000) (hz : |z-1| ≤ 31/1000)
    (hq : 0 ≤ q) (hQ : q ≤ 1) (hq' : 0 ≤ q') (hQ' : q' ≤ 1) :
    let τ := 21/25*KMeansClock.slope x
    let P := 4*KMeansClock.slope x
    let a := 1+8*value x+8*KMeansClock.slope x*w
    relaxed false u z q τ a P (x+w)+relaxed false z u q' τ a P (x+w) ≤
      2*(9+2*P*((x+w)-x)^2)+(f0 u*(z^2-1)+f0 z*(u^2-1)) := by
  obtain ⟨_,_,hj,hj1⟩ := envelopes x hx
  exact tube_pair_certificate u z q q' _ _ _ x (x+w) hu hz (by positivity)
    (by positivity) (by linarith) hq hQ hq' hQ'
    (derivative_nonpositive x w u z hx hX hw hW hu hz)
    (derivative_nonpositive x w z u hx hX hw hW hz hu)

#print axioms derivative_nonpositive
#print axioms explicit_tube_certificate
end
end KMeansTube
