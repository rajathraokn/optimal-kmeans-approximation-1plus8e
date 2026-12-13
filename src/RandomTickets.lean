import IntegerScores
import FiniteHistory
import OpenRandomTicketBits
namespace KMeansHistory
open scoped BigOperators

/-- Count integer tickets by their atom. The denominator is shared by
all the weights of this one conditional draw. -/
def ticketDen (l : Law σ) := ((l.atoms.map Prod.fst).map Rat.den).prod

def ticketCount (D : ℕ) (q : ℚ) := q.num.natAbs*(D/q.den)

def ticketTable (l : Law σ) : List (ℕ × σ) :=
  l.atoms.map fun x => (ticketCount (ticketDen l) x.1,x.2)

def ticketAt : List (ℕ × σ) → ℕ → Option σ
  | [], _ => none
  | (w,x)::xs, i => if i < w then some x else ticketAt xs (i-w)

theorem ticketDen_pos (l : Law σ) : 0 < ticketDen l := by
  have pos (qs : List ℚ) : 0 < (qs.map Rat.den).prod := by
    induction qs with
    | nil => decide
    | cons q qs ih => exact Nat.mul_pos q.pos ih
  exact pos _

theorem ticketDen_bits (l : Law σ) :
    ticketDen l ≤ 2^((l.atoms.map Prod.fst).map ratWord).flatten.length := den_product_fits _

private theorem scale_ticket (D : ℕ) (q : ℚ) (nn : 0 ≤ q) (divides : q.den ∣ D) :
    (ticketCount D q:ℚ) = D*q := by
  have de : ((D/q.den:ℕ):ℚ)*q.den = D := by exact_mod_cast Nat.div_mul_cancel divides
  have num : (q.num:ℚ) = q*q.den := (div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den:ℚ)≠0)).mp (Rat.num_div_den q)
  have ab : ((q.num.natAbs:ℕ):ℚ) = q.num := by
    have e : (q.num.natAbs:ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr nn)
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) e
  change ((q.num.natAbs*(D/q.den):ℕ):ℚ) = _
  rw [Nat.cast_mul,ab,num,←de]
  ring

private theorem table_scale (l : Law σ) {x : ℚ × σ} (hx : x ∈ l.atoms) :
    (ticketCount (ticketDen l) x.1:ℚ) = ticketDen l * x.1 :=
  scale_ticket _ _ (l.nonneg _ hx) (List.dvd_prod (List.mem_map_of_mem (List.mem_map_of_mem hx)))

private theorem table_sums (l : Law σ) (f : σ → ℝ) :
    ((ticketTable l).map (fun x => (x.1:ℝ)*f x.2)).sum =
      (ticketDen l:ℝ)*expect l f := by
  simp only [ticketTable,List.map_map,Function.comp_apply,expect,expList]
  rw [←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have eq : (ticketCount (ticketDen l) x.1:ℝ) = (ticketDen l:ℝ)*x.1 := by exact_mod_cast table_scale l hx
  change _*f x.2 = _*(_*f x.2)
  rw [←mul_assoc,eq]

theorem ticketTable_total (l : Law σ) : ((ticketTable l).map Prod.fst).sum = ticketDen l := by
  have h := table_sums l (fun _ => 1)
  simp only [mul_one,exp_const] at h
  have cast (xs : List (ℕ × σ)) : ((xs.map Prod.fst).sum:ℝ) = (xs.map (fun x => (x.1:ℝ))).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih]
  rw [←cast] at h
  exact_mod_cast h

private theorem ticket_sum (xs : List (ℕ × σ)) (f : Option σ → ℝ) :
    ∑ i ∈ Finset.range (xs.map Prod.fst).sum, f (ticketAt xs i) =
      (xs.map (fun x => (x.1:ℝ)*f (some x.2))).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨w,x⟩ := a
    simp only [List.map_cons,List.sum_cons,Finset.sum_range_add]
    have first : (∑ i ∈ Finset.range w, f (ticketAt ((w,x)::xs) i)) = w*f (some x) := by
      calc
        _ = ∑ _ ∈ Finset.range w, f (some x) := Finset.sum_congr rfl fun i hi => by
          simp [ticketAt,Finset.mem_range.mp hi]
        _ = _ := by simp
    rw [first]
    congr 1
    calc
      _ = ∑ i ∈ Finset.range (xs.map Prod.fst).sum, f (ticketAt xs i) :=
        Finset.sum_congr rfl fun i _ => by simp [ticketAt]
      _ = _ := ih

/-- A uniform valid ticket reproduces the given rational law, including
duplicate outcomes and atoms of weight zero. -/
theorem ticketAt_exact (l : Law σ) (f : Option σ → ℝ) :
    (∑ i ∈ Finset.range (ticketDen l), f (ticketAt (ticketTable l) i)) / (ticketDen l:ℝ)
      = expect l (fun x => f (some x)) := by
  have h := ticket_sum (ticketTable l) f
  rw [ticketTable_total,table_sums l (fun x => f (some x))] at h
  rw [h]
  field_simp [show (ticketDen l:ℝ) ≠ 0 by exact_mod_cast (ticketDen_pos l).ne']

/-- Use a fresh block after an out-of-range ticket. Each fair block
has at least one-half acceptance; the table scan visits at most its length. -/
def sampleBlock (l : Law σ) (ticket : ℕ) : Option σ := ticketAt (ticketTable l) ticket

theorem ticket_block_size (l : Law σ) :
    2^(Nat.log2 (ticketDen l)+1) ≤ 2*ticketDen l ∧ ticketDen l ≤ 2^(Nat.log2 (ticketDen l)+1) :=
  random_ticket_bits _ (ticketDen_pos l)

#print axioms ticketAt_exact
end KMeansHistory
