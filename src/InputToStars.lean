import NearestPieces
import Bundles

/-! GP.1–GP.8 directly from the finite rational metric and a feasible
fractional opening vector. The facility coordinate of a piece label is
the original facility; the two rational endpoints distinguish pieces. -/
namespace KMeansGridInput
open KMeansNearestGrid KMeansNearestPieces KMeansPieces KMeansConcreteBundles KMeansGridBundles KMeansStarPlan
open scoped BigOperators
variable {X : Type*} [LinearOrder X]

def labelOrder : LinearOrder (Label X) :=
  @LinearOrder.lift' (Label X) (X ×ₗ (ℚ ×ₗ ℚ)) _
    (fun p => toLex (p.1,toLex p.2)) (fun _ _ h => h)

local instance : LinearOrder (Label X) := labelOrder

structure Setup (X : Type*) where
  facilities : Finset (Label X)
  unit : X → Finset (Label X)
  cost : X → ℚ
  floorCost : X → ℚ
  reps : Finset X
  bundle : X → Finset (Label X)
  owner : Label X → Option X

def prepare (C F : Finset X) (d : X → X → ℚ) (y : X → ℚ) (floor M δ : ℚ) : Setup X :=
  let v := fun j => value F y (fun i => (d j i)^2)
  let A := table F C y v
  let U := unitPieces F C y v
  let V := fun j => unitCost F y (fun i => (d j i)^2)
  let W := fun j => max (V j) floor
  let S := (representatives (C.sort (· ≤ ·)) W d M).toFinset
  let P := bundle S d U (fun s i => d s i.1) δ
  ⟨A,U,V,W,S,P,owner S P⟩

structure Geometry (C : Finset X) (d : X → X → ℚ) (M : ℚ) (b : Setup X) : Prop where
  reps_in : b.reps ⊆ C
  units_in : ∀ j,b.unit j ⊆ b.facilities
  bundle_in : ∀ s ∈ b.reps,pieces b.facilities b.owner (some s) ⊆ b.unit s
  maps : ∀ p,b.owner p ∈ b.reps.insertNone
  separation : ∀ s ∈ b.reps,∀ t ∈ b.reps,t≠s → M^2*b.floorCost s<(d s t)^2
  nearest : ∀ j ∈ C,∀ p ∈ b.unit j,∀ a ∈ b.facilities,a ∉ b.unit j → (d j p.1)^2≤(d j a.1)^2

theorem construct_with_geometry (C F : Finset X) (d : X → X → ℚ) (y : X → ℚ) (floor M δ γ : ℚ)
    (hy : ∀ i ∈ F,0≤y i) (full : 1≤∑ i ∈ F,y i) (hf : 0≤floor)
    (diag : ∀ i,d i i=0) (sym : ∀ i j,d i j=d j i) (nn : ∀ i j,0≤d i j)
    (tri : ∀ i j k,d i j≤d i k+d j k) (hδ : 0<δ) (hs : 2*δ<1) (hm : 0<M) :
    let b := prepare C F d y floor M δ
    let size := fun p : Label X => heft p.2
    Geometry C d M b ∧
    b.facilities.card≤F.card*(C.card+1) ∧ (∑ p ∈ b.facilities,size p)=∑ i ∈ F,y i ∧
    (∀ p ∈ b.facilities,0<size p) ∧
    (∀ j ∈ C, (∑ p ∈ b.unit j,size p)=1 ∧
      (∑ p ∈ b.unit j,(d j p.1)^2*size p)=b.cost j ∧
      ∃ s ∈ b.reps,b.floorCost s≤b.floorCost j ∧ (d s j)^2≤4*M^2*b.floorCost j) ∧
    (∀ s ∈ b.reps,pieces b.facilities b.owner (some s)=b.bundle s ∧
      deficit b.unit b.owner size s=1-∑ i ∈ b.bundle s,size i ∧
      0≤deficit b.unit b.owner size s ∧ deficit b.unit b.owner size s≤1/(δ*M)^2) ∧
    (∀ s ∈ b.reps,finiteSum b.facilities b.reps b.owner (fun e => if s ∈ targets b.reps b.unit b.owner e
      then wt b.unit b.owner size γ e else 0)=(1+γ)*deficit b.unit b.owner size s) ∧
    (b.reps.card:ℚ)+finiteSum b.facilities b.reps b.owner (fun e =>
      (flag e-(targets b.reps b.unit b.owner e).card)*wt b.unit b.owner size γ e)=
      (∑ i ∈ F,y i)-γ*∑ s ∈ b.reps,deficit b.unit b.owner size s := by
  let v := fun j => value F y (fun i => (d j i)^2)
  let A := table F C y v
  let U := unitPieces F C y v
  let V := fun j => unitCost F y (fun i => (d j i)^2)
  let W := fun j => max (V j) floor
  let l := representatives (C.sort (· ≤ ·)) W d M
  let S := l.toFinset
  let P := bundle S d U (fun s i => d s i.1) δ
  let π := owner S P
  let m := fun p : Label X => heft p.2
  have bounds := fun (j : X) (_ : j ∈ C) =>
    (allocation F y (fun i => (d j i)^2) hy full (fun _ _ => sq_nonneg _)).1
  obtain ⟨card,oldMass⟩ := table_size F C y v hy bounds
  obtain ⟨pos,units⟩ := nearest_piece_units F C y (fun j i => (d j i)^2) hy full (fun _ _ _ _ => sq_nonneg _)
  have wf (i : X) : 0≤W i := hf.trans (le_max_right _ _)
  obtain ⟨subset,spaced,found⟩ := representatives_spec (C.sort (· ≤ ·)) W d M diag wf
  have source (s : X) (hs : s ∈ S) : s ∈ C := (Finset.mem_sort _).mp (subset _ (List.mem_toFinset.mp hs))
  have splitSep (s : X) (qs : s ∈ S) (t : X) (qt : t ∈ S) (ne : t≠s) :
      M^2*W s<(d s t)^2 := by
    have old := (separation l W d M sym spaced s (List.mem_toFinset.mp qs) t (List.mem_toFinset.mp qt) ne).1
    nlinarith only [old,mul_nonneg (sq_nonneg M) (wf s)]
  have strict (s : X) (ms : s ∈ S) (t : X) (mt : t ∈ S) (ne : t≠s) : 0<d s t := by
    have ds := splitSep s ms t mt ne
    nlinarith only [ds,nn s t,mul_nonneg (sq_nonneg M) (wf s)]
  have sub (s : X) : U s ⊆ A := Finset.filter_subset _ _
  have ps (s : X) : P s ⊆ U s := by dsimp [P,bundle]; split <;> first | exact Finset.filter_subset _ _ | exact fun _ h => h
  have apart := distinct_bundles S d U (fun s p => d s p.1) δ hδ.le hs sym strict (fun s t p => tri s t p.1)
  obtain ⟨maps,owned⟩ := ownership A S P (fun s _ => (ps s).trans (sub s)) apart
  have contains (s : X) (qs : s ∈ S) : pieces A π (some s) ⊆ U s := by rw [show pieces A π (some s)=P s from owned s qs]; exact ps s
  have unit (s : X) (qs : s ∈ S) : ∑ p ∈ U s,m p=1 := (units s (source s qs)).1
  have dec (s : X) (qs : s ∈ S) := unit_deficit A S U π m (fun s _ => sub s) contains s qs (unit s qs)
  refine ⟨⟨fun _ h => source _ h,sub,contains,maps,splitSep,fun j hj => (units j hj).2.2⟩,card,oldMass,pos,?_,?_,?_,?_⟩
  · intro j hj
    obtain ⟨s,ms,good⟩ := found j ((Finset.mem_sort _).mpr hj)
    exact ⟨(units j hj).1,(units j hj).2.1,s,List.mem_toFinset.mpr ms,good⟩
  · intro s qs
    have bound := deficit_bound S d U (fun s p => d s p.1) δ M m W s
      (fun i hi => (pos i (sub s hi)).le) (unit s qs)
      (by
        calc
          (∑ p ∈ U s,m p*(d s p.1)^2) = ∑ p ∈ U s,(d s p.1)^2*m p := Finset.sum_congr rfl fun p _ => mul_comm _ _
          _ = V s := (units s (source s qs)).2.1
          _ ≤ W s := le_max_left _ _)
      (splitSep s qs) (strict s qs) hδ hm
    have eq := dec s qs
    rw [show pieces A π (some s)=P s from owned s qs] at eq
    exact ⟨owned s qs,eq,eq.symm ▸ bound⟩
  · exact fun s qs => target_supply A S U π m γ (fun s _ => sub s) (fun i _ => maps i) s qs
  · have eq := signed_identity A S U π m γ (fun s _ => sub s) contains unit (fun i _ => maps i)
    change (∑ p ∈ A,m p)=(∑ i ∈ F,y i) at oldMass
    rw [oldMass] at eq
    exact eq

theorem construct_stars (C F : Finset X) (d : X → X → ℚ) (y : X → ℚ) (floor M δ γ : ℚ)
    (hy : ∀ i ∈ F,0≤y i) (full : 1≤∑ i ∈ F,y i) (hf : 0≤floor)
    (diag : ∀ i,d i i=0) (sym : ∀ i j,d i j=d j i) (nn : ∀ i j,0≤d i j)
    (tri : ∀ i j k,d i j≤d i k+d j k) (hδ : 0<δ) (hs : 2*δ<1) (hm : 0<M) :
    let b := prepare C F d y floor M δ
    let size := fun p : Label X => heft p.2
    b.facilities.card≤F.card*(C.card+1) ∧ (∑ p ∈ b.facilities,size p)=∑ i ∈ F,y i ∧
    (∀ p ∈ b.facilities,0<size p) ∧
    (∀ j ∈ C, (∑ p ∈ b.unit j,size p)=1 ∧
      (∑ p ∈ b.unit j,(d j p.1)^2*size p)=b.cost j ∧
      ∃ s ∈ b.reps,b.floorCost s≤b.floorCost j ∧ (d s j)^2≤4*M^2*b.floorCost j) ∧
    (∀ s ∈ b.reps,pieces b.facilities b.owner (some s)=b.bundle s ∧
      deficit b.unit b.owner size s=1-∑ i ∈ b.bundle s,size i ∧
      0≤deficit b.unit b.owner size s ∧ deficit b.unit b.owner size s≤1/(δ*M)^2) ∧
    (∀ s ∈ b.reps,finiteSum b.facilities b.reps b.owner (fun e => if s ∈ targets b.reps b.unit b.owner e
      then wt b.unit b.owner size γ e else 0)=(1+γ)*deficit b.unit b.owner size s) ∧
    (b.reps.card:ℚ)+finiteSum b.facilities b.reps b.owner (fun e =>
      (flag e-(targets b.reps b.unit b.owner e).card)*wt b.unit b.owner size γ e)=
      (∑ i ∈ F,y i)-γ*∑ s ∈ b.reps,deficit b.unit b.owner size s :=
  (construct_with_geometry C F d y floor M δ γ hy full hf diag sym nn tri hδ hs hm).2

#print axioms construct_stars
end KMeansGridInput
