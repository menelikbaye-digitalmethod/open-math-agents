import OMAStatements.S_oeis_a299898
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.List.Count
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace A299898

open OMA.S_oeis_a299898

/-- Upper bounds on edges and decreasing predecessors characterize the balls. -/
theorem mem_ball_iff
    (distance : Vertex → ℕ)
    (zero : ∀ v, distance v = 0 ↔ v = (3, 0, 0, 0))
    (step : ∀ u v, v ∈ neighbors u → distance v ≤ distance u + 1)
    (descend : ∀ v, distance v ≠ 0 →
      ∃ u, v ∈ neighbors u ∧ distance v = distance u + 1)
    (n : ℕ) (v : Vertex) : v ∈ ball n ↔ distance v ≤ n := by
  induction n generalizing v with
  | zero =>
    simpa [ball, Nat.le_zero] using (zero v).symm
  | succ n ih =>
    simp only [ball, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (old | ⟨u, hu, hv⟩)
      · exact Nat.le_succ_of_le ((ih v).1 old)
      · exact (step u v hv).trans (Nat.succ_le_succ ((ih u).1 hu))
    · intro bound
      by_cases old : distance v ≤ n
      · exact Or.inl ((ih v).2 old)
      · have positive : distance v ≠ 0 := by omega
        obtain ⟨u, hv, eq⟩ := descend v positive
        exact Or.inr ⟨u, (ih u).2 (by omega), hv⟩

theorem mem_shell_iff
    (distance : Vertex → ℕ)
    (zero : ∀ v, distance v = 0 ↔ v = (3, 0, 0, 0))
    (step : ∀ u v, v ∈ neighbors u → distance v ≤ distance u + 1)
    (descend : ∀ v, distance v ≠ 0 →
      ∃ u, v ∈ neighbors u ∧ distance v = distance u + 1)
    (n : ℕ) (v : Vertex) :
    v ∈ ball (n+1) \ ball n ↔ distance v = n+1 := by
  simp only [Finset.mem_sdiff, mem_ball_iff distance zero step descend]
  omega


end A299898

namespace A299898

open OMA.S_oeis_a299898

abbrev seed : Vertex := (3, 0, 0, 0)

abbrev Translation := ℤ × ℤ × ℤ

def translate (t : Translation) (v : Vertex) : Vertex :=
  (v.1, v.2.1 + t.1, v.2.2.1 + t.2.1, v.2.2.2 + t.2.2)

theorem mem_neighbors_translate (t : Translation) (u v : Vertex) :
    translate t v ∈ neighbors (translate t u) ↔ v ∈ neighbors u := by
  rcases t with ⟨tx, ty, tz⟩
  rcases u with ⟨ui, ux, uy, uz⟩
  rcases v with ⟨vi, vx, vy, vz⟩
  simp only [neighbors, List.mem_toFinset, List.mem_flatMap]
  apply exists_congr
  rintro ⟨i, j, dx, dy, dz⟩
  simp only [translate]
  by_cases hi : ui = i <;> by_cases hj : ui = j <;>
    simp [hi, hj, Prod.mk.injEq] <;> omega

/-- Conditions at a vertex expressed in terms of its incoming edges. -/
def BellmanAt (distance : Vertex → ℕ) (v : Vertex) : Prop :=
  (distance v = 0 ↔ v = seed) ∧
  (∀ u, v ∈ neighbors u → distance v ≤ distance u + 1) ∧
  (v ≠ seed → ∃ u, v ∈ neighbors u ∧ distance v = distance u + 1)

theorem bellman_of_translation (distance : Vertex → ℕ) {v w : Vertex}
    (notSeed : v ≠ seed) (reducedNotSeed : w ≠ seed)
    (shift : Vertex → Vertex) (offset : ℕ)
    (center : distance v = distance w + offset)
    (forward : ∀ u, v ∈ neighbors u →
      w ∈ neighbors (shift u) ∧ distance u = distance (shift u) + offset)
    (backward : ∀ q, w ∈ neighbors q →
      ∃ u, v ∈ neighbors u ∧ distance u = distance q + offset)
    (reduced : BellmanAt distance w) : BellmanAt distance v := by
  rcases reduced with ⟨hz, hstep, hdown⟩
  have nonzero : distance w ≠ 0 := fun h => reducedNotSeed (hz.mp h)
  refine ⟨⟨fun h => False.elim ?_, fun h => False.elim (notSeed h)⟩, ?_, ?_⟩
  · omega
  · intro u hu
    obtain ⟨edge, eq⟩ := forward u hu
    have bound := hstep (shift u) edge
    omega
  · intro _
    obtain ⟨q, edge, eq⟩ := hdown reducedNotSeed
    obtain ⟨u, hu, hdist⟩ := backward q edge
    exact ⟨u, hu, by omega⟩

/-- A finite check propagates if every other vertex reduces to a smaller one. -/
theorem bellman_of_reduction (distance : Vertex → ℕ) (rank : Vertex → ℕ)
    (base : Vertex → Prop)
    (checked : ∀ v, base v → BellmanAt distance v)
    (reduce : ∀ v, ¬ base v →
      ∃ w, rank w < rank v ∧ (BellmanAt distance w → BellmanAt distance v)) :
    ∀ v, BellmanAt distance v := by
  intro v
  induction v using WellFounded.induction (measure rank).wf with
  | h v ih =>
    by_cases hv : base v
    · exact checked v hv
    · obtain ⟨w, smaller, lift⟩ := reduce v hv
      exact lift (ih w smaller)


end A299898

namespace A299898

open OMA.S_oeis_a299898

def quadraticPart (n : ℕ) : ℚ := (11/7 : ℚ) * (n : ℚ)^2 - (13/63 : ℚ) * n + 31/42

def periodicPart (n : ℕ) : ℚ :=
  closedForm n - quadraticPart n + (if n = 0 then 1 else 0)

theorem closedForm_parts (n : ℕ) :
    closedForm n = quadraticPart n + periodicPart n - (if n = 0 then 1 else 0) := by
  unfold periodicPart
  ring

private theorem remQ_of_modEq {a b d : ℕ} (e : a ≡ b [MOD d]) : remQ a d = remQ b d :=
  congrArg (fun n : ℕ => (n : ℚ)) e

private theorem shift_modEq (n d : ℕ) (divides : d ∣ 504) : n+504 ≡ n [MOD d] :=
  Nat.add_modEq_left_iff.mpr divides

theorem periodicPart_step (n : ℕ) : periodicPart (n+504) = periodicPart n := by
  have h4 := shift_modEq n 4 (by decide)
  have h7 := shift_modEq n 7 (by decide)
  have h8 := shift_modEq n 8 (by decide)
  have h9 := shift_modEq n 9 (by decide)
  have rearrange7 : remQ (3*(n+504)^2+3*(n+504)+1) 7 = remQ (3*n^2+3*n+1) 7 :=
    remQ_of_modEq ((((h7.pow 2).mul_left 3).add (h7.mul_left 3)).add_right 1)
  have rearrange4 : remQ ((n+504)^2+(n+504)+2) 4 = remQ (n^2+n+2) 4 :=
    remQ_of_modEq (((h4.pow 2).add h4).add_right 2)
  have rearrange9 : remQ (7*(n+504)+4) 9 = remQ (7*n+4) 9 :=
    remQ_of_modEq ((h9.mul_left 7).add_right 4)
  have seven (k : ℕ) := remQ_of_modEq (h7.add_right k)
  have eight (k : ℕ) := remQ_of_modEq (h8.add_right k)
  have nine (k : ℕ) := remQ_of_modEq (h9.add_right k)
  unfold periodicPart closedForm quadraticPart
  simp only [rearrange7, rearrange4, rearrange9, seven, eight, nine,
    remQ_of_modEq h7, remQ_of_modEq h8, remQ_of_modEq h9]
  ring

theorem periodicPart_add_periods (n k : ℕ) : periodicPart (n+504*k) = periodicPart n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, periodicPart_step, ih]

theorem periodicPart_reduce (n : ℕ) : periodicPart n = periodicPart (n%504) := by
  conv_lhs => rw [← Nat.mod_add_div n 504]
  exact periodicPart_add_periods _ _


end A299898

namespace A299898

/-- The row represents `constant + ∑ i, coefficient i * x i ≥ 0`. -/
structure Row where
  constant : ℤ
  coefficient : Fin 3 → ℤ

def Row.value (r : Row) (x : Fin 3 → ℤ) : ℤ :=
  r.constant + ∑ i, r.coefficient i * x i

def Row.combine (p q : Row) (a b : ℤ) : Row :=
  ⟨a*p.constant + b*q.constant, fun i => a*p.coefficient i + b*q.coefficient i⟩

theorem Row.value_combine (p q : Row) (a b : ℤ) (x : Fin 3 → ℤ) :
    (p.combine q a b).value x = a * p.value x + b * q.value x := by
  simp only [value, combine, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  ring

/-- Keep rows independent of coordinate i and cancel i between opposite rows. -/
def eliminate (i : Fin 3) (rows : List Row) : List Row :=
  rows.filter (fun r => r.coefficient i == 0) ++
    (rows.filter (fun r => 0 < r.coefficient i)).flatMap fun p =>
      (rows.filter (fun r => r.coefficient i < 0)).map fun q =>
        p.combine q (-q.coefficient i) (p.coefficient i)

theorem eliminate_sound (i : Fin 3) (rows : List Row) (x : Fin 3 → ℤ)
    (feasible : ∀ r ∈ rows, 0 ≤ r.value x) :
    ∀ r ∈ eliminate i rows, 0 ≤ r.value x := by
  intro r hr
  simp only [eliminate, List.mem_append, List.mem_filter, List.mem_flatMap,
    List.mem_map, decide_eq_true_eq, beq_iff_eq] at hr
  rcases hr with ⟨hr, _⟩ | ⟨p, ⟨hp, pos⟩, q, ⟨hq, neg⟩, rfl⟩
  · exact feasible r hr
  · rw [Row.value_combine]
    exact add_nonneg (mul_nonneg (by omega) (feasible p hp))
      (mul_nonneg pos.le (feasible q hq))

def Row.contradictory (r : Row) : Bool :=
  decide (r.constant < 0) && (List.finRange 3).all fun i => r.coefficient i == 0

def refutes (rows : List Row) : Bool :=
  (eliminate 2 (eliminate 1 (eliminate 0 rows))).any Row.contradictory

theorem refutes_sound (rows : List Row) (checked : refutes rows = true)
    (x : Fin 3 → ℤ) : ¬ ∀ r ∈ rows, 0 ≤ r.value x := by
  intro feasible
  have valid := eliminate_sound 2 _ x (eliminate_sound 1 _ x (eliminate_sound 0 _ x feasible))
  obtain ⟨r, hr, bad⟩ := List.any_eq_true.mp checked
  simp [Row.contradictory, List.all_eq_true] at bad
  have hz : ∀ i, r.coefficient i = 0 := by
    intro i
    exact bad.2 i
  have neg : r.constant < 0 := bad.1
  have nonneg := valid r hr
  simp [Row.value, hz] at nonneg
  omega

def coordinate (i : Fin 3) : Row :=
  ⟨0, fun j => if i = j then 1 else 0⟩

@[simp] theorem coordinate_value (i : Fin 3) (x : Fin 3 → ℤ) :
    (coordinate i).value x = x i := by
  simp [coordinate, Row.value, ite_mul]

def Row.subFrom (r : Row) (c : ℤ) : Row :=
  ⟨c-r.constant, fun i => -r.coefficient i⟩

@[simp] theorem Row.value_subFrom (r : Row) (c : ℤ) (x : Fin 3 → ℤ) :
    (r.subFrom c).value x = c - r.value x := by
  simp only [subFrom, value, neg_mul, Finset.sum_neg_distrib]
  ring

def boundedViolationRows (upper lower : Fin 3 → Row) (i : Fin 3) (shared : Option (Fin 3)) : List Row :=
  (List.finRange 3).map coordinate ++ (List.finRange 3).map upper ++
    [⟨-4, (coordinate i).coefficient⟩] ++
    (shared.map fun j => (lower j).subFrom 1).toList

def violationRows (target : Fin 3 → Row) := boundedViolationRows target target

theorem bounded_large_coordinate_shared
    (target upperRows lowerRows : Fin 3 → Row) (i : Fin 3) (shared : Option (Fin 3))
    (certificate : refutes (boundedViolationRows upperRows lowerRows i shared) = true)
    (x : Fin 3 → ℤ) (sourceNonneg : ∀ k, 0 ≤ x k)
    (targetNonneg : ∀ k, 0 ≤ (target k).value x)
    (hi : ∀ k, (target k).value x ≤ (upperRows k).value x)
    (lo : ∀ k, (lowerRows k).value x ≤ (target k).value x)
    (large : 4 ≤ x i) :
    ∃ j, shared = some j ∧ 2 ≤ (target j).value x := by
  by_contra failed
  apply refutes_sound _ certificate x
  have upper : ∀ j, shared = some j → (target j).value x ≤ 1 := by
    intro j eq
    by_contra bad
    exact failed ⟨j, eq, by omega⟩
  intro r hr
  simp only [boundedViolationRows, List.mem_append, List.mem_map, List.mem_finRange,
    true_and, List.mem_singleton] at hr
  rcases hr with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | rfl) | last
  · simpa using sourceNonneg j
  · exact (targetNonneg j).trans (hi j)
  · have eq := coordinate_value i x
    simp only [coordinate, Row.value, zero_add] at eq
    change 0 ≤ -4 + ∑ j, (if i = j then 1 else 0) * x j
    omega
  · cases eq : shared with
    | none => simp [eq] at last
    | some j =>
      simp [eq] at last
      subst r
      simpa using sub_nonneg.mpr ((lo j).trans (upper j eq))

theorem large_coordinate_shared
    (target : Fin 3 → Row) (i : Fin 3) (shared : Option (Fin 3))
    (certificate : refutes (violationRows target i shared) = true)
    (x : Fin 3 → ℤ) (sourceNonneg : ∀ k, 0 ≤ x k)
    (targetNonneg : ∀ k, 0 ≤ (target k).value x) (large : 4 ≤ x i) :
    ∃ j, shared = some j ∧ 2 ≤ (target j).value x :=
  bounded_large_coordinate_shared target target target i shared certificate x
    sourceNonneg targetNonneg (fun _ => le_rfl) (fun _ => le_rfl) large


end A299898

namespace A299898

open OMA.S_oeis_a299898 PowerSeries Finset

/-- A ray of period d contributes one term in each degree divisible by d. -/
noncomputable def raySeries (d : ℕ) : Series :=
  PowerSeries.mk fun n => if d ∣ n then 1 else 0

theorem raySeries_cancel (d : ℕ) (positive : 0 < d) :
    (1 - (X : Series)^d) * raySeries d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one]
  simp only [raySeries, coeff_mk]
  by_cases enough : d ≤ n
  · rw [if_pos enough, if_neg (by omega : n ≠ 0)]
    have modEq : d ∣ n - d ↔ d ∣ n := by
      constructor
      · intro h
        have total := Nat.dvd_add h (dvd_refl d)
        rwa [Nat.sub_add_cancel enough] at total
      · exact fun h => Nat.dvd_sub h (dvd_refl d)
    rw [if_congr modEq rfl rfl, sub_self]
  · rw [if_neg enough, sub_zero]
    by_cases zero : n = 0
    · simp [zero]
    · have notDvd : ¬ d ∣ n := fun h => enough (Nat.le_of_dvd (Nat.pos_of_ne_zero zero) h)
      simp [notDvd, zero]

noncomputable def rayProduct : List ℕ → Series
  | [] => 1
  | d :: ds => raySeries d * rayProduct ds

noncomputable def rayDenominator : List ℕ → Series
  | [] => 1
  | d :: ds => (1 - (X : Series)^d) * rayDenominator ds

theorem rayProduct_cancel (ds : List ℕ) (positive : ∀ d ∈ ds, 0 < d) :
    rayDenominator ds * rayProduct ds = 1 := by
  induction ds with
  | nil => simp [rayDenominator, rayProduct]
  | cons d ds ih =>
    have tail := ih (fun p h => positive p (List.mem_cons_of_mem _ h))
    simp only [rayDenominator, rayProduct]
    calc
      _ = ((1 - (X : Series)^d) * raySeries d) * (rayDenominator ds * rayProduct ds) := by ring
      _ = 1 := by rw [raySeries_cancel d (positive d List.mem_cons_self), tail, one_mul]

def rayCount : List ℕ → ℕ → ℕ
  | [], n => if n = 0 then 1 else 0
  | d :: ds, n => ∑ k ∈ range (n+1), if d ∣ k then rayCount ds (n-k) else 0

theorem coeff_rayProduct (ds : List ℕ) (n : ℕ) :
    coeff n (rayProduct ds) = (rayCount ds n : ℚ) := by
  induction ds generalizing n with
  | nil => rw [rayProduct, coeff_one, rayCount]; split <;> simp
  | cons d ds ih =>
    rw [rayProduct, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, rayCount, Nat.cast_sum]
    apply sum_congr rfl
    intro k _
    rw [raySeries, coeff_mk, ih]
    split <;> simp_all

def weighted (ds xs : List ℕ) : ℕ := (List.zipWith (· * ·) ds xs).sum

def rayAssignments : List ℕ → ℕ → Finset (List ℕ)
  | [], n => if n = 0 then {[]} else ∅
  | d :: ds, n =>
    (range (n+1)).biUnion fun k =>
      if d ∣ k then (rayAssignments ds (n-k)).image (List.cons (k/d)) else ∅

theorem card_rayAssignments (ds : List ℕ) (n : ℕ) :
    (rayAssignments ds n).card = rayCount ds n := by
  induction ds generalizing n with
  | nil => simp [rayAssignments, rayCount]; split <;> simp
  | cons d ds ih =>
    rw [rayAssignments, rayCount, card_biUnion]
    · apply sum_congr rfl
      intro k _
      by_cases cert : d ∣ k
      · simp only [cert, if_true]
        rw [card_image_of_injective _ (by intro a b h; exact (List.cons.inj h).2), ih]
      · simp [cert]
    · intro j _ k _ ne
      refine disjoint_left.mpr (fun xs hj hk => ?_)
      by_cases hdj : d ∣ j
      · by_cases hdk : d ∣ k
        · simp only [if_pos hdj] at hj
          simp only [if_pos hdk] at hk
          obtain ⟨a, _, ea⟩ := mem_image.mp hj
          obtain ⟨b, _, eb⟩ := mem_image.mp hk
          have headEq : j/d = k/d := (List.cons.inj (ea.trans eb.symm)).1
          apply ne
          calc
            j = (j/d)*d := (Nat.div_mul_cancel hdj).symm
            _ = (k/d)*d := by rw [headEq]
            _ = k := Nat.div_mul_cancel hdk
        · simp [hdk] at hk
      · simp [hdj] at hj

theorem mem_rayAssignments (ds : List ℕ) (positive : ∀ d ∈ ds, 0 < d)
    (n : ℕ) (xs : List ℕ) :
    xs ∈ rayAssignments ds n ↔ xs.length = ds.length ∧ weighted ds xs = n := by
  induction ds generalizing n xs with
  | nil =>
    cases xs <;> by_cases h : n = 0 <;> simp [rayAssignments, weighted, h, eq_comm]
  | cons d ds ih =>
    have tail := fun p (h : p ∈ ds) => positive p (List.mem_cons_of_mem _ h)
    have hd : 0 < d := positive d List.mem_cons_self
    constructor
    · intro h
      obtain ⟨k, hk, member⟩ := mem_biUnion.mp h
      have bounded : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      by_cases cert : d ∣ k
      · rw [if_pos cert] at member
        obtain ⟨rest, mr, rfl⟩ := mem_image.mp member
        obtain ⟨len, mass⟩ := (ih tail _ _).mp mr
        refine ⟨by simp [len], ?_⟩
        change d*(k/d) + weighted ds rest = n
        rw [Nat.mul_comm d, Nat.div_mul_cancel cert, mass]
        omega
      · simp [cert] at member
    · intro h
      cases xs with
      | nil => simp at h
      | cons x xs =>
        have mass : d*x + weighted ds xs = n := by
          simpa [weighted] using h.2
        have le : d*x ≤ n := by omega
        refine mem_biUnion.mpr ⟨d*x, mem_range.mpr (Nat.lt_succ_of_le le), ?_⟩
        rw [if_pos (dvd_mul_right d x)]
        apply mem_image.mpr
        refine ⟨xs, (ih tail _ _).mpr ⟨by simpa using h.1, by omega⟩, ?_⟩
        simp [Nat.mul_div_cancel_left _ hd]

theorem coeff_shifted_rayProduct (ds : List ℕ) (start n : ℕ) :
    coeff n ((X : Series)^start * rayProduct ds) =
      if start ≤ n then ((rayAssignments ds (n-start)).card : ℚ) else 0 := by
  rw [coeff_X_pow_mul']
  split
  · rw [coeff_rayProduct, card_rayAssignments]
  · rfl


end A299898

namespace A299898

structure Vec where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq, BEq

def Vec.dot (a b : Vec) : ℤ := a.x*b.x + a.y*b.y + a.z*b.z

def Vec.cross (a b : Vec) : Vec :=
  ⟨a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x⟩

def Vec.scale (k : ℤ) (a : Vec) : Vec := ⟨k*a.x, k*a.y, k*a.z⟩

structure Ray where
  length : ℕ
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def Ray.vector (a : Ray) : Vec := ⟨a.x, a.y, a.z⟩

structure Cone where
  first : Ray
  second : Ray
  third : Ray

def Cone.ray (c : Cone) (i : Fin 3) : Ray := ![c.first, c.second, c.third] i

def Cone.determinant (c : Cone) : ℤ :=
  c.first.vector.dot (c.second.vector.cross c.third.vector)

def Cone.dual (c : Cone) (i : Fin 3) : Vec :=
  let a := c.first.vector
  let b := c.second.vector
  let d := c.third.vector
  (![b.cross d, d.cross a, a.cross b] i).scale c.determinant

def Cone.shared (a b : Cone) (i : Fin 3) : Option (Fin 3) :=
  (List.finRange 3).find? fun j => (a.ray i).vector == (b.ray j).vector

def targetRows (a b : Cone) (shift : Vec) (j : Fin 3) : Row :=
  let row := b.dual j
  ⟨row.dot shift, fun i => row.dot (a.ray i).vector⟩

def Vec.add (a b : Vec) : Vec := ⟨a.x+b.x, a.y+b.y, a.z+b.z⟩

def Cone.point (c : Cone) (coordinates : Fin 3 → ℤ) : Vec :=
  ((c.first.vector.scale (coordinates 0)).add
    (c.second.vector.scale (coordinates 1))).add
    (c.third.vector.scale (coordinates 2))

theorem targetRows_value (a b : Cone) (shift : Vec) (j : Fin 3)
    (coordinates : Fin 3 → ℤ) :
    (targetRows a b shift j).value coordinates =
      (b.dual j).dot ((a.point coordinates).add shift) := by
  simp [targetRows, Row.value, Fin.sum_univ_three, Cone.point, Cone.ray,
    Vec.dot, Vec.scale, Vec.add]
  ring

def cones : List Cone := [
  ⟨⟨9, (-1), 0, 0⟩, ⟨12, (-1), 0, (-1)⟩, ⟨16, (-1), (-1), 0⟩⟩,
  ⟨⟨9, (-1), 0, 0⟩, ⟨16, (-1), (-1), 0⟩, ⟨21, (-1), (-2), 1⟩⟩,
  ⟨⟨16, (-2), 1, (-1)⟩, ⟨9, (-1), 0, 0⟩, ⟨12, (-1), 0, (-1)⟩⟩,
  ⟨⟨9, (-1), 0, 0⟩, ⟨16, (-1), (-1), 1⟩, ⟨21, (-1), (-2), 1⟩⟩,
  ⟨⟨21, (-3), 2, (-1)⟩, ⟨16, (-2), 1, (-1)⟩, ⟨9, (-1), 0, 0⟩⟩,
  ⟨⟨9, (-1), 0, 0⟩, ⟨12, (-1), 0, 1⟩, ⟨16, (-1), (-1), 1⟩⟩,
  ⟨⟨21, (-3), 2, (-1)⟩, ⟨16, (-2), 1, 0⟩, ⟨9, (-1), 0, 0⟩⟩,
  ⟨⟨16, (-2), 1, 0⟩, ⟨9, (-1), 0, 0⟩, ⟨12, (-1), 0, 1⟩⟩,
  ⟨⟨12, (-1), 0, (-1)⟩, ⟨16, (-1), (-1), 0⟩, ⟨9, 0, (-1), 0⟩⟩,
  ⟨⟨16, (-1), (-1), 0⟩, ⟨21, (-1), (-2), 1⟩, ⟨9, 0, (-1), 0⟩⟩,
  ⟨⟨16, (-1), (-1), 1⟩, ⟨21, (-1), (-2), 1⟩, ⟨9, 0, (-1), 1⟩⟩,
  ⟨⟨12, (-1), 0, 1⟩, ⟨16, (-1), (-1), 1⟩, ⟨9, 0, (-1), 1⟩⟩,
  ⟨⟨16, (-2), 1, (-1)⟩, ⟨9, (-1), 1, (-1)⟩, ⟨12, (-1), 0, (-1)⟩⟩,
  ⟨⟨21, (-3), 2, (-1)⟩, ⟨16, (-2), 1, (-1)⟩, ⟨9, (-1), 1, (-1)⟩⟩,
  ⟨⟨21, (-3), 2, (-1)⟩, ⟨16, (-2), 1, 0⟩, ⟨9, (-1), 1, 0⟩⟩,
  ⟨⟨16, (-2), 1, 0⟩, ⟨9, (-1), 1, 0⟩, ⟨12, (-1), 0, 1⟩⟩,
  ⟨⟨12, (-1), 0, (-1)⟩, ⟨9, 0, (-1), 0⟩, ⟨16, 0, (-1), (-1)⟩⟩,
  ⟨⟨21, (-1), (-2), 1⟩, ⟨16, 0, (-2), 1⟩, ⟨9, 0, (-1), 0⟩⟩,
  ⟨⟨21, (-1), (-2), 1⟩, ⟨16, 0, (-2), 1⟩, ⟨9, 0, (-1), 1⟩⟩,
  ⟨⟨9, (-1), 1, (-1)⟩, ⟨12, (-1), 0, (-1)⟩, ⟨16, (-1), 1, (-2)⟩⟩,
  ⟨⟨12, (-1), 0, 1⟩, ⟨9, 0, (-1), 1⟩, ⟨16, 0, (-1), 2⟩⟩,
  ⟨⟨21, (-3), 2, (-1)⟩, ⟨16, (-2), 2, (-1)⟩, ⟨9, (-1), 1, (-1)⟩⟩,
  ⟨⟨21, (-3), 2, (-1)⟩, ⟨16, (-2), 2, (-1)⟩, ⟨9, (-1), 1, 0⟩⟩,
  ⟨⟨9, (-1), 1, 0⟩, ⟨12, (-1), 0, 1⟩, ⟨16, (-1), 1, 1⟩⟩,
  ⟨⟨9, 0, (-1), 0⟩, ⟨16, 0, (-1), (-1)⟩, ⟨21, 1, (-2), (-1)⟩⟩,
  ⟨⟨16, 0, (-2), 1⟩, ⟨9, 0, (-1), 0⟩, ⟨12, 1, (-2), 1⟩⟩,
  ⟨⟨16, 0, (-2), 1⟩, ⟨9, 0, (-1), 1⟩, ⟨12, 1, (-2), 1⟩⟩,
  ⟨⟨9, (-1), 1, (-1)⟩, ⟨16, (-1), 1, (-2)⟩, ⟨21, (-1), 2, (-3)⟩⟩,
  ⟨⟨9, 0, (-1), 1⟩, ⟨16, 0, (-1), 2⟩, ⟨21, 1, (-2), 3⟩⟩,
  ⟨⟨16, (-2), 2, (-1)⟩, ⟨9, (-1), 1, (-1)⟩, ⟨12, (-1), 2, (-1)⟩⟩,
  ⟨⟨16, (-2), 2, (-1)⟩, ⟨9, (-1), 1, 0⟩, ⟨12, (-1), 2, (-1)⟩⟩,
  ⟨⟨9, (-1), 1, 0⟩, ⟨16, (-1), 1, 1⟩, ⟨21, (-1), 2, 1⟩⟩,
  ⟨⟨12, (-1), 0, (-1)⟩, ⟨16, 0, (-1), (-1)⟩, ⟨9, 0, 0, (-1)⟩⟩,
  ⟨⟨12, (-1), 0, (-1)⟩, ⟨16, (-1), 1, (-2)⟩, ⟨9, 0, 0, (-1)⟩⟩,
  ⟨⟨12, (-1), 0, 1⟩, ⟨16, 0, (-1), 2⟩, ⟨9, 0, 0, 1⟩⟩,
  ⟨⟨12, (-1), 0, 1⟩, ⟨16, (-1), 1, 1⟩, ⟨9, 0, 0, 1⟩⟩,
  ⟨⟨9, 0, (-1), 0⟩, ⟨21, 1, (-2), (-1)⟩, ⟨16, 1, (-2), 0⟩⟩,
  ⟨⟨9, 0, (-1), 0⟩, ⟨16, 1, (-2), 0⟩, ⟨12, 1, (-2), 1⟩⟩,
  ⟨⟨16, 0, (-1), (-1)⟩, ⟨9, 0, 0, (-1)⟩, ⟨21, 1, (-2), (-1)⟩⟩,
  ⟨⟨9, 0, (-1), 1⟩, ⟨16, 1, (-2), 2⟩, ⟨12, 1, (-2), 1⟩⟩,
  ⟨⟨16, (-1), 1, (-2)⟩, ⟨21, (-1), 2, (-3)⟩, ⟨9, 0, 0, (-1)⟩⟩,
  ⟨⟨9, 0, (-1), 1⟩, ⟨21, 1, (-2), 3⟩, ⟨16, 1, (-2), 2⟩⟩,
  ⟨⟨9, (-1), 1, (-1)⟩, ⟨16, (-1), 2, (-2)⟩, ⟨21, (-1), 2, (-3)⟩⟩,
  ⟨⟨16, 0, (-1), 2⟩, ⟨9, 0, 0, 1⟩, ⟨21, 1, (-2), 3⟩⟩,
  ⟨⟨9, (-1), 1, (-1)⟩, ⟨12, (-1), 2, (-1)⟩, ⟨16, (-1), 2, (-2)⟩⟩,
  ⟨⟨16, (-1), 1, 1⟩, ⟨21, (-1), 2, 1⟩, ⟨9, 0, 0, 1⟩⟩,
  ⟨⟨9, (-1), 1, 0⟩, ⟨12, (-1), 2, (-1)⟩, ⟨16, (-1), 2, 0⟩⟩,
  ⟨⟨9, (-1), 1, 0⟩, ⟨16, (-1), 2, 0⟩, ⟨21, (-1), 2, 1⟩⟩,
  ⟨⟨21, 1, (-2), (-1)⟩, ⟨16, 1, (-2), 0⟩, ⟨9, 1, (-1), 0⟩⟩,
  ⟨⟨16, 1, (-2), 0⟩, ⟨12, 1, (-2), 1⟩, ⟨9, 1, (-1), 0⟩⟩,
  ⟨⟨9, 0, 0, (-1)⟩, ⟨21, 1, (-2), (-1)⟩, ⟨16, 1, (-1), (-1)⟩⟩,
  ⟨⟨16, 1, (-2), 2⟩, ⟨12, 1, (-2), 1⟩, ⟨9, 1, (-1), 1⟩⟩,
  ⟨⟨21, (-1), 2, (-3)⟩, ⟨9, 0, 0, (-1)⟩, ⟨16, 0, 1, (-2)⟩⟩,
  ⟨⟨16, 1, (-2), 2⟩, ⟨30, 2, (-3), 4⟩, ⟨21, 1, (-2), 3⟩⟩,
  ⟨⟨16, 1, (-2), 2⟩, ⟨30, 2, (-3), 4⟩, ⟨9, 1, (-1), 1⟩⟩,
  ⟨⟨16, (-1), 2, (-2)⟩, ⟨21, (-1), 2, (-3)⟩, ⟨9, 0, 1, (-1)⟩⟩,
  ⟨⟨9, 0, 0, 1⟩, ⟨21, 1, (-2), 3⟩, ⟨16, 1, (-1), 2⟩⟩,
  ⟨⟨12, (-1), 2, (-1)⟩, ⟨16, (-1), 2, (-2)⟩, ⟨9, 0, 1, (-1)⟩⟩,
  ⟨⟨21, (-1), 2, 1⟩, ⟨9, 0, 0, 1⟩, ⟨16, 0, 1, 1⟩⟩,
  ⟨⟨12, (-1), 2, (-1)⟩, ⟨16, (-1), 2, 0⟩, ⟨9, 0, 1, 0⟩⟩,
  ⟨⟨16, (-1), 2, 0⟩, ⟨21, (-1), 2, 1⟩, ⟨9, 0, 1, 0⟩⟩,
  ⟨⟨9, 0, 0, (-1)⟩, ⟨16, 1, (-1), (-1)⟩, ⟨12, 1, 0, (-1)⟩⟩,
  ⟨⟨9, 0, 0, (-1)⟩, ⟨16, 0, 1, (-2)⟩, ⟨12, 1, 0, (-1)⟩⟩,
  ⟨⟨9, 0, 0, 1⟩, ⟨16, 1, (-1), 2⟩, ⟨12, 1, 0, 1⟩⟩,
  ⟨⟨9, 0, 0, 1⟩, ⟨16, 0, 1, 1⟩, ⟨12, 1, 0, 1⟩⟩,
  ⟨⟨21, 1, (-2), (-1)⟩, ⟨16, 1, (-1), (-1)⟩, ⟨9, 1, (-1), 0⟩⟩,
  ⟨⟨12, 1, (-2), 1⟩, ⟨9, 1, (-1), 0⟩, ⟨16, 2, (-2), 1⟩⟩,
  ⟨⟨12, 1, (-2), 1⟩, ⟨9, 1, (-1), 1⟩, ⟨16, 2, (-2), 1⟩⟩,
  ⟨⟨21, (-1), 2, (-3)⟩, ⟨16, 0, 1, (-2)⟩, ⟨9, 0, 1, (-1)⟩⟩,
  ⟨⟨16, 1, (-1), 2⟩, ⟨30, 2, (-3), 4⟩, ⟨21, 1, (-2), 3⟩⟩,
  ⟨⟨16, 1, (-1), 2⟩, ⟨30, 2, (-3), 4⟩, ⟨9, 1, (-1), 1⟩⟩,
  ⟨⟨12, (-1), 2, (-1)⟩, ⟨9, 0, 1, (-1)⟩, ⟨16, 0, 2, (-1)⟩⟩,
  ⟨⟨12, (-1), 2, (-1)⟩, ⟨9, 0, 1, 0⟩, ⟨16, 0, 2, (-1)⟩⟩,
  ⟨⟨21, (-1), 2, 1⟩, ⟨16, 0, 1, 1⟩, ⟨9, 0, 1, 0⟩⟩,
  ⟨⟨16, 1, (-1), (-1)⟩, ⟨12, 1, 0, (-1)⟩, ⟨9, 1, (-1), 0⟩⟩,
  ⟨⟨9, 1, (-1), 0⟩, ⟨16, 2, (-2), 1⟩, ⟨21, 3, (-2), 1⟩⟩,
  ⟨⟨9, 1, (-1), 1⟩, ⟨16, 2, (-2), 1⟩, ⟨21, 3, (-2), 1⟩⟩,
  ⟨⟨16, 0, 1, (-2)⟩, ⟨9, 0, 1, (-1)⟩, ⟨12, 1, 0, (-1)⟩⟩,
  ⟨⟨16, 1, (-1), 2⟩, ⟨12, 1, 0, 1⟩, ⟨9, 1, (-1), 1⟩⟩,
  ⟨⟨9, 0, 1, (-1)⟩, ⟨16, 0, 2, (-1)⟩, ⟨21, 1, 2, (-1)⟩⟩,
  ⟨⟨9, 0, 1, 0⟩, ⟨16, 0, 2, (-1)⟩, ⟨21, 1, 2, (-1)⟩⟩,
  ⟨⟨16, 0, 1, 1⟩, ⟨9, 0, 1, 0⟩, ⟨12, 1, 0, 1⟩⟩,
  ⟨⟨12, 1, 0, (-1)⟩, ⟨9, 1, (-1), 0⟩, ⟨16, 2, (-1), 0⟩⟩,
  ⟨⟨9, 1, (-1), 0⟩, ⟨16, 2, (-1), 0⟩, ⟨21, 3, (-2), 1⟩⟩,
  ⟨⟨9, 1, (-1), 1⟩, ⟨16, 2, (-1), 1⟩, ⟨21, 3, (-2), 1⟩⟩,
  ⟨⟨12, 1, 0, 1⟩, ⟨9, 1, (-1), 1⟩, ⟨16, 2, (-1), 1⟩⟩,
  ⟨⟨9, 0, 1, (-1)⟩, ⟨16, 1, 1, (-1)⟩, ⟨12, 1, 0, (-1)⟩⟩,
  ⟨⟨9, 0, 1, (-1)⟩, ⟨21, 1, 2, (-1)⟩, ⟨16, 1, 1, (-1)⟩⟩,
  ⟨⟨9, 0, 1, 0⟩, ⟨21, 1, 2, (-1)⟩, ⟨16, 1, 1, 0⟩⟩,
  ⟨⟨9, 0, 1, 0⟩, ⟨16, 1, 1, 0⟩, ⟨12, 1, 0, 1⟩⟩,
  ⟨⟨12, 1, 0, (-1)⟩, ⟨9, 1, 0, 0⟩, ⟨16, 2, (-1), 0⟩⟩,
  ⟨⟨9, 1, 0, 0⟩, ⟨16, 2, (-1), 0⟩, ⟨21, 3, (-2), 1⟩⟩,
  ⟨⟨16, 1, 1, (-1)⟩, ⟨12, 1, 0, (-1)⟩, ⟨9, 1, 0, 0⟩⟩,
  ⟨⟨9, 1, 0, 0⟩, ⟨16, 2, (-1), 1⟩, ⟨21, 3, (-2), 1⟩⟩,
  ⟨⟨21, 1, 2, (-1)⟩, ⟨16, 1, 1, (-1)⟩, ⟨9, 1, 0, 0⟩⟩,
  ⟨⟨12, 1, 0, 1⟩, ⟨9, 1, 0, 0⟩, ⟨16, 2, (-1), 1⟩⟩,
  ⟨⟨21, 1, 2, (-1)⟩, ⟨16, 1, 1, 0⟩, ⟨9, 1, 0, 0⟩⟩,
  ⟨⟨16, 1, 1, 0⟩, ⟨12, 1, 0, 1⟩, ⟨9, 1, 0, 0⟩⟩
]

def shifts : List Vec :=
  [⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨-1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, -1, 0⟩,
    ⟨0, 0, 1⟩, ⟨0, 0, -1⟩, ⟨1, -1, 0⟩, ⟨-1, 1, 0⟩,
    ⟨1, -1, 1⟩, ⟨-1, 1, -1⟩, ⟨0, 1, -1⟩, ⟨0, -1, 1⟩]

def archived_shifts_checked :
    OMA.S_oeis_a299898.edges.all (fun (_, _, x, y, z) =>
      shifts.contains ⟨x, y, z⟩ && shifts.contains ⟨-x, -y, -z⟩) = true := by
  decide +kernel

def checkPair (a b : Cone) : Bool :=
  shifts.all fun shift => (List.finRange 3).all fun i =>
    refutes (violationRows (targetRows a b shift) i (a.shared b i))

def cone_data_valid :
    cones.all (fun c => (c.determinant == 1 || c.determinant == -1) &&
      (List.finRange 3).all (fun i => 0 < (c.ray i).length)) = true := by
  decide +kernel

theorem checked_pair_large_coordinate
    (a b : Cone) (checked : checkPair a b = true)
    (shift : Vec) (shiftMem : shift ∈ shifts) (i : Fin 3)
    (coordinates : Fin 3 → ℤ) (sourceNonneg : ∀ k, 0 ≤ coordinates k)
    (targetNonneg : ∀ k, 0 ≤ (targetRows a b shift k).value coordinates)
    (large : 4 ≤ coordinates i) :
    ∃ j, a.shared b i = some j ∧ 2 ≤ (targetRows a b shift j).value coordinates := by
  have cases := List.all_eq_true.mp (List.all_eq_true.mp checked shift shiftMem)
  exact large_coordinate_shared _ i _ (cases i (List.mem_finRange i))
    coordinates sourceNonneg targetNonneg large

set_option maxHeartbeats 0 in
def cutoff_sample : checkPair (cones[0]'(by decide)) (cones[0]'(by decide)) = true := by
  decide +kernel


end A299898

namespace A299898

theorem vec_eq_of_fields {a b : Vec} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) :
    a = b := by
  cases a
  cases b
  simp_all

theorem dual_dot_ray (c : Cone) (det : c.determinant = 1 ∨ c.determinant = -1)
    (i j : Fin 3) :
    (c.dual j).dot (c.ray i).vector = if i = j then 1 else 0 := by
  have sq : c.determinant ^ 2 = 1 := by rcases det with h | h <;> rw [h] <;> decide
  simp only [Cone.determinant, Ray.vector, Vec.cross, Vec.dot] at sq
  fin_cases i <;> fin_cases j <;>
    simp [Cone.dual, Cone.ray, Cone.determinant, Ray.vector, Vec.cross, Vec.dot, Vec.scale] <;>
    first | linear_combination sq | ring

theorem point_coord (c : Cone) (det : c.determinant = 1 ∨ c.determinant = -1)
    (coordinates : Fin 3 → ℤ) (j : Fin 3) :
    (c.dual j).dot (c.point coordinates) = coordinates j := by
  have e := targetRows_value c c ⟨0, 0, 0⟩ j coordinates
  have zeroDot : (c.dual j).dot ⟨0, 0, 0⟩ = 0 := by simp [Vec.dot]
  have addZero : (c.point coordinates).add ⟨0, 0, 0⟩ = c.point coordinates := by
    cases c.point coordinates
    simp [Vec.add]
  rw [addZero] at e
  change (c.dual j).dot ⟨0, 0, 0⟩ +
    (∑ i, (c.dual j).dot (c.ray i).vector * coordinates i) =
    (c.dual j).dot (c.point coordinates) at e
  rw [zeroDot, zero_add] at e
  rw [← e]
  simp [dual_dot_ray c det, ite_mul]

theorem point_of_dual (c : Cone) (det : c.determinant = 1 ∨ c.determinant = -1)
    (v : Vec) : c.point (fun i => (c.dual i).dot v) = v := by
  have sq : c.determinant ^ 2 = 1 := by rcases det with h | h <;> rw [h] <;> decide
  simp only [Cone.determinant, Ray.vector, Vec.cross, Vec.dot] at sq
  have hx : (c.point (fun i => (c.dual i).dot v)).x = v.x := by
    simp [Cone.point, Cone.dual, Cone.determinant, Ray.vector, Vec.cross, Vec.dot, Vec.scale, Vec.add]
    linear_combination v.x * sq
  have hy : (c.point (fun i => (c.dual i).dot v)).y = v.y := by
    simp [Cone.point, Cone.dual, Cone.determinant, Ray.vector, Vec.cross, Vec.dot, Vec.scale, Vec.add]
    linear_combination v.y * sq
  have hz : (c.point (fun i => (c.dual i).dot v)).z = v.z := by
    simp [Cone.point, Cone.dual, Cone.determinant, Ray.vector, Vec.cross, Vec.dot, Vec.scale, Vec.add]
    linear_combination v.z * sq
  exact vec_eq_of_fields hx hy hz

theorem shared_vector {a b : Cone} {i j : Fin 3}
    (h : a.shared b i = some j) : (a.ray i).vector = (b.ray j).vector := by
  have ok : ((a.ray i).vector == (b.ray j).vector) = true :=
    List.find?_some (p := fun k => (a.ray i).vector == (b.ray k).vector) h
  generalize (a.ray i).vector = x at ok ⊢
  generalize (b.ray j).vector = y at ok ⊢
  rcases x with ⟨ax, ay, az⟩
  rcases y with ⟨bx, byy, bz⟩
  simp [BEq.beq, instBEqVec.beq] at ok
  simp_all

def removeCoordinate (x : Fin 3 → ℤ) (i : Fin 3) : Fin 3 → ℤ :=
  fun k => x k - if k = i then 1 else 0

theorem point_remove (c : Cone) (x : Fin 3 → ℤ) (i : Fin 3) :
    c.point (removeCoordinate x i) =
      (c.point x).add ((c.ray i).vector.scale (-1)) := by
  apply vec_eq_of_fields <;> fin_cases i <;>
    simp [Cone.point, Cone.ray, Ray.vector, Vec.add, Vec.scale, removeCoordinate] <;> ring

theorem coordinates_remove (x : Fin 3 → ℤ) (i : Fin 3)
    (nonneg : ∀ j, 0 ≤ x j) (large : 2 ≤ x i) :
    (∀ j, 0 ≤ removeCoordinate x i j) ∧
      (∀ j, 0 < removeCoordinate x i j ↔ 0 < x j) := by
  constructor <;> intro j
  · by_cases h : j = i
    · subst j
      simp [removeCoordinate]
      omega
    · simpa [removeCoordinate, h] using nonneg j
  · by_cases h : j = i
    · subst j
      simp [removeCoordinate]
      omega
    · simp [removeCoordinate, h]


end A299898

namespace A299898

def maxShift (axis : Vec) : ℤ :=
  (shifts.map fun shift => |axis.dot shift|).foldl max 0

private theorem le_foldl_max (values : List ℤ) (initial x : ℤ)
    (h : x ≤ initial ∨ x ∈ values) : x ≤ values.foldl max initial := by
  induction values generalizing initial with
  | nil => simpa using h
  | cons y ys ih =>
    apply ih
    rcases h with h | h
    · exact Or.inl (h.trans (le_max_left _ _))
    · rcases List.mem_cons.mp h with rfl | hr
      · exact Or.inl (le_max_right _ _)
      · exact Or.inr hr

theorem abs_shift_le (axis shift : Vec) (member : shift ∈ shifts) :
    |axis.dot shift| ≤ maxShift axis :=
  le_foldl_max _ _ _ (Or.inr (List.mem_map_of_mem member))

def boundingRows (sign : ℤ) (a b : Cone) (j : Fin 3) : Row :=
  let row := targetRows a b ⟨0, 0, 0⟩ j
  ⟨sign * maxShift (b.dual j), row.coefficient⟩

def checkGroup (a b : Cone) (i : Fin 3) : Bool :=
  let shared := a.shared b i
  refutes (boundedViolationRows (boundingRows 1 a b) (boundingRows (-1) a b) i shared) ||
    shifts.all fun shift => refutes (violationRows (targetRows a b shift) i shared)

def checkGroupedPair (a b : Cone) : Bool :=
  (List.finRange 3).all (checkGroup a b)

theorem grouped_pair_large_coordinate
    (a b : Cone) (checked : checkGroupedPair a b = true)
    (shift : Vec) (shiftMem : shift ∈ shifts) (i : Fin 3)
    (coordinates : Fin 3 → ℤ) (sourceNonneg : ∀ k, 0 ≤ coordinates k)
    (targetNonneg : ∀ k, 0 ≤ (targetRows a b shift k).value coordinates)
    (large : 4 ≤ coordinates i) :
    ∃ j, a.shared b i = some j ∧ 2 ≤ (targetRows a b shift j).value coordinates := by
  have passes := List.all_eq_true.mp checked i (List.mem_finRange i)
  rcases Bool.or_eq_true_iff.mp passes with bounded | individual
  · apply bounded_large_coordinate_shared _ _ _ _ _ bounded coordinates sourceNonneg targetNonneg
    · intro k
      have bound := (le_abs_self ((b.dual k).dot shift)).trans (abs_shift_le _ _ shiftMem)
      simpa only [targetRows, boundingRows, Row.value, one_mul] using
        add_le_add_left bound (∑ j, ((b.dual k).dot (a.ray j).vector) * coordinates j)
    · intro k
      have bound := (neg_le_neg (abs_shift_le (b.dual k) shift shiftMem)).trans (neg_abs_le _)
      simpa only [targetRows, boundingRows, Row.value, neg_one_mul] using
        add_le_add_left bound (∑ j, ((b.dual k).dot (a.ray j).vector) * coordinates j)
    · exact large
  · exact large_coordinate_shared _ _ _ (List.all_eq_true.mp individual shift shiftMem)
      coordinates sourceNonneg targetNonneg large

set_option maxHeartbeats 0 in
def grouped_first : (cones.all fun b => checkGroupedPair (cones[0]'(by decide)) b) = true := by
  decide +kernel


end A299898

namespace A299898

def supportCoordinate (x : Fin 3 → ℤ) (k : Fin 3) : ℤ :=
  if 0 < x k then 1 else 0

def distanceInCone (base : ℕ → Vec → ℕ) (u : ℕ) (c : Cone) (x : Fin 3 → ℤ) : ℕ :=
  base u (c.point (supportCoordinate x)) +
    ∑ k, (c.ray k).length * (x k - supportCoordinate x k).toNat

theorem distanceInCone_remove (base : ℕ → Vec → ℕ) (u : ℕ) (c : Cone)
    (x : Fin 3 → ℤ) (i : Fin 3)
    (nonneg : ∀ k, 0 ≤ x k) (large : 2 ≤ x i) :
    distanceInCone base u c x =
      distanceInCone base u c (removeCoordinate x i) + (c.ray i).length := by
  have supportEq : supportCoordinate (removeCoordinate x i) = supportCoordinate x := by
    funext k
    simp only [supportCoordinate, (coordinates_remove x i nonneg large).2 k]
  have localEq : (x i - supportCoordinate x i).toNat =
      (removeCoordinate x i i - supportCoordinate x i).toNat + 1 := by
    simp [removeCoordinate, supportCoordinate, show 0 < x i by omega]
    omega
  simp only [distanceInCone, supportEq]
  let original := fun k => (c.ray k).length * (x k - supportCoordinate x k).toNat
  let reduced := fun k => (c.ray k).length *
    (removeCoordinate x i k - supportCoordinate x k).toNat
  change base u (c.point (supportCoordinate x)) + (∑ k, original k) =
    base u (c.point (supportCoordinate x)) + (∑ k, reduced k) + (c.ray i).length
  rw [← Finset.sum_erase_add _ original (Finset.mem_univ i),
    ← Finset.sum_erase_add _ reduced (Finset.mem_univ i)]
  have rest : ∑ k ∈ Finset.univ.erase i, original k = ∑ k ∈ Finset.univ.erase i, reduced k := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [original, reduced, removeCoordinate, (Finset.mem_erase.mp hk).1]
  have term : original i = reduced i + (c.ray i).length := by
    simp [original, reduced, localEq, Nat.mul_add]
  rw [rest, term]
  omega

theorem cutoff_translates_neighbor (a b : Cone) (checked : checkGroupedPair a b = true)
    (det : b.determinant = 1 ∨ b.determinant = -1)
    (shift : Vec) (shiftMem : shift ∈ shifts) (x y : Fin 3 → ℤ)
    (neighbor : b.point y = (a.point x).add shift)
    (nonnegX : ∀ k, 0 ≤ x k) (nonnegY : ∀ k, 0 ≤ y k)
    (i : Fin 3) (large : 4 ≤ x i) :
    ∃ j, a.shared b i = some j ∧ 2 ≤ y j ∧
      b.point (removeCoordinate y j) =
        (b.point y).add ((a.ray i).vector.scale (-1)) := by
  have eval : ∀ k, (targetRows a b shift k).value x = y k := by
    intro k
    rw [targetRows_value, ← neighbor, point_coord b det]
  obtain ⟨j, shared, enough⟩ := grouped_pair_large_coordinate a b checked shift shiftMem i
    x nonnegX (fun k => by rw [eval]; exact nonnegY k) large
  rw [eval] at enough
  exact ⟨j, shared, enough, by rw [point_remove, shared_vector shared]⟩

/-- Cycle length as a function of the primitive translation. -/
def rayLength : ℤ → ℤ → ℤ → ℕ
  | -3, 2, -1 => 21
  | -2, 1, -1 => 16
  | -2, 1, 0 => 16
  | -2, 2, -1 => 16
  | -1, -2, 1 => 21
  | -1, -1, 0 => 16
  | -1, -1, 1 => 16
  | -1, 0, -1 => 12
  | -1, 0, 0 => 9
  | -1, 0, 1 => 12
  | -1, 1, -2 => 16
  | -1, 1, -1 => 9
  | -1, 1, 0 => 9
  | -1, 1, 1 => 16
  | -1, 2, -3 => 21
  | -1, 2, -2 => 16
  | -1, 2, -1 => 12
  | -1, 2, 0 => 16
  | -1, 2, 1 => 21
  | 0, -2, 1 => 16
  | 0, -1, -1 => 16
  | 0, -1, 0 => 9
  | 0, -1, 1 => 9
  | 0, -1, 2 => 16
  | 0, 0, -1 => 9
  | 0, 0, 1 => 9
  | 0, 1, -2 => 16
  | 0, 1, -1 => 9
  | 0, 1, 0 => 9
  | 0, 1, 1 => 16
  | 0, 2, -1 => 16
  | 1, -2, -1 => 21
  | 1, -2, 0 => 16
  | 1, -2, 1 => 12
  | 1, -2, 2 => 16
  | 1, -2, 3 => 21
  | 1, -1, -1 => 16
  | 1, -1, 0 => 9
  | 1, -1, 1 => 9
  | 1, -1, 2 => 16
  | 1, 0, -1 => 12
  | 1, 0, 0 => 9
  | 1, 0, 1 => 12
  | 1, 1, -1 => 16
  | 1, 1, 0 => 16
  | 1, 2, -1 => 21
  | 2, -3, 4 => 30
  | 2, -2, 1 => 16
  | 2, -1, 0 => 16
  | 2, -1, 1 => 16
  | 3, -2, 1 => 21
  | _, _, _ => 0

set_option maxHeartbeats 0 in
def ray_lengths_checked :
    cones.all (fun c => (List.finRange 3).all fun k =>
      let r := c.ray k
      r.length == rayLength r.x r.y r.z) = true := by
  decide +kernel

theorem ray_length_eq (a b : Cone) (ha : a ∈ cones) (hb : b ∈ cones)
    (i j : Fin 3) (shared : a.shared b i = some j) :
    (a.ray i).length = (b.ray j).length := by
  have lengthSpec (c : Cone) (member : c ∈ cones) (k : Fin 3) :
      (c.ray k).length = rayLength (c.ray k).x (c.ray k).y (c.ray k).z := by
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp ray_lengths_checked c member)
      k (List.mem_finRange k))
  rw [lengthSpec a ha i, lengthSpec b hb j]
  exact congrArg (fun v : Vec => rayLength v.x v.y v.z) (shared_vector shared)

theorem remove_preserves_edge_difference (base : ℕ → Vec → ℕ)
    (u v : ℕ) (a b : Cone) (ha : a ∈ cones) (hb : b ∈ cones)
    (checked : checkGroupedPair a b = true)
    (det : b.determinant = 1 ∨ b.determinant = -1)
    (shift : Vec) (shiftMem : shift ∈ shifts) (x y : Fin 3 → ℤ)
    (neighbor : b.point y = (a.point x).add shift)
    (nonnegX : ∀ k, 0 ≤ x k) (nonnegY : ∀ k, 0 ≤ y k)
    (i : Fin 3) (large : 4 ≤ x i) :
    ∃ j,
      b.point (removeCoordinate y j) = (a.point (removeCoordinate x i)).add shift ∧
      (∀ k, 0 ≤ removeCoordinate y j k) ∧
      distanceInCone base u a x =
        distanceInCone base u a (removeCoordinate x i) + (a.ray i).length ∧
      distanceInCone base v b y =
        distanceInCone base v b (removeCoordinate y j) + (a.ray i).length := by
  obtain ⟨j, shared, enough, eq⟩ := cutoff_translates_neighbor a b checked det shift
    shiftMem x y neighbor nonnegX nonnegY i large
  refine ⟨j, ?_, (coordinates_remove y j nonnegY enough).1,
    distanceInCone_remove base u a x i nonnegX (by omega), ?_⟩
  · rw [eq, neighbor, point_remove]
    apply vec_eq_of_fields <;> simp [Vec.add] <;> omega
  · rw [distanceInCone_remove base v b y j nonnegY enough, ray_length_eq a b ha hb i j shared]


end A299898

namespace A299898

theorem point_scale (c : Cone) (x : Fin 3 → ℤ) (k : ℤ) :
    c.point (fun i => k * x i) = (c.point x).scale k := by
  apply vec_eq_of_fields <;> simp [Cone.point, Vec.add, Vec.scale] <;> ring

theorem positive_coordinate_shared
    (a b : Cone) (checked : checkGroupedPair a b = true)
    (det : b.determinant = 1 ∨ b.determinant = -1) (x y : Fin 3 → ℤ)
    (same : a.point x = b.point y) (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (i : Fin 3) (positive : 0 < x i) :
    ∃ j, a.shared b i = some j ∧ 0 < y j := by
  have zeroMem : (⟨0, 0, 0⟩ : Vec) ∈ shifts := by simp [shifts]
  have neighbor : b.point (fun k => 4 * y k) =
      (a.point (fun k => 4 * x k)).add ⟨0, 0, 0⟩ := by
    rw [point_scale, point_scale, same]
    apply vec_eq_of_fields <;> simp [Vec.add]
  obtain ⟨j, shared, enough, _⟩ := cutoff_translates_neighbor a b checked det _ zeroMem
    (fun k => 4 * x k) (fun k => 4 * y k) neighbor
    (fun k => by have := hx k; omega) (fun k => by have := hy k; omega)
    i (by omega)
  exact ⟨j, shared, by omega⟩

theorem ray_vector_injective (c : Cone) (det : c.determinant = 1 ∨ c.determinant = -1)
    {i j : Fin 3} (same : (c.ray i).vector = (c.ray j).vector) : i = j := by
  have equal := congrArg (c.dual j).dot same
  rw [dual_dot_ray c det, dual_dot_ray c det] at equal
  by_contra ne
  simp [ne] at equal

def subtractCoordinate (x : Fin 3 → ℤ) (i : Fin 3) (k : ℤ) : Fin 3 → ℤ :=
  fun j => x j - if j = i then k else 0

theorem point_subtract (c : Cone) (x : Fin 3 → ℤ) (i : Fin 3) (k : ℤ) :
    c.point (subtractCoordinate x i k) =
      (c.point x).add ((c.ray i).vector.scale (-k)) := by
  apply vec_eq_of_fields <;> fin_cases i <;>
    simp [Cone.point, Cone.ray, Ray.vector, Vec.add, Vec.scale, subtractCoordinate] <;> ring

theorem shared_coordinate_le
    (a b : Cone) (checked : checkGroupedPair a b = true)
    (det : b.determinant = 1 ∨ b.determinant = -1) (x y : Fin 3 → ℤ)
    (same : a.point x = b.point y) (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (i j : Fin 3) (rayEq : (a.ray i).vector = (b.ray j).vector) :
    x i ≤ y j := by
  by_contra h
  have sameReduced : a.point (subtractCoordinate x i (y j)) =
      b.point (subtractCoordinate y j (y j)) := by rw [point_subtract, point_subtract, same, rayEq]
  have hxReduced : ∀ k, 0 ≤ subtractCoordinate x i (y j) k := by
    intro k
    by_cases eq : k = i
    · subst k
      simp [subtractCoordinate]
      omega
    · simpa [subtractCoordinate, eq] using hx k
  have hyReduced : ∀ k, 0 ≤ subtractCoordinate y j (y j) k := by
    intro k
    by_cases eq : k = j
    · subst k
      simp [subtractCoordinate]
    · simpa [subtractCoordinate, eq] using hy k
  have positive : 0 < subtractCoordinate x i (y j) i := by
    simp [subtractCoordinate]
    omega
  obtain ⟨k, shared, hk⟩ := positive_coordinate_shared a b checked det _ _
    sameReduced hxReduced hyReduced i positive
  have equal : k = j := ray_vector_injective b det ((shared_vector shared).symm.trans rayEq)
  subst k
  simp [subtractCoordinate] at hk

theorem shared_coordinate_eq
    (a b : Cone) (forward : checkGroupedPair a b = true)
    (backward : checkGroupedPair b a = true)
    (detA : a.determinant = 1 ∨ a.determinant = -1)
    (detB : b.determinant = 1 ∨ b.determinant = -1) (x y : Fin 3 → ℤ)
    (same : a.point x = b.point y) (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (i j : Fin 3) (rayEq : (a.ray i).vector = (b.ray j).vector) :
    x i = y j :=
  le_antisymm (shared_coordinate_le a b forward detB x y same hx hy i j rayEq)
    (shared_coordinate_le b a backward detA y x same.symm hy hx j i rayEq.symm)

def positiveIndices (x : Fin 3 → ℤ) : Finset (Fin 3) :=
  Finset.univ.filter fun i => 0 < x i

@[simp] theorem mem_positiveIndices (x : Fin 3 → ℤ) (i : Fin 3) :
    i ∈ positiveIndices x ↔ 0 < x i := by simp [positiveIndices]

theorem overlap_sum {R : Type*} [AddCommMonoid R]
    (a b : Cone) (forward : checkGroupedPair a b = true)
    (backward : checkGroupedPair b a = true)
    (detA : a.determinant = 1 ∨ a.determinant = -1)
    (detB : b.determinant = 1 ∨ b.determinant = -1) (x y : Fin 3 → ℤ)
    (same : a.point x = b.point y) (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (f g : Fin 3 → R)
    (terms : ∀ i j, a.shared b i = some j → x i = y j → f i = g j) :
    ∑ i ∈ positiveIndices x, f i = ∑ j ∈ positiveIndices y, g j := by
  classical
  let matchIndex (i : Fin 3) (hi : i ∈ positiveIndices x) :=
    Classical.choose (positive_coordinate_shared a b forward detB x y same hx hy i
      ((mem_positiveIndices x i).mp hi))
  have spec (i) (hi : i ∈ positiveIndices x) :
      a.shared b i = some (matchIndex i hi) ∧ 0 < y (matchIndex i hi) :=
    Classical.choose_spec (positive_coordinate_shared a b forward detB x y same hx hy i
      ((mem_positiveIndices x i).mp hi))
  apply Finset.sum_bij matchIndex
  · intro i hi
    exact (mem_positiveIndices y _).mpr (spec i hi).2
  · intro i hi k hk eq
    apply ray_vector_injective a detA
    rw [shared_vector (spec i hi).1, shared_vector (spec k hk).1, eq]
  · intro j hj
    obtain ⟨i, h, positive⟩ := positive_coordinate_shared b a backward detA y x same.symm
      hy hx j ((mem_positiveIndices y j).mp hj)
    have hi := (mem_positiveIndices x i).mpr positive
    refine ⟨i, hi, ray_vector_injective b detB ?_⟩
    exact (shared_vector (spec i hi).1).symm.trans (shared_vector h).symm
  · intro i hi
    have hs := (spec i hi).1
    apply terms i _ hs
    exact shared_coordinate_eq a b forward backward detA detB x y same hx hy i _
      (shared_vector hs)

theorem support_point_field (a : Cone) (x : Fin 3 → ℤ) (axis : Vec → ℤ)
    (axisAdd : ∀ v w, axis (v.add w) = axis v + axis w)
    (axisScale : ∀ t v, axis (v.scale t) = t * axis v) :
    axis (a.point (supportCoordinate x)) =
      ∑ i ∈ positiveIndices x, axis (a.ray i).vector := by
  simp [Cone.point, axisAdd, axisScale, supportCoordinate, positiveIndices,
    Finset.sum_filter, Fin.sum_univ_three, Cone.ray, ite_mul]

theorem distance_overlap (base : ℕ → Vec → ℕ) (u : ℕ)
    (a b : Cone) (ha : a ∈ cones) (hb : b ∈ cones)
    (forward : checkGroupedPair a b = true) (backward : checkGroupedPair b a = true)
    (detA : a.determinant = 1 ∨ a.determinant = -1)
    (detB : b.determinant = 1 ∨ b.determinant = -1)
    (x y : Fin 3 → ℤ) (same : a.point x = b.point y)
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k) :
    distanceInCone base u a x = distanceInCone base u b y := by
  have field (axis : Vec → ℤ) (axisAdd : ∀ v w, axis (v.add w) = axis v + axis w)
      (axisScale : ∀ t v, axis (v.scale t) = t * axis v) :
      axis (a.point (supportCoordinate x)) = axis (b.point (supportCoordinate y)) := by
    rw [support_point_field a x axis axisAdd axisScale,
      support_point_field b y axis axisAdd axisScale]
    exact overlap_sum a b forward backward detA detB x y same hx hy _ _ (fun _ _ hs _ => congrArg axis (shared_vector hs))
  have representative : a.point (supportCoordinate x) = b.point (supportCoordinate y) :=
    vec_eq_of_fields (field Vec.x (fun _ _ => rfl) (fun _ _ => rfl))
      (field Vec.y (fun _ _ => rfl) (fun _ _ => rfl))
      (field Vec.z (fun _ _ => rfl) (fun _ _ => rfl))
  have excess (c : Cone) (z : Fin 3 → ℤ) (hz : ∀ k, 0 ≤ z k) :
      (∑ k, (c.ray k).length * (z k - supportCoordinate z k).toNat) =
        ∑ k ∈ positiveIndices z, (c.ray k).length * (z k - 1).toNat := by
    rw [positiveIndices, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases positive : 0 < z k
    · simp [supportCoordinate, positive]
    · have zk : z k = 0 := by have := hz k; omega
      simp [supportCoordinate, zk]
  rw [distanceInCone, distanceInCone, representative, excess a x hx, excess b y hy]
  congr 1
  exact overlap_sum a b forward backward detA detB x y same hx hy _ _ (fun i j hs sameCoord => by rw [ray_length_eq a b ha hb i j hs, sameCoord])


end A299898

namespace A299898

def Vec.sub (a b : Vec) : Vec :=
  ⟨a.x-b.x, a.y-b.y, a.z-b.z⟩

structure RowWitness where
  other : Option Nat
  dualFactor : ℤ
  witnessFactor : ℤ

structure BranchWitness where
  coneIndex : Nat
  rows : Fin 3 → RowWitness

structure RegionWitness where
  normal : Vec
  divider : Vec
  positive : BranchWitness
  negative : BranchWitness

def regions : List RegionWitness := [
  ⟨⟨-9, -7, -3⟩, ⟨0, 0, 0⟩,
    ⟨0, ![⟨(some 8), 2, 1⟩, ⟨(some 1), 1, 1⟩, ⟨(some 2), 2, 1⟩]⟩,
    ⟨0, ![⟨(some 8), 2, 1⟩, ⟨(some 1), 1, 1⟩, ⟨(some 2), 2, 1⟩]⟩⟩,
  ⟨⟨-9, -7, -2⟩, ⟨0, 0, 0⟩,
    ⟨1, ![⟨(some 9), 2, 1⟩, ⟨(some 3), 2, 1⟩, ⟨(some 0), 1, 1⟩]⟩,
    ⟨1, ![⟨(some 9), 2, 1⟩, ⟨(some 3), 2, 1⟩, ⟨(some 0), 1, 1⟩]⟩⟩,
  ⟨⟨-9, -5, -3⟩, ⟨0, 0, 0⟩,
    ⟨2, ![⟨(some 0), 2, 1⟩, ⟨(some 12), 2, 1⟩, ⟨(some 4), 1, 1⟩]⟩,
    ⟨2, ![⟨(some 0), 2, 1⟩, ⟨(some 12), 2, 1⟩, ⟨(some 4), 1, 1⟩]⟩⟩,
  ⟨⟨-9, -5, 2⟩, ⟨0, 0, 0⟩,
    ⟨3, ![⟨(some 10), 2, 1⟩, ⟨(some 1), 2, 1⟩, ⟨(some 5), 1, 1⟩]⟩,
    ⟨3, ![⟨(some 10), 2, 1⟩, ⟨(some 1), 2, 1⟩, ⟨(some 5), 1, 1⟩]⟩⟩,
  ⟨⟨-9, -4, -2⟩, ⟨0, 0, 0⟩,
    ⟨4, ![⟨(some 2), 1, 1⟩, ⟨(some 6), 2, 1⟩, ⟨(some 13), 2, 1⟩]⟩,
    ⟨4, ![⟨(some 2), 1, 1⟩, ⟨(some 6), 2, 1⟩, ⟨(some 13), 2, 1⟩]⟩⟩,
  ⟨⟨-9, -4, 3⟩, ⟨0, 0, 0⟩,
    ⟨5, ![⟨(some 11), 2, 1⟩, ⟨(some 3), 1, 1⟩, ⟨(some 7), 2, 1⟩]⟩,
    ⟨5, ![⟨(some 11), 2, 1⟩, ⟨(some 3), 1, 1⟩, ⟨(some 7), 2, 1⟩]⟩⟩,
  ⟨⟨-9, -2, 2⟩, ⟨0, 0, 0⟩,
    ⟨6, ![⟨(some 7), 1, 1⟩, ⟨(some 4), 2, 1⟩, ⟨(some 14), 2, 1⟩]⟩,
    ⟨6, ![⟨(some 7), 1, 1⟩, ⟨(some 4), 2, 1⟩, ⟨(some 14), 2, 1⟩]⟩⟩,
  ⟨⟨-9, -2, 3⟩, ⟨0, 0, 0⟩,
    ⟨7, ![⟨(some 5), 2, 1⟩, ⟨(some 15), 2, 1⟩, ⟨(some 6), 1, 1⟩]⟩,
    ⟨7, ![⟨(some 5), 2, 1⟩, ⟨(some 15), 2, 1⟩, ⟨(some 6), 1, 1⟩]⟩⟩,
  ⟨⟨-7, -9, -5⟩, ⟨0, 0, 0⟩,
    ⟨8, ![⟨(some 9), 1, 1⟩, ⟨(some 16), 2, 1⟩, ⟨(some 0), 2, 1⟩]⟩,
    ⟨8, ![⟨(some 9), 1, 1⟩, ⟨(some 16), 2, 1⟩, ⟨(some 0), 2, 1⟩]⟩⟩,
  ⟨⟨-7, -9, -4⟩, ⟨0, 0, 0⟩,
    ⟨9, ![⟨(some 17), 2, 1⟩, ⟨(some 8), 1, 1⟩, ⟨(some 1), 2, 1⟩]⟩,
    ⟨9, ![⟨(some 17), 2, 1⟩, ⟨(some 8), 1, 1⟩, ⟨(some 1), 2, 1⟩]⟩⟩,
  ⟨⟨-7, -5, 4⟩, ⟨0, 0, 0⟩,
    ⟨10, ![⟨(some 18), 2, 1⟩, ⟨(some 11), 1, 1⟩, ⟨(some 3), 2, 1⟩]⟩,
    ⟨10, ![⟨(some 18), 2, 1⟩, ⟨(some 11), 1, 1⟩, ⟨(some 3), 2, 1⟩]⟩⟩,
  ⟨⟨-7, -4, 5⟩, ⟨0, 0, 0⟩,
    ⟨11, ![⟨(some 10), 1, 1⟩, ⟨(some 20), 2, 1⟩, ⟨(some 5), 2, 1⟩]⟩,
    ⟨11, ![⟨(some 10), 1, 1⟩, ⟨(some 20), 2, 1⟩, ⟨(some 5), 2, 1⟩]⟩⟩,
  ⟨⟨-7, -3, -5⟩, ⟨0, 0, 0⟩,
    ⟨12, ![⟨(some 19), 2, 1⟩, ⟨(some 2), 2, 1⟩, ⟨(some 13), 1, 1⟩]⟩,
    ⟨12, ![⟨(some 19), 2, 1⟩, ⟨(some 2), 2, 1⟩, ⟨(some 13), 1, 1⟩]⟩⟩,
  ⟨⟨-7, -2, -4⟩, ⟨0, 0, 0⟩,
    ⟨13, ![⟨(some 12), 1, 1⟩, ⟨(some 21), 2, 1⟩, ⟨(some 4), 2, 1⟩]⟩,
    ⟨13, ![⟨(some 12), 1, 1⟩, ⟨(some 21), 2, 1⟩, ⟨(some 4), 2, 1⟩]⟩⟩,
  ⟨⟨-7, 2, 4⟩, ⟨0, 0, 0⟩,
    ⟨14, ![⟨(some 15), 1, 1⟩, ⟨(some 22), 2, 1⟩, ⟨(some 6), 2, 1⟩]⟩,
    ⟨14, ![⟨(some 15), 1, 1⟩, ⟨(some 22), 2, 1⟩, ⟨(some 6), 2, 1⟩]⟩⟩,
  ⟨⟨-7, 2, 5⟩, ⟨0, 0, 0⟩,
    ⟨15, ![⟨(some 23), 2, 1⟩, ⟨(some 7), 2, 1⟩, ⟨(some 14), 1, 1⟩]⟩,
    ⟨15, ![⟨(some 23), 2, 1⟩, ⟨(some 7), 2, 1⟩, ⟨(some 14), 1, 1⟩]⟩⟩,
  ⟨⟨-5, -9, -7⟩, ⟨0, 0, 0⟩,
    ⟨16, ![⟨(some 24), 1, 1⟩, ⟨(some 32), 2, 1⟩, ⟨(some 8), 2, 1⟩]⟩,
    ⟨16, ![⟨(some 24), 1, 1⟩, ⟨(some 32), 2, 1⟩, ⟨(some 8), 2, 1⟩]⟩⟩,
  ⟨⟨-5, -9, -2⟩, ⟨0, 0, 0⟩,
    ⟨17, ![⟨(some 25), 1, 1⟩, ⟨(some 9), 2, 1⟩, ⟨(some 18), 2, 1⟩]⟩,
    ⟨17, ![⟨(some 25), 1, 1⟩, ⟨(some 9), 2, 1⟩, ⟨(some 18), 2, 1⟩]⟩⟩,
  ⟨⟨-5, -7, 2⟩, ⟨0, 0, 0⟩,
    ⟨18, ![⟨(some 26), 1, 1⟩, ⟨(some 10), 2, 1⟩, ⟨(some 17), 2, 1⟩]⟩,
    ⟨18, ![⟨(some 26), 1, 1⟩, ⟨(some 10), 2, 1⟩, ⟨(some 17), 2, 1⟩]⟩⟩,
  ⟨⟨-5, -3, -7⟩, ⟨0, 0, 0⟩,
    ⟨19, ![⟨(some 33), 2, 1⟩, ⟨(some 27), 1, 1⟩, ⟨(some 12), 2, 1⟩]⟩,
    ⟨19, ![⟨(some 33), 2, 1⟩, ⟨(some 27), 1, 1⟩, ⟨(some 12), 2, 1⟩]⟩⟩,
  ⟨⟨-5, -2, 7⟩, ⟨0, 0, 0⟩,
    ⟨20, ![⟨(some 28), 1, 1⟩, ⟨(some 34), 2, 1⟩, ⟨(some 11), 2, 1⟩]⟩,
    ⟨20, ![⟨(some 28), 1, 1⟩, ⟨(some 34), 2, 1⟩, ⟨(some 11), 2, 1⟩]⟩⟩,
  ⟨⟨-5, 2, -2⟩, ⟨0, 0, 0⟩,
    ⟨21, ![⟨(some 29), 1, 1⟩, ⟨(some 13), 2, 1⟩, ⟨(some 22), 2, 1⟩]⟩,
    ⟨21, ![⟨(some 29), 1, 1⟩, ⟨(some 13), 2, 1⟩, ⟨(some 22), 2, 1⟩]⟩⟩,
  ⟨⟨-5, 4, 2⟩, ⟨0, 0, 0⟩,
    ⟨22, ![⟨(some 30), 1, 1⟩, ⟨(some 14), 2, 1⟩, ⟨(some 21), 2, 1⟩]⟩,
    ⟨22, ![⟨(some 30), 1, 1⟩, ⟨(some 14), 2, 1⟩, ⟨(some 21), 2, 1⟩]⟩⟩,
  ⟨⟨-5, 4, 7⟩, ⟨0, 0, 0⟩,
    ⟨23, ![⟨(some 35), 2, 1⟩, ⟨(some 31), 1, 1⟩, ⟨(some 15), 2, 1⟩]⟩,
    ⟨23, ![⟨(some 35), 2, 1⟩, ⟨(some 31), 1, 1⟩, ⟨(some 15), 2, 1⟩]⟩⟩,
  ⟨⟨-4, -9, -7⟩, ⟨0, 0, 0⟩,
    ⟨24, ![⟨(some 38), 2, 1⟩, ⟨(some 36), 2, 1⟩, ⟨(some 16), 1, 1⟩]⟩,
    ⟨24, ![⟨(some 38), 2, 1⟩, ⟨(some 36), 2, 1⟩, ⟨(some 16), 1, 1⟩]⟩⟩,
  ⟨⟨-4, -9, -2⟩, ⟨0, 0, 0⟩,
    ⟨25, ![⟨(some 37), 2, 1⟩, ⟨(some 26), 2, 1⟩, ⟨(some 17), 1, 1⟩]⟩,
    ⟨25, ![⟨(some 37), 2, 1⟩, ⟨(some 26), 2, 1⟩, ⟨(some 17), 1, 1⟩]⟩⟩,
  ⟨⟨-4, -7, 2⟩, ⟨0, 0, 0⟩,
    ⟨26, ![⟨(some 39), 2, 1⟩, ⟨(some 25), 2, 1⟩, ⟨(some 18), 1, 1⟩]⟩,
    ⟨26, ![⟨(some 39), 2, 1⟩, ⟨(some 25), 2, 1⟩, ⟨(some 18), 1, 1⟩]⟩⟩,
  ⟨⟨-4, -2, -7⟩, ⟨0, 0, 0⟩,
    ⟨27, ![⟨(some 40), 2, 1⟩, ⟨(some 42), 2, 1⟩, ⟨(some 19), 1, 1⟩]⟩,
    ⟨27, ![⟨(some 40), 2, 1⟩, ⟨(some 42), 2, 1⟩, ⟨(some 19), 1, 1⟩]⟩⟩,
  ⟨⟨-4, -2, 7⟩, ⟨0, 0, 0⟩,
    ⟨28, ![⟨(some 43), 2, 1⟩, ⟨(some 41), 2, 1⟩, ⟨(some 20), 1, 1⟩]⟩,
    ⟨28, ![⟨(some 43), 2, 1⟩, ⟨(some 41), 2, 1⟩, ⟨(some 20), 1, 1⟩]⟩⟩,
  ⟨⟨-4, 3, -2⟩, ⟨0, 0, 0⟩,
    ⟨29, ![⟨(some 44), 2, 1⟩, ⟨(some 30), 2, 1⟩, ⟨(some 21), 1, 1⟩]⟩,
    ⟨29, ![⟨(some 44), 2, 1⟩, ⟨(some 30), 2, 1⟩, ⟨(some 21), 1, 1⟩]⟩⟩,
  ⟨⟨-4, 5, 2⟩, ⟨0, 0, 0⟩,
    ⟨30, ![⟨(some 46), 2, 1⟩, ⟨(some 29), 2, 1⟩, ⟨(some 22), 1, 1⟩]⟩,
    ⟨30, ![⟨(some 46), 2, 1⟩, ⟨(some 29), 2, 1⟩, ⟨(some 22), 1, 1⟩]⟩⟩,
  ⟨⟨-4, 5, 7⟩, ⟨0, 0, 0⟩,
    ⟨31, ![⟨(some 45), 2, 1⟩, ⟨(some 47), 2, 1⟩, ⟨(some 23), 1, 1⟩]⟩,
    ⟨31, ![⟨(some 45), 2, 1⟩, ⟨(some 47), 2, 1⟩, ⟨(some 23), 1, 1⟩]⟩⟩,
  ⟨⟨-3, -7, -9⟩, ⟨0, 0, 0⟩,
    ⟨32, ![⟨(some 38), 1, 1⟩, ⟨(some 33), 2, 1⟩, ⟨(some 16), 2, 1⟩]⟩,
    ⟨32, ![⟨(some 38), 1, 1⟩, ⟨(some 33), 2, 1⟩, ⟨(some 16), 2, 1⟩]⟩⟩,
  ⟨⟨-3, -5, -9⟩, ⟨0, 0, 0⟩,
    ⟨33, ![⟨(some 40), 1, 1⟩, ⟨(some 32), 2, 1⟩, ⟨(some 19), 2, 1⟩]⟩,
    ⟨33, ![⟨(some 40), 1, 1⟩, ⟨(some 32), 2, 1⟩, ⟨(some 19), 2, 1⟩]⟩⟩,
  ⟨⟨-3, 2, 9⟩, ⟨0, 0, 0⟩,
    ⟨34, ![⟨(some 43), 1, 1⟩, ⟨(some 35), 2, 1⟩, ⟨(some 20), 2, 1⟩]⟩,
    ⟨34, ![⟨(some 43), 1, 1⟩, ⟨(some 35), 2, 1⟩, ⟨(some 20), 2, 1⟩]⟩⟩,
  ⟨⟨-3, 4, 9⟩, ⟨0, 0, 0⟩,
    ⟨35, ![⟨(some 45), 1, 1⟩, ⟨(some 34), 2, 1⟩, ⟨(some 23), 2, 1⟩]⟩,
    ⟨35, ![⟨(some 45), 1, 1⟩, ⟨(some 34), 2, 1⟩, ⟨(some 23), 2, 1⟩]⟩⟩,
  ⟨⟨-2, -9, -5⟩, ⟨0, 0, 0⟩,
    ⟨36, ![⟨(some 48), 2, 1⟩, ⟨(some 37), 1, 1⟩, ⟨(some 24), 2, 1⟩]⟩,
    ⟨36, ![⟨(some 48), 2, 1⟩, ⟨(some 37), 1, 1⟩, ⟨(some 24), 2, 1⟩]⟩⟩,
  ⟨⟨-2, -9, -4⟩, ⟨0, 0, 0⟩,
    ⟨37, ![⟨(some 49), 2, 1⟩, ⟨(some 25), 2, 1⟩, ⟨(some 36), 1, 1⟩]⟩,
    ⟨37, ![⟨(some 49), 2, 1⟩, ⟨(some 25), 2, 1⟩, ⟨(some 36), 1, 1⟩]⟩⟩,
  ⟨⟨-2, -7, -9⟩, ⟨0, 0, 0⟩,
    ⟨38, ![⟨(some 50), 2, 1⟩, ⟨(some 24), 2, 1⟩, ⟨(some 32), 1, 1⟩]⟩,
    ⟨38, ![⟨(some 50), 2, 1⟩, ⟨(some 24), 2, 1⟩, ⟨(some 32), 1, 1⟩]⟩⟩,
  ⟨⟨-2, -5, 4⟩, ⟨0, 0, 0⟩,
    ⟨39, ![⟨(some 51), 2, 1⟩, ⟨(some 26), 2, 1⟩, ⟨(some 41), 1, 1⟩]⟩,
    ⟨39, ![⟨(some 51), 2, 1⟩, ⟨(some 26), 2, 1⟩, ⟨(some 41), 1, 1⟩]⟩⟩,
  ⟨⟨-2, -4, -9⟩, ⟨0, 0, 0⟩,
    ⟨40, ![⟨(some 52), 2, 1⟩, ⟨(some 33), 1, 1⟩, ⟨(some 27), 2, 1⟩]⟩,
    ⟨40, ![⟨(some 52), 2, 1⟩, ⟨(some 33), 1, 1⟩, ⟨(some 27), 2, 1⟩]⟩⟩,
  ⟨⟨-2, -4, 5⟩, ⟨0, 0, 0⟩,
    ⟨41, ![⟨(some 53), 2, 1⟩, ⟨(some 39), 1, 1⟩, ⟨(some 28), 2, 1⟩]⟩,
    ⟨41, ![⟨(some 53), 2, 1⟩, ⟨(some 39), 1, 1⟩, ⟨(some 28), 2, 1⟩]⟩⟩,
  ⟨⟨-2, 2, -5⟩, ⟨0, 0, 0⟩,
    ⟨42, ![⟨(some 54), 2, 1⟩, ⟨(some 27), 2, 1⟩, ⟨(some 44), 1, 1⟩]⟩,
    ⟨42, ![⟨(some 54), 2, 1⟩, ⟨(some 27), 2, 1⟩, ⟨(some 44), 1, 1⟩]⟩⟩,
  ⟨⟨-2, 2, 9⟩, ⟨0, 0, 0⟩,
    ⟨43, ![⟨(some 55), 2, 1⟩, ⟨(some 28), 2, 1⟩, ⟨(some 34), 1, 1⟩]⟩,
    ⟨43, ![⟨(some 55), 2, 1⟩, ⟨(some 28), 2, 1⟩, ⟨(some 34), 1, 1⟩]⟩⟩,
  ⟨⟨-2, 3, -4⟩, ⟨0, 0, 0⟩,
    ⟨44, ![⟨(some 56), 2, 1⟩, ⟨(some 42), 1, 1⟩, ⟨(some 29), 2, 1⟩]⟩,
    ⟨44, ![⟨(some 56), 2, 1⟩, ⟨(some 42), 1, 1⟩, ⟨(some 29), 2, 1⟩]⟩⟩,
  ⟨⟨-2, 5, 9⟩, ⟨0, 0, 0⟩,
    ⟨45, ![⟨(some 57), 2, 1⟩, ⟨(some 35), 1, 1⟩, ⟨(some 31), 2, 1⟩]⟩,
    ⟨45, ![⟨(some 57), 2, 1⟩, ⟨(some 35), 1, 1⟩, ⟨(some 31), 2, 1⟩]⟩⟩,
  ⟨⟨-2, 7, 4⟩, ⟨0, 0, 0⟩,
    ⟨46, ![⟨(some 58), 2, 1⟩, ⟨(some 47), 1, 1⟩, ⟨(some 30), 2, 1⟩]⟩,
    ⟨46, ![⟨(some 58), 2, 1⟩, ⟨(some 47), 1, 1⟩, ⟨(some 30), 2, 1⟩]⟩⟩,
  ⟨⟨-2, 7, 5⟩, ⟨0, 0, 0⟩,
    ⟨47, ![⟨(some 59), 2, 1⟩, ⟨(some 31), 2, 1⟩, ⟨(some 46), 1, 1⟩]⟩,
    ⟨47, ![⟨(some 59), 2, 1⟩, ⟨(some 31), 2, 1⟩, ⟨(some 46), 1, 1⟩]⟩⟩,
  ⟨⟨2, -7, -5⟩, ⟨0, 0, 0⟩,
    ⟨48, ![⟨(some 49), 1, 1⟩, ⟨(some 64), 2, 1⟩, ⟨(some 36), 2, 1⟩]⟩,
    ⟨48, ![⟨(some 49), 1, 1⟩, ⟨(some 64), 2, 1⟩, ⟨(some 36), 2, 1⟩]⟩⟩,
  ⟨⟨2, -7, -4⟩, ⟨0, 0, 0⟩,
    ⟨49, ![⟨(some 65), 2, 1⟩, ⟨(some 48), 1, 1⟩, ⟨(some 37), 2, 1⟩]⟩,
    ⟨49, ![⟨(some 65), 2, 1⟩, ⟨(some 48), 1, 1⟩, ⟨(some 37), 2, 1⟩]⟩⟩,
  ⟨⟨2, -5, -9⟩, ⟨0, 0, 0⟩,
    ⟨50, ![⟨(some 64), 2, 1⟩, ⟨(some 60), 1, 1⟩, ⟨(some 38), 2, 1⟩]⟩,
    ⟨50, ![⟨(some 64), 2, 1⟩, ⟨(some 60), 1, 1⟩, ⟨(some 38), 2, 1⟩]⟩⟩,
  ⟨⟨2, -3, 4⟩, ⟨0, 0, 0⟩,
    ⟨51, ![⟨(some 66), 2, 1⟩, ⟨(some 53), 1, 1⟩, ⟨(some 39), 2, 1⟩]⟩,
    ⟨51, ![⟨(some 66), 2, 1⟩, ⟨(some 53), 1, 1⟩, ⟨(some 39), 2, 1⟩]⟩⟩,
  ⟨⟨2, -2, -9⟩, ⟨0, 0, 0⟩,
    ⟨52, ![⟨(some 61), 1, 1⟩, ⟨(some 67), 2, 1⟩, ⟨(some 40), 2, 1⟩]⟩,
    ⟨52, ![⟨(some 61), 1, 1⟩, ⟨(some 67), 2, 1⟩, ⟨(some 40), 2, 1⟩]⟩⟩,
  ⟨⟨2, -2, 5⟩, ⟨-105840, 0, 52920⟩,
    ⟨53, ![⟨(some 68), 2, 1⟩, ⟨(some 41), 2, 1⟩, ⟨none, 52920, 1⟩]⟩,
    ⟨54, ![⟨(some 68), 2, 1⟩, ⟨(some 51), 1, 1⟩, ⟨none, 52920, 1⟩]⟩⟩,
  ⟨⟨2, 4, -5⟩, ⟨0, 0, 0⟩,
    ⟨55, ![⟨(some 67), 2, 1⟩, ⟨(some 56), 1, 1⟩, ⟨(some 42), 2, 1⟩]⟩,
    ⟨55, ![⟨(some 67), 2, 1⟩, ⟨(some 56), 1, 1⟩, ⟨(some 42), 2, 1⟩]⟩⟩,
  ⟨⟨2, 4, 9⟩, ⟨0, 0, 0⟩,
    ⟨56, ![⟨(some 68), 2, 1⟩, ⟨(some 62), 1, 1⟩, ⟨(some 43), 2, 1⟩]⟩,
    ⟨56, ![⟨(some 68), 2, 1⟩, ⟨(some 62), 1, 1⟩, ⟨(some 43), 2, 1⟩]⟩⟩,
  ⟨⟨2, 5, -4⟩, ⟨0, 0, 0⟩,
    ⟨57, ![⟨(some 54), 1, 1⟩, ⟨(some 69), 2, 1⟩, ⟨(some 44), 2, 1⟩]⟩,
    ⟨57, ![⟨(some 54), 1, 1⟩, ⟨(some 69), 2, 1⟩, ⟨(some 44), 2, 1⟩]⟩⟩,
  ⟨⟨2, 7, 9⟩, ⟨0, 0, 0⟩,
    ⟨58, ![⟨(some 63), 1, 1⟩, ⟨(some 71), 2, 1⟩, ⟨(some 45), 2, 1⟩]⟩,
    ⟨58, ![⟨(some 63), 1, 1⟩, ⟨(some 71), 2, 1⟩, ⟨(some 45), 2, 1⟩]⟩⟩,
  ⟨⟨2, 9, 4⟩, ⟨0, 0, 0⟩,
    ⟨59, ![⟨(some 59), 1, 1⟩, ⟨(some 70), 2, 1⟩, ⟨(some 46), 2, 1⟩]⟩,
    ⟨59, ![⟨(some 59), 1, 1⟩, ⟨(some 70), 2, 1⟩, ⟨(some 46), 2, 1⟩]⟩⟩,
  ⟨⟨2, 9, 5⟩, ⟨0, 0, 0⟩,
    ⟨60, ![⟨(some 71), 2, 1⟩, ⟨(some 58), 1, 1⟩, ⟨(some 47), 2, 1⟩]⟩,
    ⟨60, ![⟨(some 71), 2, 1⟩, ⟨(some 58), 1, 1⟩, ⟨(some 47), 2, 1⟩]⟩⟩,
  ⟨⟨3, -4, -9⟩, ⟨0, 0, 0⟩,
    ⟨61, ![⟨(some 72), 2, 1⟩, ⟨(some 61), 2, 1⟩, ⟨(some 50), 1, 1⟩]⟩,
    ⟨61, ![⟨(some 72), 2, 1⟩, ⟨(some 61), 2, 1⟩, ⟨(some 50), 1, 1⟩]⟩⟩,
  ⟨⟨3, -2, -9⟩, ⟨0, 0, 0⟩,
    ⟨62, ![⟨(some 75), 2, 1⟩, ⟨(some 60), 2, 1⟩, ⟨(some 52), 1, 1⟩]⟩,
    ⟨62, ![⟨(some 75), 2, 1⟩, ⟨(some 60), 2, 1⟩, ⟨(some 52), 1, 1⟩]⟩⟩,
  ⟨⟨3, 5, 9⟩, ⟨0, 0, 0⟩,
    ⟨63, ![⟨(some 76), 2, 1⟩, ⟨(some 63), 2, 1⟩, ⟨(some 55), 1, 1⟩]⟩,
    ⟨63, ![⟨(some 76), 2, 1⟩, ⟨(some 63), 2, 1⟩, ⟨(some 55), 1, 1⟩]⟩⟩,
  ⟨⟨3, 7, 9⟩, ⟨0, 0, 0⟩,
    ⟨64, ![⟨(some 79), 2, 1⟩, ⟨(some 62), 2, 1⟩, ⟨(some 57), 1, 1⟩]⟩,
    ⟨64, ![⟨(some 79), 2, 1⟩, ⟨(some 62), 2, 1⟩, ⟨(some 57), 1, 1⟩]⟩⟩,
  ⟨⟨4, -5, -7⟩, ⟨0, 0, 0⟩,
    ⟨65, ![⟨(some 72), 1, 1⟩, ⟨(some 48), 2, 1⟩, ⟨(some 50), 2, 1⟩]⟩,
    ⟨65, ![⟨(some 72), 1, 1⟩, ⟨(some 48), 2, 1⟩, ⟨(some 50), 2, 1⟩]⟩⟩,
  ⟨⟨4, -5, -2⟩, ⟨0, 0, 0⟩,
    ⟨66, ![⟨(some 73), 1, 1⟩, ⟨(some 66), 2, 1⟩, ⟨(some 49), 2, 1⟩]⟩,
    ⟨66, ![⟨(some 73), 1, 1⟩, ⟨(some 66), 2, 1⟩, ⟨(some 49), 2, 1⟩]⟩⟩,
  ⟨⟨4, -3, 2⟩, ⟨0, 0, 0⟩,
    ⟨67, ![⟨(some 74), 1, 1⟩, ⟨(some 65), 2, 1⟩, ⟨(some 51), 2, 1⟩]⟩,
    ⟨67, ![⟨(some 74), 1, 1⟩, ⟨(some 65), 2, 1⟩, ⟨(some 51), 2, 1⟩]⟩⟩,
  ⟨⟨4, 2, -7⟩, ⟨0, 0, 0⟩,
    ⟨68, ![⟨(some 75), 1, 1⟩, ⟨(some 54), 2, 1⟩, ⟨(some 52), 2, 1⟩]⟩,
    ⟨68, ![⟨(some 75), 1, 1⟩, ⟨(some 54), 2, 1⟩, ⟨(some 52), 2, 1⟩]⟩⟩,
  ⟨⟨4, 2, 7⟩, ⟨-105840, 0, 52920⟩,
    ⟨69, ![⟨(some 53), 2, 1⟩, ⟨(some 55), 2, 1⟩, ⟨none, 52920, 1⟩]⟩,
    ⟨70, ![⟨(some 53), 2, 1⟩, ⟨(some 76), 1, 1⟩, ⟨none, 52920, 1⟩]⟩⟩,
  ⟨⟨4, 7, -2⟩, ⟨0, 0, 0⟩,
    ⟨71, ![⟨(some 77), 1, 1⟩, ⟨(some 70), 2, 1⟩, ⟨(some 56), 2, 1⟩]⟩,
    ⟨71, ![⟨(some 77), 1, 1⟩, ⟨(some 70), 2, 1⟩, ⟨(some 56), 2, 1⟩]⟩⟩,
  ⟨⟨4, 9, 2⟩, ⟨0, 0, 0⟩,
    ⟨72, ![⟨(some 78), 1, 1⟩, ⟨(some 69), 2, 1⟩, ⟨(some 58), 2, 1⟩]⟩,
    ⟨72, ![⟨(some 78), 1, 1⟩, ⟨(some 69), 2, 1⟩, ⟨(some 58), 2, 1⟩]⟩⟩,
  ⟨⟨4, 9, 7⟩, ⟨0, 0, 0⟩,
    ⟨73, ![⟨(some 79), 1, 1⟩, ⟨(some 59), 2, 1⟩, ⟨(some 57), 2, 1⟩]⟩,
    ⟨73, ![⟨(some 79), 1, 1⟩, ⟨(some 59), 2, 1⟩, ⟨(some 57), 2, 1⟩]⟩⟩,
  ⟨⟨5, -4, -7⟩, ⟨0, 0, 0⟩,
    ⟨74, ![⟨(some 80), 2, 1⟩, ⟨(some 64), 1, 1⟩, ⟨(some 60), 2, 1⟩]⟩,
    ⟨74, ![⟨(some 80), 2, 1⟩, ⟨(some 64), 1, 1⟩, ⟨(some 60), 2, 1⟩]⟩⟩,
  ⟨⟨5, -4, -2⟩, ⟨0, 0, 0⟩,
    ⟨75, ![⟨(some 74), 2, 1⟩, ⟨(some 81), 2, 1⟩, ⟨(some 65), 1, 1⟩]⟩,
    ⟨75, ![⟨(some 74), 2, 1⟩, ⟨(some 81), 2, 1⟩, ⟨(some 65), 1, 1⟩]⟩⟩,
  ⟨⟨5, -2, 2⟩, ⟨0, 0, 0⟩,
    ⟨76, ![⟨(some 73), 2, 1⟩, ⟨(some 82), 2, 1⟩, ⟨(some 66), 1, 1⟩]⟩,
    ⟨76, ![⟨(some 73), 2, 1⟩, ⟨(some 82), 2, 1⟩, ⟨(some 66), 1, 1⟩]⟩⟩,
  ⟨⟨5, 2, -7⟩, ⟨0, 0, 0⟩,
    ⟨77, ![⟨(some 84), 2, 1⟩, ⟨(some 61), 2, 1⟩, ⟨(some 67), 1, 1⟩]⟩,
    ⟨77, ![⟨(some 84), 2, 1⟩, ⟨(some 61), 2, 1⟩, ⟨(some 67), 1, 1⟩]⟩⟩,
  ⟨⟨5, 3, 7⟩, ⟨0, 0, 0⟩,
    ⟨78, ![⟨(some 83), 2, 1⟩, ⟨(some 68), 1, 1⟩, ⟨(some 62), 2, 1⟩]⟩,
    ⟨78, ![⟨(some 83), 2, 1⟩, ⟨(some 68), 1, 1⟩, ⟨(some 62), 2, 1⟩]⟩⟩,
  ⟨⟨5, 7, -2⟩, ⟨0, 0, 0⟩,
    ⟨79, ![⟨(some 78), 2, 1⟩, ⟨(some 85), 2, 1⟩, ⟨(some 69), 1, 1⟩]⟩,
    ⟨79, ![⟨(some 78), 2, 1⟩, ⟨(some 85), 2, 1⟩, ⟨(some 69), 1, 1⟩]⟩⟩,
  ⟨⟨5, 9, 2⟩, ⟨0, 0, 0⟩,
    ⟨80, ![⟨(some 77), 2, 1⟩, ⟨(some 86), 2, 1⟩, ⟨(some 70), 1, 1⟩]⟩,
    ⟨80, ![⟨(some 77), 2, 1⟩, ⟨(some 86), 2, 1⟩, ⟨(some 70), 1, 1⟩]⟩⟩,
  ⟨⟨5, 9, 7⟩, ⟨0, 0, 0⟩,
    ⟨81, ![⟨(some 87), 2, 1⟩, ⟨(some 63), 2, 1⟩, ⟨(some 71), 1, 1⟩]⟩,
    ⟨81, ![⟨(some 87), 2, 1⟩, ⟨(some 63), 2, 1⟩, ⟨(some 71), 1, 1⟩]⟩⟩,
  ⟨⟨7, -2, -5⟩, ⟨0, 0, 0⟩,
    ⟨82, ![⟨(some 81), 1, 1⟩, ⟨(some 88), 2, 1⟩, ⟨(some 72), 2, 1⟩]⟩,
    ⟨82, ![⟨(some 81), 1, 1⟩, ⟨(some 88), 2, 1⟩, ⟨(some 72), 2, 1⟩]⟩⟩,
  ⟨⟨7, -2, -4⟩, ⟨0, 0, 0⟩,
    ⟨83, ![⟨(some 89), 2, 1⟩, ⟨(some 73), 2, 1⟩, ⟨(some 80), 1, 1⟩]⟩,
    ⟨83, ![⟨(some 89), 2, 1⟩, ⟨(some 73), 2, 1⟩, ⟨(some 80), 1, 1⟩]⟩⟩,
  ⟨⟨7, 2, 4⟩, ⟨0, 0, 0⟩,
    ⟨84, ![⟨(some 91), 2, 1⟩, ⟨(some 74), 2, 1⟩, ⟨(some 83), 1, 1⟩]⟩,
    ⟨84, ![⟨(some 91), 2, 1⟩, ⟨(some 74), 2, 1⟩, ⟨(some 83), 1, 1⟩]⟩⟩,
  ⟨⟨7, 3, 5⟩, ⟨0, 0, 0⟩,
    ⟨85, ![⟨(some 82), 1, 1⟩, ⟨(some 93), 2, 1⟩, ⟨(some 76), 2, 1⟩]⟩,
    ⟨85, ![⟨(some 82), 1, 1⟩, ⟨(some 93), 2, 1⟩, ⟨(some 76), 2, 1⟩]⟩⟩,
  ⟨⟨7, 4, -5⟩, ⟨0, 0, 0⟩,
    ⟨86, ![⟨(some 90), 2, 1⟩, ⟨(some 75), 2, 1⟩, ⟨(some 85), 1, 1⟩]⟩,
    ⟨86, ![⟨(some 90), 2, 1⟩, ⟨(some 75), 2, 1⟩, ⟨(some 85), 1, 1⟩]⟩⟩,
  ⟨⟨7, 5, -4⟩, ⟨0, 0, 0⟩,
    ⟨87, ![⟨(some 92), 2, 1⟩, ⟨(some 84), 1, 1⟩, ⟨(some 77), 2, 1⟩]⟩,
    ⟨87, ![⟨(some 92), 2, 1⟩, ⟨(some 84), 1, 1⟩, ⟨(some 77), 2, 1⟩]⟩⟩,
  ⟨⟨7, 9, 4⟩, ⟨0, 0, 0⟩,
    ⟨88, ![⟨(some 94), 2, 1⟩, ⟨(some 87), 1, 1⟩, ⟨(some 78), 2, 1⟩]⟩,
    ⟨88, ![⟨(some 94), 2, 1⟩, ⟨(some 87), 1, 1⟩, ⟨(some 78), 2, 1⟩]⟩⟩,
  ⟨⟨7, 9, 5⟩, ⟨0, 0, 0⟩,
    ⟨89, ![⟨(some 95), 2, 1⟩, ⟨(some 79), 2, 1⟩, ⟨(some 86), 1, 1⟩]⟩,
    ⟨89, ![⟨(some 95), 2, 1⟩, ⟨(some 79), 2, 1⟩, ⟨(some 86), 1, 1⟩]⟩⟩,
  ⟨⟨9, 2, -3⟩, ⟨0, 0, 0⟩,
    ⟨90, ![⟨(some 89), 1, 1⟩, ⟨(some 80), 2, 1⟩, ⟨(some 90), 2, 1⟩]⟩,
    ⟨90, ![⟨(some 89), 1, 1⟩, ⟨(some 80), 2, 1⟩, ⟨(some 90), 2, 1⟩]⟩⟩,
  ⟨⟨9, 2, -2⟩, ⟨0, 0, 0⟩,
    ⟨91, ![⟨(some 81), 2, 1⟩, ⟨(some 91), 2, 1⟩, ⟨(some 88), 1, 1⟩]⟩,
    ⟨91, ![⟨(some 81), 2, 1⟩, ⟨(some 91), 2, 1⟩, ⟨(some 88), 1, 1⟩]⟩⟩,
  ⟨⟨9, 4, -3⟩, ⟨0, 0, 0⟩,
    ⟨92, ![⟨(some 88), 2, 1⟩, ⟨(some 92), 1, 1⟩, ⟨(some 84), 2, 1⟩]⟩,
    ⟨92, ![⟨(some 88), 2, 1⟩, ⟨(some 92), 1, 1⟩, ⟨(some 84), 2, 1⟩]⟩⟩,
  ⟨⟨9, 4, 2⟩, ⟨0, 0, 0⟩,
    ⟨93, ![⟨(some 82), 2, 1⟩, ⟨(some 89), 2, 1⟩, ⟨(some 93), 1, 1⟩]⟩,
    ⟨93, ![⟨(some 82), 2, 1⟩, ⟨(some 89), 2, 1⟩, ⟨(some 93), 1, 1⟩]⟩⟩,
  ⟨⟨9, 5, -2⟩, ⟨0, 0, 0⟩,
    ⟨94, ![⟨(some 90), 1, 1⟩, ⟨(some 94), 2, 1⟩, ⟨(some 85), 2, 1⟩]⟩,
    ⟨94, ![⟨(some 90), 1, 1⟩, ⟨(some 94), 2, 1⟩, ⟨(some 85), 2, 1⟩]⟩⟩,
  ⟨⟨9, 5, 3⟩, ⟨0, 0, 0⟩,
    ⟨95, ![⟨(some 91), 1, 1⟩, ⟨(some 83), 2, 1⟩, ⟨(some 95), 2, 1⟩]⟩,
    ⟨95, ![⟨(some 91), 1, 1⟩, ⟨(some 83), 2, 1⟩, ⟨(some 95), 2, 1⟩]⟩⟩,
  ⟨⟨9, 7, 2⟩, ⟨0, 0, 0⟩,
    ⟨96, ![⟨(some 95), 1, 1⟩, ⟨(some 92), 2, 1⟩, ⟨(some 86), 2, 1⟩]⟩,
    ⟨96, ![⟨(some 95), 1, 1⟩, ⟨(some 92), 2, 1⟩, ⟨(some 86), 2, 1⟩]⟩⟩,
  ⟨⟨9, 7, 3⟩, ⟨0, 0, 0⟩,
    ⟨97, ![⟨(some 93), 2, 1⟩, ⟨(some 94), 1, 1⟩, ⟨(some 87), 2, 1⟩]⟩,
    ⟨97, ![⟨(some 93), 2, 1⟩, ⟨(some 94), 1, 1⟩, ⟨(some 87), 2, 1⟩]⟩⟩
]

def comparisonRow (normal divider : Vec) (other : Option Nat) : Option Vec :=
  match other with
  | none => some divider
  | some i => regions[i]?.map fun region => normal.sub region.normal

def checkRow (normal divider dual : Vec) (r : RowWitness) : Bool :=
  match comparisonRow normal divider r.other with
  | none => false
  | some comparison => decide (0 < r.dualFactor ∧ 0 < r.witnessFactor ∧
      dual.scale r.dualFactor = comparison.scale r.witnessFactor)

def checkBranch (normal divider : Vec) (b : BranchWitness) : Bool :=
  match cones[b.coneIndex]? with
  | none => false
  | some c => (List.finRange 3).all fun i => checkRow normal divider (c.dual i) (b.rows i)

def checkRegion (r : RegionWitness) : Bool :=
  checkBranch r.normal r.divider r.positive &&
    checkBranch r.normal (r.divider.scale (-1)) r.negative

theorem dot_scale (a b : Vec) (k : ℤ) : (a.scale k).dot b = k * a.dot b := by
  simp [Vec.scale, Vec.dot]
  ring

theorem dot_sub (a b v : Vec) : (a.sub b).dot v = a.dot v - b.dot v := by
  simp [Vec.sub, Vec.dot]
  ring

theorem comparison_nonneg (normal divider v : Vec) (other : Option Nat) (row : Vec)
    (eq : comparisonRow normal divider other = some row)
    (maximal : ∀ r ∈ regions, r.normal.dot v ≤ normal.dot v)
    (sign : 0 ≤ divider.dot v) : 0 ≤ row.dot v := by
  cases other with
  | none =>
    simp [comparisonRow] at eq
    simpa [← eq] using sign
  | some i =>
    cases h : regions[i]? with
    | none => simp [comparisonRow, h] at eq
    | some region =>
      have member : region ∈ regions := List.mem_of_getElem? h
      have bound := maximal region member
      simp [comparisonRow, h] at eq
      rw [← eq, dot_sub]
      omega

theorem checkRow_sound (normal divider dual v : Vec) (r : RowWitness)
    (checked : checkRow normal divider dual r = true)
    (maximal : ∀ region ∈ regions, region.normal.dot v ≤ normal.dot v)
    (sign : 0 ≤ divider.dot v) : 0 ≤ dual.dot v := by
  cases h : comparisonRow normal divider r.other with
  | none => simp [checkRow, h] at checked
  | some row =>
    have nonneg := comparison_nonneg normal divider v r.other row h maximal sign
    simp only [checkRow, h, decide_eq_true_eq] at checked
    obtain ⟨dualPos, rowPos, eq⟩ := checked
    have evaluates := congrArg (fun w : Vec => w.dot v) eq
    simp only [dot_scale] at evaluates
    exact nonneg_of_mul_nonneg_right
      (show 0 ≤ r.dualFactor * dual.dot v by rw [evaluates]; exact mul_nonneg rowPos.le nonneg) dualPos

theorem checkBranch_sound (normal divider v : Vec) (b : BranchWitness)
    (checked : checkBranch normal divider b = true)
    (maximal : ∀ region ∈ regions, region.normal.dot v ≤ normal.dot v)
    (sign : 0 ≤ divider.dot v) :
    ∃ c ∈ cones, ∀ i, 0 ≤ (c.dual i).dot v := by
  cases h : cones[b.coneIndex]? with
  | none => simp [checkBranch, h] at checked
  | some c =>
    refine ⟨c, List.mem_of_getElem? h, fun i => ?_⟩
    simp only [checkBranch, h, List.all_eq_true] at checked
    exact checkRow_sound normal divider (c.dual i) v (b.rows i)
      (checked i (List.mem_finRange i)) maximal sign

private theorem list_maximizer {α : Type*} (f : α → ℤ) (items : List α)
    (nonempty : items ≠ []) : ∃ a ∈ items, ∀ b ∈ items, f b ≤ f a := by
  induction items with
  | nil => contradiction
  | cons a rest ih =>
    by_cases e : rest = []
    · subst rest
      simp
    · obtain ⟨best, member, bound⟩ := ih e
      by_cases h : f a ≤ f best
      · exact ⟨best, List.mem_cons_of_mem _ member, fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact h
          · exact bound b hb⟩
      · exact ⟨a, List.mem_cons_self, fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact le_rfl
          · exact (bound b hb).trans (le_of_not_ge h)⟩

theorem coverage_of_checked (checked : regions.all checkRegion = true) (v : Vec) :
    ∃ c ∈ cones, ∀ i, 0 ≤ (c.dual i).dot v := by
  obtain ⟨r, mem, maximal⟩ := list_maximizer (fun r => r.normal.dot v) regions (by simp [regions])
  have passes := List.all_eq_true.mp checked r mem
  have both : checkBranch r.normal r.divider r.positive = true ∧
      checkBranch r.normal (r.divider.scale (-1)) r.negative = true := by
    simpa [checkRegion] using passes
  by_cases h : 0 ≤ r.divider.dot v
  · exact checkBranch_sound _ _ v _ both.1 maximal h
  · apply checkBranch_sound _ _ v _ both.2 maximal
    rw [dot_scale]
    omega

set_option maxHeartbeats 0 in
def coverage_checked : regions.all checkRegion = true := by
  decide +kernel

theorem cone_coverage (v : Vec) : ∃ c ∈ cones, ∃ x : Fin 3 → ℤ,
    c.point x = v ∧ ∀ i, 0 ≤ x i := by
  obtain ⟨c, member, nonneg⟩ := coverage_of_checked coverage_checked v
  have valid := List.all_eq_true.mp cone_data_valid c member
  have det : c.determinant = 1 ∨ c.determinant = -1 := by
    simpa using (Bool.and_eq_true_iff.mp valid).1
  exact ⟨c, member, _, point_of_dual c det v, nonneg⟩


end A299898

namespace A299898

open OMA.S_oeis_a299898

def ArchivedVertex (v : Vertex) : Prop := 1 ≤ v.1 ∧ v.1 ≤ 72

def cell (v : Vertex) : Vec := ⟨v.2.1, v.2.2.1, v.2.2.2⟩

def offset (z : Vec) : Translation := (z.x, z.y, z.z)

def endpoints_valid :
    edges.all (fun (u, v, _, _, _) => decide (1 ≤ u ∧ u ≤ 72 ∧ 1 ≤ v ∧ v ≤ 72)) =
      true := by decide +kernel

private instance : LawfulBEq Vec where
  eq_of_beq := by
    rintro ⟨ax, ay, az⟩ ⟨bx, byy, bz⟩ eq
    simp [BEq.beq, instBEqVec.beq] at eq
    simp_all
  rfl := by
    rintro ⟨x, y, z⟩
    simp [BEq.beq, instBEqVec.beq]

theorem edge_valid_and_shift {u v : Vertex} (edge : v ∈ neighbors u) :
    ArchivedVertex u ∧ ArchivedVertex v ∧
      ∃ shift ∈ shifts, cell u = (cell v).add shift := by
  simp only [neighbors, List.mem_toFinset, List.mem_flatMap] at edge
  obtain ⟨⟨i, j, dx, dy, dz⟩, listed, edge⟩ := edge
  have valid := List.all_eq_true.mp endpoints_valid _ listed
  have shiftsOk := List.all_eq_true.mp archived_shifts_checked _ listed
  change decide (1 ≤ i ∧ i ≤ 72 ∧ 1 ≤ j ∧ j ≤ 72) = true at valid
  change (shifts.contains ⟨dx, dy, dz⟩ && shifts.contains ⟨-dx, -dy, -dz⟩) = true at shiftsOk
  simp only [decide_eq_true_eq] at valid
  have pos : (⟨dx, dy, dz⟩ : Vec) ∈ shifts :=
    List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp shiftsOk).1
  have neg : (⟨-dx, -dy, -dz⟩ : Vec) ∈ shifts :=
    List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp shiftsOk).2
  simp only [List.mem_append] at edge
  rcases edge with h | h
  · by_cases source : u.1 = i
    · simp only [if_pos source, List.mem_singleton] at h
      subst v
      refine ⟨⟨by omega, by omega⟩, ⟨valid.2.2.1, valid.2.2.2⟩,
        ⟨-dx, -dy, -dz⟩, neg, ?_⟩
      apply vec_eq_of_fields <;> simp [cell, Vec.add]
    · simp [source] at h
  · by_cases source : u.1 = j
    · simp only [if_pos source, List.mem_singleton] at h
      subst v
      refine ⟨⟨by omega, by omega⟩, ⟨valid.1, valid.2.1⟩, ⟨dx, dy, dz⟩, pos, ?_⟩
      apply vec_eq_of_fields <;> simp [cell, Vec.add]
    · simp [source] at h

theorem neighbor_symm {u v : Vertex} (h : v ∈ neighbors u) : u ∈ neighbors v := by
  simp only [neighbors, List.mem_toFinset, List.mem_flatMap] at h ⊢
  obtain ⟨⟨a, b, dx, dy, dz⟩, listed, h⟩ := h
  refine ⟨⟨a, b, dx, dy, dz⟩, listed, ?_⟩
  simp only [List.mem_append] at h ⊢
  rcases h with h | h
  · by_cases e : u.1 = a
    · simp only [if_pos e, List.mem_singleton] at h
      subst v
      right
      simp [← e]
    · simp [e] at h
  · by_cases e : u.1 = b
    · simp only [if_pos e, List.mem_singleton] at h
      subst v
      left
      simp [← e]
    · simp [e] at h

abbrev PairsChecked := ∀ a b : Cone, a ∈ cones → b ∈ cones → checkGroupedPair a b = true

theorem cone_det {c : Cone} (mem : c ∈ cones) : c.determinant = 1 ∨ c.determinant = -1 := by
  simpa using (Bool.and_eq_true_iff.mp (List.all_eq_true.mp cone_data_valid c mem)).1

theorem cone_ray_positive {c : Cone} (mem : c ∈ cones) (i : Fin 3) : 0 < (c.ray i).length := by
  exact of_decide_eq_true (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp cone_data_valid c mem)).2 i (List.mem_finRange i))

noncomputable def candidateDistance (base : ℕ → Vec → ℕ) (v : Vertex) : ℕ :=
  let witness := cone_coverage (cell v)
  distanceInCone base v.1 (Classical.choose witness)
    (Classical.choose (Classical.choose_spec witness).2)

theorem candidateDistance_of_cone (base : ℕ → Vec → ℕ) (checked : PairsChecked)
    (v : Vertex) (a : Cone) (ha : a ∈ cones) (x : Fin 3 → ℤ)
    (point : a.point x = cell v) (nonneg : ∀ k, 0 ≤ x k) :
    candidateDistance base v = distanceInCone base v.1 a x := by
  let cover := cone_coverage (cell v)
  let b := Classical.choose cover
  have hb : b ∈ cones := (Classical.choose_spec cover).1
  let y := Classical.choose (Classical.choose_spec cover).2
  have hy : b.point y = cell v ∧ ∀ k, 0 ≤ y k :=
    Classical.choose_spec (Classical.choose_spec cover).2
  exact distance_overlap base v.1 b a hb ha (checked b a hb ha) (checked a b ha hb)
    (cone_det hb) (cone_det ha) y x (hy.1.trans point.symm) hy.2 nonneg

def containsCell (z : Vec) (c : Cone) : Bool :=
  (List.finRange 3).all fun k => decide (0 ≤ (c.dual k).dot z)

def executableDistance (base : ℕ → Vec → ℕ) (v : Vertex) : ℕ :=
  match cones.find? (containsCell (cell v)) with
  | none => 0
  | some c => distanceInCone base v.1 c (fun k => (c.dual k).dot (cell v))

theorem executableDistance_eq (base : ℕ → Vec → ℕ) (checked : PairsChecked)
    (v : Vertex) : executableDistance base v = candidateDistance base v := by
  cases h : cones.find? (containsCell (cell v)) with
  | none =>
    obtain ⟨c, member, x, p, nonneg⟩ := cone_coverage (cell v)
    have contained : containsCell (cell v) c = true := by
      apply List.all_eq_true.mpr
      intro k _
      simpa [← p, point_coord c (cone_det member)] using nonneg k
    exact False.elim ((List.find?_eq_none.mp h c member) contained)
  | some c =>
    have member := List.mem_of_find?_eq_some h
    have nonneg : ∀ k, 0 ≤ (c.dual k).dot (cell v) := by
      have pass : containsCell (cell v) c = true := List.find?_some h
      intro k
      exact of_decide_eq_true (List.all_eq_true.mp pass k (List.mem_finRange k))
    rw [executableDistance, h]
    exact (candidateDistance_of_cone base checked v c member _
      (point_of_dual c (cone_det member) _) nonneg).symm

theorem cell_translate (t : Vec) (v : Vertex) :
    cell (translate (offset t) v) = (cell v).add t := rfl

theorem candidate_predecessor_remove (base : ℕ → Vec → ℕ) (checked : PairsChecked)
    {u v : Vertex} (edge : v ∈ neighbors u) (a : Cone) (ha : a ∈ cones)
    (x : Fin 3 → ℤ) (point : a.point x = cell v) (nonneg : ∀ k, 0 ≤ x k)
    (i : Fin 3) (large : 4 ≤ x i) :
    candidateDistance base u =
      candidateDistance base (translate (offset ((a.ray i).vector.scale (-1))) u) +
        (a.ray i).length := by
  obtain ⟨_, _, shift, shiftMem, displacement⟩ := edge_valid_and_shift edge
  obtain ⟨b, hb, y, hy, nonnegY⟩ := cone_coverage (cell u)
  have neighbor : b.point y = (a.point x).add shift := by rw [hy, point, displacement]
  obtain ⟨j, shared, enough, removed⟩ := cutoff_translates_neighbor a b
    (checked a b ha hb) (cone_det hb) shift shiftMem x y neighbor nonneg nonnegY i large
  rw [candidateDistance_of_cone base checked u b hb y hy nonnegY,
    candidateDistance_of_cone base checked _ b hb (removeCoordinate y j)
      (by rw [removed, cell_translate, hy]) (coordinates_remove y j nonnegY enough).1,
    distanceInCone_remove base u.1 b y j nonnegY enough, ray_length_eq a b ha hb i j shared]
  rfl

def ConeSmall (v : Vertex) : Prop :=
  ∃ c ∈ cones, ∃ x : Fin 3 → ℤ,
    c.point x = cell v ∧ ∀ k, 0 ≤ x k ∧ x k ≤ 3

theorem global_bellman (base : ℕ → Vec → ℕ) (checked : PairsChecked)
    (finite : ∀ v, ArchivedVertex v → ConeSmall v → BellmanAt (candidateDistance base) v)
    (v : Vertex) (valid : ArchivedVertex v) : BellmanAt (candidateDistance base) v := by
  induction v using WellFounded.induction (measure (candidateDistance base)).wf with
  | h v ih =>
    by_cases small : ConeSmall v
    · exact finite v valid small
    · obtain ⟨a, ha, x, point, nonneg⟩ := cone_coverage (cell v)
      have large : ∃ i, 4 ≤ x i := by
        by_contra no
        push Not at no
        exact small ⟨a, ha, x, point, fun k => ⟨nonneg k, by have := no k; omega⟩⟩
      obtain ⟨i, hi⟩ := large
      let ray := (a.ray i).vector
      let t := offset (ray.scale (-1))
      let w := translate t v
      have wPoint : a.point (removeCoordinate x i) = cell w := by
        rw [point_remove, point, show cell w = (cell v).add (ray.scale (-1)) from rfl]
      have wNonneg := (coordinates_remove x i nonneg (by omega)).1
      have diff : candidateDistance base v = candidateDistance base w + (a.ray i).length := by
        rw [candidateDistance_of_cone base checked v a ha x point nonneg,
          candidateDistance_of_cone base checked w a ha (removeCoordinate x i) wPoint wNonneg]
        exact distanceInCone_remove base v.1 a x i nonneg (by omega)
      have notSeed (p : Vertex) (z : Fin 3 → ℤ) (pPoint : a.point z = cell p)
          (pos : 0 < z i) : p ≠ seed := by
        intro h
        have coord := point_coord a (cone_det ha) z i
        rw [pPoint, h] at coord
        simp [cell, Vec.dot] at coord
        omega
      apply bellman_of_translation (candidateDistance base)
        (notSeed v x point (by omega))
        (notSeed w (removeCoordinate x i) wPoint (by simp [removeCoordinate]; omega))
        (translate t) (a.ray i).length diff
      · intro u edge
        exact ⟨(mem_neighbors_translate t u v).2 edge,
          candidate_predecessor_remove base checked edge a ha x point nonneg i hi⟩
      · intro q edge
        let u := translate (offset ray) q
        have inv : translate t u = q := by
          rcases q with ⟨q, qx, qy, qz⟩
          simp [t, u, translate, offset, Vec.scale]
        have oldEdge : v ∈ neighbors u := (mem_neighbors_translate t u v).1 (by
          change w ∈ neighbors (translate t u)
          rwa [inv])
        refine ⟨u, oldEdge, ?_⟩
        have eq := candidate_predecessor_remove base checked oldEdge a ha x point nonneg i hi
        change candidateDistance base u = candidateDistance base (translate t u) + _ at eq
        rwa [inv] at eq
      · have hpos := cone_ray_positive ha i
        exact ih w (show candidateDistance base w < candidateDistance base v by omega) valid

theorem ball_iff_candidate (base : ℕ → Vec → ℕ) (checked : PairsChecked)
    (finite : ∀ v, ArchivedVertex v → ConeSmall v → BellmanAt (candidateDistance base) v)
    (n : ℕ) (v : Vertex) :
    v ∈ ball n ↔ ArchivedVertex v ∧ candidateDistance base v ≤ n := by
  have atValid := global_bellman base checked finite
  induction n generalizing v with
  | zero =>
    simp only [ball, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      have h : ArchivedVertex seed := by simp [ArchivedVertex]
      exact ⟨h, (atValid seed h).1.mpr rfl⟩
    · exact fun ⟨valid, zero⟩ => (atValid v valid).1.mp zero
  | succ n ih =>
    simp only [ball, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (old | ⟨u, hu, edge⟩)
      · exact ⟨((ih v).1 old).1, Nat.le_succ_of_le ((ih v).1 old).2⟩
      · have valid := (edge_valid_and_shift edge).2.1
        exact ⟨valid, ((atValid v valid).2.1 u edge).trans
          (Nat.succ_le_succ ((ih u).1 hu).2)⟩
    · intro ⟨valid, bound⟩
      by_cases old : candidateDistance base v ≤ n
      · exact Or.inl ((ih v).2 ⟨valid, old⟩)
      · have bellman := atValid v valid
        have nonseed : v ≠ seed := by
          intro e
          have zero := bellman.1.mpr e
          omega
        obtain ⟨u, edge, diff⟩ := bellman.2.2 nonseed
        exact Or.inr ⟨u, (ih u).2 ⟨(edge_valid_and_shift edge).1, by omega⟩, edge⟩

theorem shell_iff_candidate (base : ℕ → Vec → ℕ) (checked : PairsChecked)
    (finite : ∀ v, ArchivedVertex v → ConeSmall v → BellmanAt (candidateDistance base) v)
    (n : ℕ) (v : Vertex) :
    v ∈ ball (n+1) \ ball n ↔ ArchivedVertex v ∧ candidateDistance base v = n+1 := by
  simp only [Finset.mem_sdiff, ball_iff_candidate base checked finite]
  constructor
  · intro ⟨⟨valid, upper⟩, notOld⟩
    have lower : ¬ candidateDistance base v ≤ n := fun h => notOld ⟨valid, h⟩
    exact ⟨valid, by omega⟩
  · intro ⟨valid, exactDistance⟩
    exact ⟨⟨valid, by omega⟩, fun ⟨_, upper⟩ => by omega⟩

def checkBellmanAt (distance : Vertex → ℕ) (v : Vertex) : Bool :=
  decide ((distance v = 0 ↔ v = seed) ∧
    (∀ u ∈ neighbors v, distance v ≤ distance u + 1) ∧
    (v ≠ seed → ∃ u ∈ neighbors v, distance v = distance u + 1))

theorem checkBellmanAt_sound (distance : Vertex → ℕ) (v : Vertex)
    (checked : checkBellmanAt distance v = true) : BellmanAt distance v := by
  obtain ⟨zero, upper, lower⟩ := of_decide_eq_true checked
  refine ⟨zero, fun u edge => upper u (neighbor_symm edge), fun nonseed => ?_⟩
  obtain ⟨u, edge, equal⟩ := lower nonseed
  exact ⟨u, neighbor_symm edge, equal⟩


end A299898

namespace A299898

open OMA.S_oeis_a299898

/-- Byte u-1 records the proposed representative distance to vertex u. -/
def baseRows : ℤ → List (ℤ × ℤ × ℕ)
  | -6 => [(3, -2, 0x2e2b34312d2f2a2c33333331333032303032322e302e302f3130322e2c2c2e2e2f2d2f2b2b2b2b2b32303231312d2f2f312d2d2f2e2c2c2c3131302e302e2f2d31302f302f2e302f),
      (3, -1, 0x2e2d32312d2f2c2e3333332f312e302e3232322e302d2f2d3230322e2c2c2c2c312f312d2b2b2b2b322e302f312d2f2e312d2d2d302c2c2c312f302e302e2f2d31302f302f2e302f),
      (4, -3, 0x2c2b34332b2d2a2c313333313331333230323230323032312f2e302c2c2c2e2e2e2d2f2b2b2b2d2d32303232312f31312f2d2d2f2e2c2c2e31313030302e2f2d31302f302f2e302f),
      (4, -1, 0x2c2d30312b2d2c2e3131312d2f2c2e2c3232322e302d2f2d302e302c2a2a2a2a312f312d2b2b2b2b302c2e2d312d2f2e2f2b2b2b302c2c2c2f2d302e2e2c2f2d302e2f2f2d2e2f2e),
      (5, -3, 0x2a2b3233292b2a2c2f31312f312f313030323230323032312d2c2e2a2a2a2c2c2e2d2f2b2b2b2d2d302e3030312f31312d2b2b2d2e2c2c2e2f2f30302e2c2f2d302e2f2f2d2e2f2e),
      (5, -2, 0x2a2d3033292b2c2e2f31312d2f2d2f2e32323230322f312f2e2c2e2a2a2a2a2a302f312d2b2b2d2d302c2e2e312f31302d2b2b2b302c2c2e2f2d30302e2c2f2d302e2f2f2d2e2f2e)]
  | -5 => [(3, -2, 0x25222b2a242621232a2a2a282a282a292729292729272928282729252323252526242622222224242927292928262828282424262523232528282727272526242827262726252726),
      (3, -1, 0x25242928242623252a2a2a26282527252929292527242624292729252323232328262824222222222925272628242625282424242723232328262725272526242827262726252726),
      (4, -2, 0x2124292a2022232526282826282628272929292729272928252325212121232327262824222224242725272728262828242222242723232526262727252326242725262624252625)]
  | -4 => [(1, -2, 0x26222c28252721232b2b2b292b282a28272929252725272728282a262424262626242622232322232a282a2928242626292525272523242329292725282626242828262727252726),
      (1, 1, 0x26252928252624252a2a2a26282426242929292527232523292729252323232328262824222222222925272528242624282424242723232328262725272526242827262726252726),
      (2, -3, 0x24222c2a23252123292b2b292b292b2a2729292729272929262628242424262625242622232324252a282a2a28262828272525272523242529292727282626242828262727252726),
      (2, -1, 0x1e1d24211d1f1c1e23232321232022202222221e201e201f2220221e1c1c1e1e211f211d1b1b1b1b22202221211d1f1f211d1d1f201c1c1c2121201e201e1f1d21201f201f1e201f),
      (2, 1, 0x242527282324242528282824262224222929292527232523272527232121212128262824222222222723252328242624262222222723232326242725252326242725262624252625),
      (3, -2, 0x1c1b24231b1d1a1c212323212321232220222220222022211f1e201c1c1c1e1e1e1d1f1b1b1b1d1d22202222211f21211f1d1d1f1e1c1c1e21212020201e1f1d21201f201f1e201f),
      (3, -1, 0x1c1d20231b1d1c1e2121211d1f1d1f1e22222220221f211f201e201c1a1a1a1a211f211d1b1b1d1d201c1e1e211f21201f1b1b1b201c1c1e1f1d20201e1c1f1d201e1f1f1d1e1f1e),
      (5, -3, 0x2022282a1f21212325272725272527272729292729272928232224202121222324242622222224242624262628262828232122232523232525252727242226242624262523252524),
      (5, -2, 0x2024262a1f21232525272723252325252929292729262826242224202121202126262824222224242622242428262827232122212723232525232727242226242624262523252524)]
  | -3 => [(-3, 1, 0x322c352f31322b2c34343432343032303032302c2e2e2e2f323333312f2d312f2f2d2f2b2c2c2b2c33313331312d2d2f32302e302e2c2d2c3232302e312f2f2d31312f30302e302f),
      (-3, 2, 0x322e332f31322d2e34343430322e302e3232302c2e2d2d2d333333312f2d2f2d312f312d2c2c2b2c332f312f312d2d2e32302e2e302c2d2c3230302e312f2f2d31312f30302e302f),
      (-1, -1, 0x28222c26272921232b2b2b292b282a282729272325252527282a2a282624282626242622232322232a282a2928242426292725272523242329292725282626242828262727252726),
      (-1, 2, 0x28252926272824252a2a2a26282426242929272325232323292929272523252328262824222222222925272528242424282624242723232328262725272526242827262726252726),
      (1, -2, 0x1d1923211c1e181a22222220222022211e20201e201e20201f1f211d1b1b1d1d1d1b1d191a1a1b1c211f21211f1d1f1f201c1c1e1c1a1b1c20201e1e1f1d1d1b1f1f1d1e1e1c1e1d),
      (1, -1, 0x1a16201c191b15171f1f1f1d1f1c1e1c1b1d1d191b191b1b1c1c1e1a18181a1a1a181a16171716171e1c1e1d1c181a1a1d19191b191718171d1d1b191c1a1a181c1c1a1b1b191b1a),
      (1, 0, 0x1a191d1c191a18191e1e1e1a1c191b191d1d1d191b181a181d1b1d19171717171c1a1c18161616161d191b1a1c181a191c1818181b1717171c1a1b191b191a181c1b1a1b1a191b1a),
      (1, 1, 0x1d1c201f1c1d1b1c2121211d1f1b1d1b2020201c1e1a1c1a201e201c1a1a1a1a1f1d1f1b19191919201c1e1c1f1b1d1b1f1b1b1b1e1a1a1a1f1d1e1c1e1c1d1b1f1e1d1e1d1c1e1d),
      (2, -4, 0x22202a2823232121272929292b292b2a25272727292729292424262424242626232224222323242528282a2a26262828252525272323242527292527262624242628262527252726),
      (2, -2, 0x1816201e171915171d1f1f1d1f1d1f1e1b1d1d1b1d1b1d1d1a1a1c1818181a1a19181a16171718191e1c1e1e1c1a1c1c1b19191b191718191d1d1b1b1c1a1a181c1c1a1b1b191b1a),
      (2, -1, 0x15141b1a141613151a1a1a181a181a191919191719171918191719151313151518161814121214141917191918161818181414161713131518181717171516141817161716151716),
      (2, 0, 0x18191b1c171818191c1c1c181a1719171d1d1d191b181a181b191b17151515151c1a1c18161616161b1719181c181a191a1616161b1717171a181b1919171a181b191a1a18191a19),
      (2, 2, 0x242725282324262728282622242222222929292527232523272527232121212128282826242224222723232328242624262222222725232326242725252326242725262624252625),
      (3, -2, 0x15161d1e141615171a1c1c1a1c1a1c1b1b1d1d1b1d1b1d1c181719151515171719181a16161618181b191b1b1c1a1c1c18161618191717191a1a1b1b19171a181b191a1a18191a19),
      (3, -1, 0x15181b1e141617191a1c1c181a181a191d1d1d1b1d1a1c1a19171915151515151b1a1c18161618181b1719191c1a1c1b181616161b1717191a181b1b19171a181b191a1a18191a19),
      (4, -6, 0x2a2932312b2b2a2a2f313131333133332e303030323032322c2c2e2c2d2d2e2f2b2b2d2b2c2c2d2e303032322f2f31312d2d2e2f2c2c2d2e2f312e302e2e2d2d2f302f2e2f2e302f),
      (4, -2, 0x171b1f2116181a1c1c1e1e1c1e1c1e1e2020201e201e201f1b191b171818191a1d1d1f1b19191b1b1d1b1d1d1f1d1f1f1a18191a1e1a1a1c1c1c1e1e1b191d1b1d1b1d1c1a1c1c1b),
      (4, 2, 0x2c302d312b2c2f3030302e2a2c2b2b2b3232322e302c2e2c2f2d2f2b2a2a292a3131312f2d2b2d2b2f2b2b2c312d2f2d2e2a2b2a302e2c2c2e2c302e2d2b2f2d2f2d2f2e2c2e2e2d),
      (5, -6, 0x2829303129292a2a2d2f2f2f312f31312e303030323032322a2a2c2a2b2b2c2d2b2b2d2b2c2c2d2e2e2e30302f2f31312b2b2c2d2c2c2d2e2d2f2e302c2c2d2d2e2e2f2d2d2e2f2e),
      (5, -4, 0x1e2026281f1f212123252525272527272527272729272928212022202121222322222422222224242424262626262828212122232323232523252527222224242424262323252524),
      (5, -1, 0x2026242a1f21252725272521232323252929292729262826242224202121202126282826242226242622222428262827232122212725232525232727242226242624262523252524),
      (5, 1, 0x2a302d33292a2f302e302e2a2c2c2c2d32323230322e302e2d2b2d292a2a292a3031312f2d2b2f2d2f2b2b2d312f312f2c2a2b2a302e2c2e2e2c30302d2b2f2d2f2d2f2e2c2e2e2d)]
  | -2 => [(-4, 1, 0x342c352d33342b2c34333434343232302e302e2c2c2e2e2f32333333312f33312f2d2d2b2d2e2b2d333333312f2d2d2f323230322e2c2e2c3232302e31312f2d31312f30302e302f),
      (-4, 3, 0x332f312d32322e2e3232322e302c2e2c30302e2a2c2b2b2b333333312f2d2f2d312f312d2c2c2b2c312d2f2d2f2b2b2c32302e2e302c2d2c302e2e2c312f2f2d2f2f2d30302e2e2f),
      (-3, 1, 0x2b232c262a2b22232b2b2b2b2b2929272729272325252526292a2a2a28262a2826242622242522242a2a2a2828242426292927292523252329292725282826242828262727252726),
      (-3, 2, 0x2a262a26292925252b2b2b272925272529292723252424242a2a2a282624262428262824232322232a26282628242425292725252723242329272725282626242828262727252726),
      (-2, -1, 0x2a222c24292b21232b2a2b2b2b2a2a282527252323252527282a2a2a28262a2826242422242522242a2a2a2926242426292927292523252329292725282826242828262727252726),
      (-2, 1, 0x221e251f21221d1e24242422242022202222201c1e1e1e1f232323211f1d211f211f211d1c1c1b1c23212321211d1d1f22201e20201c1d1c2222201e211f1f1d21211f20201e201f),
      (-2, 3, 0x292627242828252528282824262224222727252123212121292929272523252328262824222222222723252326222222282624242723232326242523272526242625242726252526),
      (-1, -1, 0x2119231d2022181a222222222221211f1e201e1a1c1c1c1e1f2121211f1d211f1d1b1d191b1c191b212121201f1b1b1d20201e201c1a1c1a20201e1c1f1f1d1b1f1f1d1e1e1c1e1d),
      (-1, 0, 0x1d17201a1c1d16171f1f1f1d1f1c1e1c1b1d1b171919191b1d1e1e1c1a181c1a1a181a16171716171e1c1e1d1c18181a1d1b191b191718171d1d1b191c1a1a181c1c1a1b1b191b1a),
      (-1, 1, 0x1d191e1a1c1d18191f1f1f1b1d191b191d1d1b17191818181e1e1e1c1a181a181c1a1c18171716171e1a1c1a1c1818191d1b19191b1718171d1b1b191c1a1a181c1c1a1b1b191b1a),
      (-1, 2, 0x201d201d1f1f1c1c2121211d1f1b1d1b20201e1a1c1a1a1a2020201e1c1a1c1a1f1d1f1b19191919201c1e1c1f1b1b1b1f1d1b1b1e1a1a1a1f1d1e1c1e1c1d1b1f1e1d1e1d1c1e1d),
      (0, -1, 0x18121c18171911131b1b1b191b181a181719191517151717181a1a181614181616141612131312131a181a1918141616191715171513141319191715181616141818161717151716),
      (0, 1, 0x18151918171814151a1a1a16181416141919191517131513191919171513151318161814121212121915171518141614181614141713131318161715171516141817161716151716),
      (1, -4, 0x24202a26252521212728292b2b2b2b2a232525272727292924242626262628282322222224252426282a2a2a24262828252727292323252527292527262824242628262527252726),
      (1, -3, 0x1b17211f1c1c18181e202022222222211c1e1e1e201e20201b1b1d1d1d1d1f1f1a191b191b1c1b1d1f2121211d1d1f1f1c1e1e201a1a1c1c1e201c1e1d1f1b1b1d1f1d1c1e1c1e1d),
      (1, -2, 0x14121c1a13151113191b1b191b191b1a1719191719171919161618141414161615141612131314151a181a1a18161818171515171513141519191717181616141818161717151716),
      (1, -1, 0x110d171510120c0e16161614161416151214141214121414131315110f0f1111110f110d0e0e0f10151315151311131314101012100e0f10141412121311110f1313111212101211),
      (1, 0, 0x1110141310110f10151515111310121014141410120f110f141214100e0e0e0e1311130f0d0d0d0d14101211130f1110130f0f0f120e0e0e131112101210110f1312111211101211),
      (1, 1, 0x141717181314161718181814161214121919191517131513171517131111111118181816141214121713151318141614161212121715131316141715151316141715161614151615),
      (1, 2, 0x1c1f1c1f1b1b1e1e1f1f1d191b1919192020201c1e1a1c1a1e1c1e1a181818181f1f1f1d1b191b191e1a1a1a1f1b1d1b1d1919191e1c1a1a1d1b1e1c1c1a1d1b1e1c1d1d1b1c1d1c),
      (1, 3, 0x252823262424272726262420222020202727272325212321272527232121212128282826242224222521212126222422262222222725232324222523252326242523242624252425),
      (2, -3, 0x16141e1c171715151b1d1d1d1f1d1f1e191b1b1b1d1b1d1d18181a1818181a1a17161816171718191c1c1e1e1a1a1c1c1919191b171718191b1d191b1a1a18181a1c1a191b191b1a),
      (2, -1, 0xc0f14150b0d0e1011131311131113121414141214121413100e100c0c0c0e0e1211130f0d0d0f0f12101212131113130f0d0d0f120e0e1011111212100e110f121011110f101110),
      (2, 1, 0x181b191c17181a1b1c1c1a16181616161d1d1d191b1719171b191b17151515151c1c1c1a181618161b1717171c181a181a1616161b1917171a181b1919171a181b191a1a18191a19),
      (3, -6, 0x2c29322f2d2d2a2a2f303133333333332c2e2e30303032322c2c2e2e2f2f30312b2b2b2b2d2e2d2f303232322d2f31312d2f30312c2c2e2e2f312e302e302d2d2f302f2e2f2e302f),
      (3, -5, 0x23202928242421212628282a2a2a2a2a2527272729272929232325252626272822222422242524262729292926262828242627282323252526282527252724242627262526252726),
      (3, -4, 0x1a1922211b1b1a1a1f212121232123231e202020222022221c1c1e1c1d1d1e1f1b1b1d1b1c1c1d1e202022221f1f21211d1d1e1f1c1c1d1e1f211e201e1e1d1d1f201f1e1f1e201f),
      (3, -3, 0x13141b1c14141515181a1a1a1c1a1c1c191b1b1b1d1b1d1d1515171516161718161618161717181919191b1b1a1a1c1c1616171817171819181a191b1717181819191a1818191a19),
      (3, -2, 0x1012181a0f11111315171715171517171719191719171918131214101111121314141612121214141614161618161818131112131513131515151717141216141614161513151514),
      (3, -1, 0x1016161a0f11151715171713151315151919191719161816141214101111101116181816141216141612141418161817131112111715131515131717141216141614161513151514),
      (3, 0, 0x151b181e14151a1b191b1915171717191d1d1d1b1d1a1c1a18161814151514151b1c1c1a18161a181a1616181c1a1c1b171516151b19171919171b1b18161a181a181a1917191918),
      (3, 1, 0x1c201d231b1c1f2020201e1a1c1c1c1d22222220221e201e1f1d1f1b1a1a191a2121211f1d1b1f1d1f1b1b1d211f211f1e1a1b1a201e1c1e1e1c20201d1b1f1d1f1d1f1e1c1e1e1d),
      (3, 2, 0x242824282323272727272521232222222929292527232523262426222121202128282826242224222622222328242624252122212725232325232725242226242624262523252524),
      (3, 3, 0x2d312b2f2c2c30302e2e2c282a2929293030302c2e2a2c2a2f2d2f2b2a2a292a3131312f2d2b2d2b2d29292a2f2b2d2b2e2a2b2a302e2c2c2c2a2e2c2d2b2f2d2d2b2d2e2c2e2c2d),
      (4, -5, 0x1f2227282020232324262626282628282527272929292929212123212324232522222424252526272525272726282828222224242325262724262527232324262525262424252625),
      (4, -3, 0x15191d1f16161a1a1a1c1c1c1e1c1e1e1c1e1e202020201f18171917191a191b19191b1b1b1b1d1d1b1b1d1d1d1f1f1f18181a1a1a1c1c1e1a1c1c1e19191b1d1b1b1d1a1a1c1c1b),
      (4, -1, 0x171f1b2116181e201c1e1c181a1a1a1c20202020201f1f1d1b191b17191a17191d1f1f1f1d1b1f1d1d19191b1f1f1f1e1a181a181e1e1c1e1c1a1e1e1b191d1d1d1b1d1c1a1c1c1b),
      (4, 1, 0x2129242a2021282925272521232323242929292929272725242224202223202227282828262428262622222428282826232123212727252725232727242226262624262523252524),
      (5, -6, 0x282b2e3129292c2c2b2d2d2f2f2f31312e2f3032323232322a2a2a2a2c2d2c2e2b2b2d2d2e2e2f302c2e30302f3131312b2b2d2d2c2e2f302d2f2e302c2c2d2f2e2e2f2d2d2e2f2e),
      (5, -4, 0x1e2224281f1f232321232325252527272526272929292928212020202223222422222424242426262224262626282828212123232325252723252527222224262424262323252524),
      (5, -1, 0x2028222a1f21272923252321212323252928292929282826242222202223202226282828262428262422222428282827232123212727252725232727242226262624262523252524),
      (5, 1, 0x2a322b33292a31322c2e2c2a2a2c2c2d323132323230302e2d2b2b292b2c292b303131312f2d312f2d2b2b2d3131312f2c2a2c2a30302e302e2c30302d2b2f2f2f2d2f2e2c2e2e2d)]
  | -1 => [(-5, 2, 0x352d332b34342c2c323132323230302e2c2e2c2a2a2c2c2d32333333312f33312f2d2d2b2d2e2b2d3131312f2d2b2b2d323230322e2c2e2c30302e2c31312f2d2f2f2d30302e2e2f),
      (-5, 3, 0x352f312b34342e2e32313230302e2e2c2e2e2c2a2a2b2b2b33333333312f312f312f2f2d2d2e2b2d312f2f2d2d2b2b2c32323030302c2e2c302e2e2c31312f2d2f2f2d30302e2e2f),
      (-4, 2, 0x2c262a222b2b2525292829292927272525252321212323242a2a2a2a28262a2828262624242522242828282624222224292927292723252327272523282826242626242727252526),
      (-3, 1, 0x251d251d24241c1c24232424242222201e201e1c1c1e1e1f22232323211f23211f1d1d1b1d1e1b1d232323211f1d1d1f222220221e1c1e1c2222201e21211f1d21211f20201e201f),
      (-3, 2, 0x251f211d24241e1e22222220201e1e1c20201e1a1c1b1b1b23232323211f211f211f211d1d1e1b1d211f1f1d1f1b1b1c22222020201c1e1c201e1e1c21211f1d1f1f1d20201e1e1f),
      (-2, -2, 0x28202a22292921212928292b2b2a2a2823252323232525272628282a28262a282422222224252224282a2a2924242426272927292323252327292525262824242628262527252726),
      (-2, 0, 0x1f1720181e1f16171f1e1f1f1f1e1e1c191b19171719191b1d1e1e1e1c1a1e1c1a181816181916181e1e1e1d1a18181a1d1d1b1d191719171d1d1b191c1c1a181c1c1a1b1b191b1a),
      (-2, 1, 0x1c161c161b1b15151b1b1b1b1b19191719191713151515161a1a1a1a18161a1818161814141512141a1a1a1818141416191917191713151319191715181816141818161717151716),
      (-2, 2, 0x1e1a1c181d1d19191d1d1d191b1719171b1b1915171616161e1e1e1c1a181a181c1a1c18171716171c181a181a1616171d1b19191b1718171b1919171c1a1a181a1a181b1b19191a),
      (-2, 4, 0x292825242828272728282622242222222727252123212121292929272523252328282826242224222723232326222222282624242725232326242523272526242625242726252526),
      (-1, -3, 0x26202a24272721212728292b2b2b2b2a23252325252727292426262828262a282322222224252426282a2a2a24262628252927292323252527292527262824242628262527252726),
      (-1, -2, 0x1f17211b20201818201f2022222222211a1c1a1c1c1e1e201d1f1f211f1d211f1b1919191b1c1b1d1f2121211b1d1d1f1e201e201a1a1c1c1e201c1e1d1f1b1b1d1f1d1c1e1c1e1d),
      (-1, -1, 0x1a121c14191b11131b1a1b1b1b1a1a181517151313151517181a1a1a18161a1816141412141512141a1a1a1916141416191917191513151319191715181816141818161717151716),
      (-1, 0, 0x160e171115160d0e16161616161515131214120e101010121415151513111513110f110d0f100d0f15151514130f0f1114141214100e100e141412101313110f1313111212101211),
      (-1, 1, 0x151115111414101016161612141012101414120e100f0f0f15151513110f110f1311130f0e0e0d0e15111311130f0f1014121010120e0f0e141212101311110f1313111212101211),
      (-1, 2, 0x191817141818171718181814161214121717151113111111191919171513151318181816141214121713151316121212181614141715131316141513171516141615141716151516),
      (-1, 3, 0x201f1c1b1f1f1e1e1f1f1d191b1919191e1e1c181a1818182020201e1c1a1c1a1f1f1f1d1b191b191e1a1a1a1d1919191f1d1b1b1e1c1a1a1d1b1c1a1e1c1d1b1d1c1b1e1d1c1c1d),
      (-1, 4, 0x272823242626272726262420222020202727252123212121272727252321232128282826242224222521212126222222262422222725232324222523252326242523242624252425),
      (0, -2, 0x16101a16171711111718191b1b1b1b1a13151517171719191416161818161a181312121214151416181a1a1a14161818151917191313151517191517161814141618161517151716),
      (0, -1, 0x110913111012080a12121212121212110e10100e100e10100f1111110f0d110f0d0b0d090b0c0b0d111111110f0d0f0f10100e100c0a0c0c10100e0e0f0f0d0b0f0f0d0e0e0c0e0d),
      (0, 0, 0xd09100c0c0d08090f0f0f0d0f0c0e0c0d0d0d090b090b0b0e0e0e0c0a080c0a0c0a0c08070706070e0c0e0d0c080a0a0d0b090b0b0708070d0d0b090c0a0a080c0c0a0b0b090b0a),
      (0, 1, 0x100f100f0f0f0e0e1111110d0f0b0d0b1010100c0e0a0c0a1010100e0c0a0c0a0f0f0f0d0b090b09100c0e0c0f0b0d0b0f0d0b0b0e0c0a0a0f0d0e0c0e0c0d0b0f0e0d0e0d0c0e0d),
      (0, 2, 0x171813161616171716161410121010101717171315111311171717151311131118181816141214121511111116121412161412121715131314121513151316141513141614151415),
      (1, -3, 0x18141e1a191915151b1c1d1f1f1f1f1e1719191b1b1b1d1d18181a1a1a1a1c1c171616161819181a1c1e1e1e181a1c1c191b1b1d171719191b1d191b1a1c18181a1c1a191b191b1a),
      (1, -2, 0xf0b151310100c0c121414161616161510121212141214140f0f1111111113130e0d0f0d0f100f111315151511111313101212140e0e10101214101211130f0f1113111012101211),
      (1, -1, 0x806100e070905070d0f0f0d0f0d0f0e0b0d0d0b0d0b0d0d0a0a0c0808080a0a09080a06070708090e0c0e0e0c0a0c0c0b09090b090708090d0d0b0b0c0a0a080c0c0a0b0b090b0a),
      (1, 0, 0x80b0b0e07080a0b0c0c0c080a080a090d0d0d0b0d0a0c0a0b090b07050505050c0c0c0a08060a080b0709090c0a0c0b0a0606060b0907090a080b0b09070a080b090a0a08090a09),
      (1, 1, 0x101310130f0f12121313110d0f0d0d0d14141410120e100e1210120e0c0c0c0c131313110f0d0f0d120e0e0e130f110f110d0d0d12100e0e110f1210100e110f121011110f101110),
      (1, 2, 0x191c171a18181b1b1a1a1814161414141b1b1b17191517151b191b17151515151c1c1c1a18161816191515151a1618161a1616161b1917171816191719171a181917181a18191819),
      (2, -4, 0x1c1b221f1d1d1c1c1f202123232323231c1e1e22202222221c1c1e1e202120221b1b1b1d1f201f21202222221d2121211d1f21211c1e20201f211e201e201d1f1f201f1e1f1e201f),
      (2, -3, 0x13121918141413131618181a1a1a1a1a1517171919191919131315151718171912121414161716181719191916181818141618181315171716181517151714161617161516151716),
      (2, -2, 0xa0d12130b0b0e0e0f1111111311131310121214141414140c0c0e0c0e0f0e100d0d0f0f1010111210101212111313130d0d0f0f0e1011120f1110120e0e0f111010110f0f101110),
      (2, -1, 0x70f0f1106080e100c0e0e0c0e0c0e0e101010101010100f0b090b07090a090b0d0f0f0f0d0b0f0d0d0b0d0d0f0f0f0f0a080a0a0e0e0c0e0c0c0e0e0b090d0d0d0b0d0c0a0c0c0b),
      (2, 0, 0xc140f150b0c13141012100c0e0e0e1014141414141313110f0d0f0b0d0e0b0d12131313110f1311110d0d0f131313120e0c0e0c12121012100e12120f0d1111110f11100e10100f),
      (2, 1, 0x141a141a1313191917171511131313141919191919171715161416121213101218181818161418161612121418181816151113111717151715131717141216161614161513151514),
      (2, 2, 0x1d231b1f1c1c22221e1e1c181a1919192020201e1e1c1c1a1f1d1f1b1b1c191b212121211f1d1f1d1d19191a1f1d1d1b1e1a1c1a20201e1e1c1a1e1c1d1b1f1f1d1b1d1e1c1e1c1d),
      (3, -6, 0x2c2b302f2d2d2c2c2d2e2f33313333332c2d2e32303232322c2c2c2e303130322b2b2b2d2f302f312e3232322d3131312d2f31312c2e30302f312e302e302d2f2f302f2e2f2e302f),
      (3, -5, 0x23222726242423232425262a282a2a2a2324252927292929232323252728272922222224262726282529292924282828242628282325272726282527252724262627262526252726),
      (3, -4, 0x1a1b1e211b1b1c1c1b1d1d211f2121211e1f2022222222221a1a1a1c1e1f1e201b1b1d1d1f201f211c2020201f2121211b1d1f1f1c1e20201d1f1e201c1e1d1f1e1e1f1d1d1e1f1e),
      (3, -3, 0x1316191c141417171618181a1a1a1c1c191a1b1d1d1d1d1d15151515171817191616181819191a1b17191b1b1a1c1c1c1616181817191a1b181a191b1717181a19191a1818191a19),
      (3, -2, 0xe1414180f0f151511131315151517171516171919191918111010101213121412141416161418161214161616181818111113131317151713151517121214161414161313151514),
      (3, -1, 0x1018121a0f11171913151311111313151918191919181816141212101213101216181818161418161412121418181817131113111717151715131717141216161614161513151514),
      (3, 0, 0x151d161e14151c1d17191715151717191d1c1d1d1d1c1c1a18161614161714161b1c1c1c1a181c1a181616181c1c1c1b171517151b1b191b19171b1b18161a1a1a181a1917191918),
      (3, 1, 0x1b231b231a1a22221c1e1c1a1a1c1c1d222122222220201e1d1b1b191b1c191b202121211f1d211f1d1b1b1d2121211f1c1a1c1a20201e201e1c20201d1b1f1f1f1d1f1e1c1e1e1d),
      (3, 2, 0x242a2028232329292323211f1f2121222726272727252523262424222223202228282828262428262220202226262624252123212727252723212525242226262422242523252324),
      (3, 3, 0x2d33292f2c2c32322c2c2a2828292929302f302e2e2c2c2a2f2d2d2b2b2c292b313131312f2d2f2d2b29292a2f2d2d2b2e2a2c2a30302e2e2c2a2e2c2d2b2f2f2d2b2d2e2c2e2c2d),
      (4, -6, 0x2a2b2e2f2b2b2c2c2b2c2d312f3131312c2d2e32303232322a2a2a2c2e2f2e302b2b2b2d2f302f312c3030302d3131312b2d2f2f2c2e30302d2f2e302c2e2d2f2e2e2f2d2d2e2f2e),
      (4, -2, 0x151d191f16161e1e181a181a1a1c1c1e1e1d1e202020201f19171717191a191b1b1d1d1f1d1b1f1d191b1b1d1d1f1f1f18181a1a1c1e1c1e1a1c1c1e19191b1d1b1b1d1a1a1c1c1b),
      (4, 2, 0x2b3329312a2a32322a2c2a28282a2a2b302f3030302e2e2c2d2b2b292b2c292b303131312f2d312f2b29292b2f2f2f2d2c2a2c2a30302e302c2a2e2e2d2b2f2f2d2b2d2e2c2e2c2d),
      (5, -3, 0x1e2422281f1f252521232123232525272526272929292928212020202223222422242426262428262224242626282828212123232327252723252527222224262424262323252524),
      (5, -2, 0x1e2620281f1f272721232121212323252726272929282826222020202223202224262628262428262222222426282827212123212527252723232527222224262424262323252524)]
  | 0 => [(-3, 1, 0x20181e161f1f17171d1c1d1d1d1b1b1917191715151717181d1e1e1e1d1b1e1d1a181816181a16181c1c1c1a181616181d1d1c1d191719171b1b19171c1c1a181a1a181b1b19191a),
      (-3, 2, 0x201a1c161f1f19191d1c1d1b1b19191719191715151616161e1e1e1e1d1b1c1b1c1a1a18181a16181c1a1a18181616171d1d1c1b1b1719171b1919171c1c1a181a1a181b1b19191a),
      (-2, -1, 0x1d151e161e1d16151d1c1d1f1f1e1e1c171917171719191b1a1c1c1e1d1b1e1d18161616181a16181c1e1e1d1818181a1b1d1c1d171719171b1d19191a1c18181a1c1a191b191b1a),
      (-2, 1, 0x1711150d16161010141314141412121010100e0c0c0e0e0f15151515141215141311110f0f110d0f131313110f0d0d0f14141314120e100e1212100e1313110f11110f1212101011),
      (-2, 3, 0x1d1c19181c1c1b1b1c1c1a16181616161b1b1915171515151d1d1d1b1a1819181c1c1c1a191718171b1717171a1616161c1a19181b1918171a1819171b191a181a19181b1a19191a),
      (-1, -2, 0x1b151e181c1b16151b1c1d1f1f1f1f1e17191719191b1b1d181a1a1c1d1b1e1d17161616181a181a1c1e1e1e181a1a1c191d1c1d171719191b1d191b1a1c18181a1c1a191b191b1a),
      (-1, -1, 0x140c150f15140d0c14131416161616150e100e101012121411131315141215140f0d0d0d0f110f11131515150f111113121413140e0e10101214101211130f0f1113111012101211),
      (-1, 0, 0x100810080f0f07070f0e0f0f0f0e0e0c090b09070709090b0d0e0e0e0d0b0e0d0a080806080a06080e0e0e0d0a08080a0d0d0c0d090709070d0d0b090c0c0a080c0c0a0b0b090b0a),
      (-1, 1, 0x100c0c080f0f0b0b0d0d0d0b0b0909070b0b0905070606060e0e0e0e0d0b0c0b0c0c0c0a0a0a08080c0a0a080a0606070d0d0c0b0b0909070b0909070c0c0a080a0a080b0b09090a),
      (-1, 2, 0x1413100f131312121313110d0f0d0d0d1212100c0e0c0c0c14141412110f100f13131311100e0f0e120e0e0e110d0d0d1311100f12100f0e110f100e1210110f11100f1211101011),
      (-1, 3, 0x1b1c17181a1a1b1b1a1a1814161414141b1b1915171515151b1b1b19181617161c1c1c1a19171817191515151a1616161a1817161b1918171816191719171a181917181a18191819),
      (0, -1, 0xb070e0a0c0b08070b0c0d0f0f0f0f0e0709090d0b0d0d0d080a0a0c0e0d0e0e070606080a0c0a0c0c0e0e0e080c0c0c090d0d0d07090b0b0b0d090b0a0c080a0a0c0a090b090b0a),
      (0, 0, 0x70507050606040406060606060606050404040404040404050505050504050503030303030303030505050503030303040404040202020204040202030301010303010202000201),
      (0, 1, 0xb0e070a0a0a0d0d0a0a0804060404040b0b0b09090707050b0b0b09090807070c0c0c0c0b090a09090505050a0808060a0808060b0b0a090806090709070a0a0907080a08090809),
      (1, -3, 0x18171b1a1918181718191a1e1c1e1e1e1718191d1b1d1d1d171717191b1d1b1d161616181a1c1a1c191d1d1d181c1c1c181a1c1c17191b1b1a1c191b191b181a1a1b1a191a191b1a),
      (1, -2, 0xf0e1211100f0f0e0f101115131515150e0f1014121414140e0e0e10121412140d0d0d0f11131113101414140f1313130f1113130e1012121113101210120f111112111011101211),
      (1, -1, 0x609090c07060a090608080c0a0c0c0c090a0b0d0d0d0d0d05050507090b090b0608080a0c0c0c0c070b0b0b0a0c0c0c06080a0a070b0b0b080a090b0709080a09090a0808090a09),
      (1, 0, 0x60e060e05050d0d07090705050707090d0c0d0d0d0c0c0a08060604060804060b0c0c0c0b090c0b080606080c0c0c0b070507050b0b0a0b09070b0b08060a0a0a080a0907090908),
      (1, 1, 0xf150b130e0e14140e0e0c0a0a0c0c0d121112121210100e110f0f0d0d0f0b0d13131313121013120d0b0b0d1111110f100c0e0c121211120e0c10100f0d11110f0d0f100e100e0f),
      (1, 2, 0x181e141a17171d1d17171513131414141b1a1b19191717151a181816161814161c1c1c1c1b191a19161414151a181816191517151b1b1a191715191718161a1a1816181917191718),
      (2, -3, 0x1617191a171618171617181c1a1c1c1c1718191d1b1d1d1d15151517191b191b161616181a1c1a1c171b1b1b181c1c1c16181a1a17191b1b181a191b1719181a19191a1818191a19),
      (2, -1, 0xa120d130b0a13120c0e0c0e0e10101212111214141414130d0b0b0b0d0f0d0f0f111113121013120d0f0f11111313130c0c0e0e101211120e1010120d0d0f110f0f110e0e10100f),
      (2, 1, 0x161e141c15151d1d15171513131515161b1a1b1b1b19191718161614161814161b1c1c1c1b191c1b161414161a1a1a18171517151b1b1a1b1715191918161a1a1816181917191718),
      (3, -2, 0x1319161c14131a19151715171719191b191a1b1d1d1d1d1c15141414161816181618181a1b191c1b1618181a1a1c1c1c15151717171b1a1b1719191b1616181a18181a1717191918),
      (3, -1, 0x131b141c14131c1b15171515151717191b1a1b1d1d1c1c1a1614141416181416181a1a1c1b191c1b161616181a1c1c1b15151715191b1a1b1717191b1616181a18181a1717191918)]
  | 1 => [(-5, 2, 0x2c242a222b2b232329272929292727252325232121232324292a2a2a29272a2926242422242622242828282624222224292928292523252327272523282826242626242727252526),
      (-5, 3, 0x2c2628222b2b2525292729272725252325252321212222222a2a2a2a2927282728262624242622242826262424222223292928272723252327252523282826242626242727252526),
      (-4, -2, 0x322a332b33322b2a32303234343333312c2e2c2c2c2e2e302f313133323033322d2b2b2b2d2f2b2d313333322d2d2d2f303231322c2c2e2c30322e2e2f312d2d2f312f2e302e302f),
      (-4, 2, 0x231d211922221c1c201e2020201e1e1c1c1c1a18181a1a1b21212121201e21201f1d1d1b1b1d191b1f1f1f1d1b19191b20201f201e1a1c1a1e1e1c1a1f1f1d1b1d1d1b1e1e1c1c1d),
      (-4, 6, 0x32312e2d3131303031312f2b2d2b2b2b30302e2a2c2a2a2a323232302f2d2e2d3131312f2e2c2d2c302c2c2c2f2b2b2b312f2e2d302e2d2c2f2d2e2c302e2f2d2f2e2d302f2e2e2f),
      (-3, -3, 0x302a332d31302b2a30303234343434332c2e2c2e2e3030322d2f2f31323033322c2b2b2b2d2f2d2f313333332d2f2f312e3231322c2c2e2e30322e302f312d2d2f312f2e302e302f),
      (-3, -2, 0x29212a242a2922212927292b2b2b2b2a23252325252727292628282a29272a292422222224262426282a2a2a24262628272928292323252527292527262824242628262527252726),
      (-3, -1, 0x231b231b24221c1a22202224242323211c1e1c1c1c1e1e201f212123222023221d1b1b1b1d1f1b1d212323221d1d1d1f202221221c1c1e1c20221e1e1f211d1d1f211f1e201e201f),
      (-3, 0, 0x1e161c141f1d17151b191b1d1d1c1c1a15171515151717191b1c1c1e1d1b1e1d18161616181a16181a1c1c1b161616181b1d1c1d17171917191b17171a1c1818181a18191b19191a),
      (-3, 1, 0x1c141a121b1b131319171919191717151315131111131314191a1a1a19171a1916141412141612141818181614121214191918191513151317171513181816141616141717151516),
      (-3, 2, 0x1c1818121b1b1717191719171715151315151311111212121a1a1a1a1917181718181616161614141816161414121213191918171715151317151513181816141616141717151516),
      (-3, 3, 0x201c1a161f1f1b1b1d1b1b191919171719191715151616161e1e1e1e1d1b1c1b1c1c1a1a1a1a18181c1a1818181616171d1d1c1b1b1919171b1919171c1c1a181a1a181b1b19191a),
      (-3, 4, 0x24211e1d2323202021211f1d1d1d1b1b20201e1a1c1a1a1a22222222211f201f2121211f1f1e1d1d201e1c1c1f1b1b1b2121201f201e1e1c1f1d1e1c20201f1d1f1e1d201f1e1e1f),
      (-3, 5, 0x292825242828272728282622242222222727252123212121292929272624252428282826252324232723232326222222282625242725242326242523272526242625242726252526),
      (-3, 6, 0x30312c2d2f2f30302f2f2d292b29292930302e2a2c2a2a2a3030302e2d2b2c2b3131312f2e2c2d2c2e2a2a2a2f2b2b2b2f2d2c2b302e2d2c2d2b2e2c2e2c2f2d2e2c2d2f2d2e2d2e),
      (-2, -2, 0x201c231d21201d1c20202224242424231c1e1c201e2220221d1f1f21232223231c1b1b1d1f211f21212323231d211f211e2222221c1e202020221e201f211d1f1f211f1e201e201f),
      (-2, -1, 0x1a141a141b1915131917191b1b1b1b1a13151317151917191618181a1a191a1a1412121416181618181a1a1a14181618171919191315171717191517161814161618161517151716),
      (-2, 0, 0x150f130b1614100e12101214141313110c0e0c0e0c100e1012131315151415150f0d0d0f11130f11111313120d0f0d0f121414140e10121010120e0e11130f110f110f1012101011),
      (-2, 1, 0x1311110912121010100e1010100e0e0c0c0c0a0a080c0a0b11111111111011110f0f0d0f0f0f0d0d0f0f0f0d0b0b090b101010100e0e0e0c0e0e0c0a0f0f0d0d0d0d0b0e0e0c0c0d),
      (-2, 2, 0x1715110d161614141412121010100e0e10100e0e0c0f0d0d1515151515141313131311131313111113110f0f0f0f0d0e14141412121212101210100e1313111111110f1212101011),
      (-2, 3, 0x1b1a15141a1a191918181614141412121717151313131111191919191918171718181818181716161715131316141212181818161717171516141513171716161615141716151516),
      (-2, 4, 0x20231c1d1f1f22221f1f1d191b19191920201e1c1c1c1a1a2020201e1e1d1c1c21212121201e1f1e1e1a1a1a1f1d1b1b1f1d1d1b20201f1e1d1b1e1c1e1c1f1f1e1c1d1f1d1e1d1e),
      (-1, -2, 0x1b171c181c1b181719191b1f1d1f1f1e1718171b191d1b1d181a181c1e1d1e1e171616181a1c1a1c1a1e1e1e181c1a1c191d1d1d17191b1b1b1d191b1a1c181a1a1c1a191b191b1a),
      (-1, -1, 0x130f130f1412100e10101216141616150e0f0e12101412140f110f13151415150e0d0d0f11131113111515150f131113101414140e1012121214101211130f111113111012101211),
      (-1, 0, 0xe0a0a060f0d0b090907090d0b0d0d0c05060509070b090b0b0c0a0e0e0d0e0e0808060a0c0c0c0c080c0c0c060a080a0b0d0d0d070b0b0b090b07090a0c080a080a08090b09090a),
      (-1, 1, 0x100e08060f0f0d0d0b0909090709070709080707050806060e0e0c0e0e0d0c0c0c0c0a0c0c0c0a0a0a0a0808080806070d0d0d0b0b0b0b090b0909070c0c0a0a0a0a080b0b09090a),
      (-1, 2, 0x14150c0f131314140f0f0d0d0b0d0b0b1211100e0e0e0c0c121210121211101013131313131211110e0e0c0c110f0d0d1111110f121212100f0d100e10101111100e0f110f100f10),
      (-1, 3, 0x1b1e15181a1a1d1d18181614141414141b1a1917171715151b1b1919191817171c1c1c1c1b191a19171515151a1816161a1818161b1b1a191816191719171a1a1917181a18191819),
      (0, -2, 0x16131716171614131414161a181a1a1a1313151917191919131513171919191912121214161816181519191914181818141818181315171716181517151714161617161516151716),
      (0, -1, 0xe0d0e0d0f0d0e0c0b0b0d110f1111110a0a0c100e1010100a0c0a0e10101010090b090d0f0f0f0f0c1010100b0f0f0f0b0f0f0f0a0e0e0e0d0f0c0e0c0e0b0d0d0e0d0c0d0c0e0d),
      (0, 0, 0x90c05080a080d0b04040408060a080a0705070b090b0b0b070705090b0b0b0b090a080c0c0c0c0c05090709060a0a0a060a0a0a090b0b0b060807090709080a0707080808090809),
      (0, 1, 0xf11070f0e0e10100a0a0808060a08090e0c0e0e0e0c0c0a0d0d0b0d0d0d0b0b0f0f0f0f0f0e0f0f090907090d0d0d0b0c0c0c0a0e0e0e0e0a080c0c0b0b0d0d0b090b0c0a0c0a0b),
      (0, 2, 0x161a1016151519191313110f0f1010101715171515131311161614141414121218181818171516151210101116141412151313111717161513111513141216161412141513151314),
      (1, -4, 0x24232726252424232424262a282a2a2a2323252927292929232323252729272922222224262826282529292924282828242628282325272726282527252724262627262526252726),
      (1, -3, 0x1b1a1e1d1c1b1b1a1b1b1d211f2121211a1a1c201e2020201a1a1a1c1e201e201919191b1d1f1d1f1c2020201b1f1f1f1b1d1f1f1a1c1e1e1d1f1c1e1c1e1b1d1d1e1d1c1d1c1e1d),
      (1, -2, 0x121515161312161512121418161818181313151917191919111111131517151712141216181818181317171714181818121416161317171714161517131514161515161414151615),
      (1, -1, 0xe110e110f0d12100d0d0d110f1311130e0e1014121414140c0c0c0e101210120d0f0d11131313130e1210120f1313130d0f11110e1212120f1110120e100f111010110f0f101110),
      (1, 0, 0xd1309110e0c14120a0c0a0c0a0e0c0e100e10121211110f0d0b0b0d0f110d0f10111113131213130b0d0b0d0f1111100c0e100e101212120c0c0e100d0f0f110d0d0f0e0e100e0f),
      (1, 1, 0x121a1018111119191113110f0f1111121715171717151513141212101214101217181818171518171210101216161614131113111717161713111515141216161412141513151314),
      (1, 2, 0x1b21171f1a1a20201a1a1816161818191e1c1e1e1e1c1c1a1d1b1b19191b17191f1f1f1f1e1c1f1e191717191d1d1d1b1c181a181e1e1d1e1a181c1c1b191d1d1b191b1c1a1c1a1b),
      (1, 3, 0x242a2026232329292323211f1f2020202725272525232321262424222224202228282828272526252220202126242422252123212727262523212523242226262422242523252324),
      (2, -4, 0x222325262322242322222428262828282323252927292929212121232527252722222224262826282327272724282828222426262325272724262527232524262525262424252625),
      (2, -2, 0x1619171a17161a191616161a181c1a1c1717191d1b1d1d1d15151517191b191b1618161a1c1c1c1c171b191b181c1c1c16181a1a171b1b1b181a191b1719181a19191a1818191a19),
      (2, -1, 0x121812181311191711131115131715171715171919191918121010121416141614161618181718181216141616181818111315151517171713151517121414161414161313151514),
      (2, 0, 0x141c121a15131d1b13151313131515171917191b1b1a1a181614141416181416191a1a1c1b191c1b14141416181a1a1915151715191b1a1b151517191616181a1616181717191718),
      (2, 2, 0x222a2028212129292123211f1f2121222725272727252523242222202224202227282828272528272220202226262624232123212727262723212525242226262422242523252324),
      (3, -2, 0x1a1e1b211b1a1f1e1a1c1a1e1c201e201e1e2022222222211a19191b1d1f1d1f1b1d1d1f212021211b1f1d1f1f2121211a1c1e1e1c2020201c1e1e201b1d1d1f1d1d1f1c1c1e1e1d),
      (3, -1, 0x192119211a1822201a1c1a1a1a1c1c1e201e20222221211f1b1919191b1d191b1d1f1f21201e21201b1b1b1d1f2121201a1a1c1a1e201f201c1c1e201b1b1d1f1d1d1f1c1c1e1e1d),
      (4, -2, 0x1f272228201f282721232123232525272725272929292928222020202224222424262628272528272224242626282828212123232527262723252527222224262424262323252524),
      (5, -3, 0x282e2b3129282f2e2a2c2a2c2c2e2e302e2e3032323232312a2929292b2d2b2d2b2d2d2f302e31302b2d2d2f2f3131312a2a2c2c2c302f302c2e2e302b2b2d2f2d2d2f2c2c2e2e2d),
      (5, -2, 0x28302931292831302a2c2a2a2a2c2c2e302e30323231312f2b2929292b2d292b2d2f2f31302e31302b2b2b2d2f3131302a2a2c2a2e302f302c2c2e302b2b2d2f2d2d2f2c2c2e2e2d)]
  | 2 => [(-5, -1, 0x332b312934322c2a302e30323231312f2a2c2a2a2a2c2c2e2f313133323033322d2b2b2b2d2f2b2d2f3131302b2b2b2d303231322c2c2e2c2e302c2c2f312d2d2d2f2d2e302e2e2f),
      (-5, 1, 0x2a2228202b292321272527292927272521232121212323242728282a29272a2924222222242622242628282622222224272928292323252325272323262824242426242527252526),
      (-5, 4, 0x2c2826222b2b2727292727252525232325252321212222222a2a2a2a2927282728282626262624242826242424222223292928272725252327252523282826242626242727252526),
      (-5, 6, 0x34312e2b3333303031302f2d2d2d2b2b2e2e2c2a2a2a2a2a32323232312f302f31312f2f2f2e2d2d302e2c2c2d2b2b2b3131302f302e2e2c2f2d2e2c30302f2d2f2e2d302f2e2e2f),
      (-4, -1, 0x2a2428202b292523272527292928282621232123212523252628282a2a292a2a24222224262824262628282722242224272929292325272525272323262824262426242527252526),
      (-4, 1, 0x211b1f1722201c1a1e1c1e20201e1e1c181a181a181c1a1b1e1f1f21212021211b19191b1d1f1b1d1d1f1f1d191b191b1e2020201a1c1e1c1c1e1a1a1d1f1b1d1b1d1b1c1e1c1c1d),
      (-4, 3, 0x23211d1922222020201e1e1c1c1c1a1a1c1c1a1a181b19192121212121201f1f1f1f1d1f1f1f1d1d1f1d1b1b1b1b191a2020201e1e1e1e1c1e1c1c1a1f1f1d1d1d1d1b1e1e1c1c1d),
      (-4, 5, 0x2b2a25222a2a292928272624242422222525232321232121292929292928272728282628282726262725232324242222282828262727272526242523272726262625242726252526),
      (-3, -3, 0x302c312d31302d2c2e2e3034323434332c2d2c302e3230322d2f2d31333233332c2b2b2d2f312f312f3333332d312f312e3232322c2e303030322e302f312d2f2f312f2e302e302f),
      (-3, -2, 0x28242824292725232525272b292b2b2a2324232725292729242624282a292a2a2322222426282628262a2a2a24282628252929292325272727292527262824262628262527252726),
      (-3, -1, 0x231d1f1b24221e1c1e1c1e22202222211a1b1a1e1c201e201f211f23232223231d1b1b1d1f211f211d2121211b1f1d1f202222221c1e20201e201c1e1f211d1f1d1f1d1e201e1e1f),
      (-3, 0, 0x1e181a141f1d19171917191d1b1c1c1a15161517151917191b1c1a1e1e1d1e1e181616181a1c181a181c1c1b161816181b1d1d1d17191b19191b17171a1c181a181a18191b19191a),
      (-3, 1, 0x1a1616101b191715151315191717171511121113111513141718161a1a191a1a14141216181816161418181612141214171919191317171515171313161814161416141517151516),
      (-3, 2, 0x1c1a14121b1b1919171515151315131315141313111412121a1a181a1a19181818181618181816161616141414141213191919171717171517151513181816161616141717151516),
      (-3, 3, 0x201e18161f1f1d1d1b1919191719171719181717151816161e1e1c1e1e1d1c1c1c1c1a1c1c1c1a1a1a1a1818181816171d1d1d1b1b1b1b191b1919171c1c1a1a1a1a181b1b19191a),
      (-3, 4, 0x24231c1b232322221f1e1d1d1b1d1b1b1e1d1c1c1a1c1a1a222220222221202021211f2121201f1f1e1e1c1c1d1d1b1b2121211f2020201e1f1d1e1c20201f1f1f1e1d201f1e1e1f),
      (-3, 5, 0x292a21242828292924242222202220202726252323232121272725272726252528282828282726262323212126242222262626242727272524222523252526262523242624252425),
      (-3, 6, 0x30332a2d2f2f32322d2d2b2929292929302f2e2c2c2c2a2a30302e2e2e2d2c2c31313131302e2f2e2c2a2a2a2f2d2b2b2f2d2d2b30302f2e2d2b2e2c2e2c2f2f2e2c2d2f2d2e2d2e),
      (-2, -1, 0x1c181a161d1b19171717191d1b1d1d1c15161519171b191b181a181c1e1d1e1e171616181a1c1a1c181c1c1c161a181a191d1d1d17191b1b191b17191a1c181a181a18191b19191a),
      (-2, 1, 0x15130f0b16141412100e0e12101210100e0d0c0e0c100e0f131311151514151511110f13131311110f1311110d0f0d0f121414141012121010120e0e11130f110f110f1012101011),
      (-2, 3, 0x1d1e15161c1c1d1d181716161416141419181717151715151b1b191b1b1a19191c1c1a1c1c1b1a1a17171515181816161a1a1a181b1b1b191816191719191a1a1917181a18191819),
      (-1, -3, 0x26232724272624232424262a282a2a2a2323232725292729232523272929292922222224262826282529292924282628242828282325272726282527252724262627262526252726),
      (-1, -2, 0x1e1b1e1b1f1d1c1a1b1b1d211f2121211a1a1a1e1c201e201a1c1a1e202020201919191b1d1f1d1f1c2020201b1f1d1f1b1f1f1f1a1c1e1e1d1f1c1e1c1e1b1d1d1e1d1c1d1c1e1d),
      (-1, -1, 0x171615121816171512121418161818181111111513171517131513171919191912141216181818181317171712161416141818181317171714161315151714161415141516151516),
      (-1, 0, 0x12110e0d131112100d0d0d110f1311130c0c0c100e1210120f100e12141414140e0f0d11131313130e1210120d110f110f1313130e1212120f110e1010120f110f100f1011101011),
      (-1, 1, 0x12130a0d131114120d0b0b0d0b0f0d0e0e0c0c100e110f0f10100e121212101011110f13131313130c0e0c0e0d110f100f11110f101212120d0d0e100e100f110e0e0f0f0f100f10),
      (-1, 2, 0x181a101217171919131211110f1210101513131311131111161614161616141418181618181716161212101114141212151515131717171513111513141416161412141513151314),
      (-1, 3, 0x1f21171b1e1e20201a1a1818161917171e1c1c1a1a1a18181d1d1b1d1d1d1b1b1f1f1f1f1f1e1d1d191917181d1b19191c1c1c1a1e1e1e1c1a181c1a1b1b1d1d1b191b1c1a1c1a1b),
      (-1, 4, 0x262a2024252529292323211f1f2020202725252323232121262624242424222228282828272526252220202126242222252323212727262523212523242226262422242523252324),
      (0, -1, 0x151611141614171510101014121614161111131715171717111311151717171712141216181818181115131512161616121616161317171712141315131514161313141414151415),
      (0, 1, 0x14180e14151319170f100f110f1311121311131715151513121210141616141415161418181718181012101212161614111515131517171711111315121414161212141313151314),
      (1, -2, 0x1a1d1a1d1b191e1c1919191d1b1f1d1f1a1a1c201e2020201818181a1c1e1c1e191b191d1f1f1f1f1a1e1c1e1b1f1f1f191b1d1d1a1e1e1e1b1d1c1e1a1c1b1d1c1c1d1b1b1c1d1c),
      (1, -1, 0x171a151818161b1914141418161a181a1515171b191b1b1b15151517191b191b1618161a1c1c1c1c15191719161a1a1a16181a1a171b1b1b161817191719181a1717181818191819),
      (1, 0, 0x161c121817151d1b13141315131715171715171b191a1a1816141416181a1618191a181c1c1b1c1c14161416161a1a1915171917191b1b1b151517191618181a1616181717191718),
      (1, 1, 0x191f151d1a18201e16181618161a18191c1a1c1e1e1c1c1a191717191b1d191b1c1d1d1f1f1e1f1f171917191b1d1d1b181a1c1a1c1e1e1e18181a1c191b1b1d19191b1a1a1c1a1b),
      (2, -3, 0x222523262322262522222226242826282323252927292929212121232527252722242226282828282327252724282828222426262327272724262527232524262525262424252625),
      (2, -1, 0x1b21191d1c1a22201819181c1a1e1c1e1c1a1c201e20201f1b19191b1d1f1d1f1d1f1d2121202121191d1b1d1b1f1f1f1a1c1e1e1e2020201a1c1c1e1b1d1d1f1b1b1d1c1c1e1c1d),
      (2, 1, 0x20281e26211f29271f211f1f1f2121222523252727252523222020202224202225262628272528272020202224262624212123212527262721212325222224262222242323252324),
      (3, -2, 0x222622262321272521222125232725272323252927292928212020222426242622242226282728282226242624282828212325252327272723252527222424262424262323252524),
      (3, -1, 0x22281e26232129271f211f211f2321232523252727262624222020222426222424262628282728282022202224262625212325232527272721212325222424262222242323252324),
      (4, -3, 0x2a2e2b2f2b2a2f2e2a2b2a2e2c302e302c2c2e32303232312a29292b2d2f2d2f2b2d2b2f313031312b2f2d2f2d3131312a2c2e2e2c3030302c2e2e302b2d2d2f2d2d2f2c2c2e2e2d),
      (4, -1, 0x2931272f2a283230282a2828282a2a2c2e2c2e30302f2f2d2b2929292b2d292b2d2f2f31302e31302929292b2d2f2f2e2a2a2c2a2e302f302a2a2c2e2b2b2d2f2b2b2d2c2c2e2c2d)]
  | 3 => [(-5, -1, 0x332d2f2934322e2c2e2c2e323031312f2a2b2a2c2a2e2c2e2f312f33333233332d2b2b2d2f312d2f2d3131302b2d2b2d303232322c2e302e2e302c2c2f312d2f2d2f2d2e302e2e2f),
      (-5, 1, 0x2a2426202b292523252325292727272521222123212523242728262a2a292a2a24222224262824262428282622242224272929292325272525272323262824262426242527252526),
      (-5, 4, 0x2c2a24222b2b2929272525252325232325242323212422222a2a282a2a29282828282628282826262626242424242223292929272727272527252523282826262626242727252526),
      (-5, 6, 0x34332c2b333332322f2e2d2d2b2d2b2b2e2d2c2c2a2c2a2a323230323231303031312f3131302f2f2e2e2c2c2d2d2b2b3131312f3030302e2f2d2e2c30302f2f2f2e2d302f2e2e2f),
      (-5, 7, 0x39383130383837373433323230323030333231312f312f2f373735373736353536363436363534343333313132323030363636343535353334323331353534343433323534333334),
      (-4, -2, 0x312d2f2b32302e2c2c2c2e32303232312a2b2a2e2c302e302d2f2d31333233332c2b2b2d2f312f312d3131312b2f2d2f2e3232322c2e30302e302c2e2f312d2f2d2f2d2e302e2e2f),
      (-4, 2, 0x211f1b172220201e1c1a1a1e1c1e1c1c1a19181a181c1a1b1f1f1d21212021211d1d1b1f1f1f1d1d1b1f1d1d191b191b1e2020201c1e1e1c1c1e1a1a1d1f1b1d1b1d1b1c1e1c1c1d),
      (-4, 5, 0x2d2c25242c2c2b2b282726262426242427262525232523232b2b292b2b2a29292a2a282a2a29282827272525262624242a2a2a282929292728262725292928282827262928272728),
      (-4, 6, 0x32332a2b313132322d2c2b2b292b29292e2d2c2c2a2c2a2a30302e30302f2e2e31312f3131302f2f2c2c2a2a2d2d2b2b2f2f2f2d3030302e2d2b2e2c2e2e2f2f2e2c2d2f2d2e2d2e),
      (-3, 1, 0x1e1a18141f1d1b191917171b191b191915161517151917181b1c1a1e1e1d1e1e1818161a1c1c1a1a181c1a1a161816181b1d1d1d171b1b19191b17171a1c181a181a18191b19191a),
      (-3, 2, 0x1e1c16141f1d1d1b191717191719171717161517151816161c1c1a1e1e1d1c1c1a1a181c1c1c1a1a181a1818161816171b1d1d1b191b1b19191917171a1c181a181a18191b19191a),
      (-2, -2, 0x272425222826252322222428262828282121212523272527232523272929292922222224262826282327272722262426242828282325272724262325252724262425242526252526),
      (-2, 0, 0x1b1a17161c1a1b191616161a181c1a1c15151519171b191b1819171b1d1d1d1d1718161a1c1c1c1c171b191b161a181a181c1c1c171b1b1b181a1719191b181a181918191a19191a),
      (-2, 1, 0x191813121a18191714121216141816171311111513171516171715191919191916161418181818181317151712161416161818181517171714161315151714161415141516151516),
      (-2, 2, 0x1b1c13141c1a1d1b161414161417151517151517151816161919171b1b1b19191a1a181c1c1c1a1a1517151616181617181a1a18191b1b19161617171719181a1717181818191819),
      (-2, 4, 0x282a202227272929232221211f2220202523232321232121262624262626242428282628282726262222202124242222252525232727272523212523242426262422242523252324),
      (-1, -1, 0x1e1d1a191f1d1e1c1919191d1b1f1d1f1818181c1a1e1c1e1a1c1a1e20202020191b191d1f1f1f1f1a1e1c1e191d1b1d1b1f1f1f1a1e1e1e1b1d1a1c1c1e1b1d1b1c1b1c1d1c1c1d),
      (-1, 0, 0x191a15161a181b1914141418161a181a15151519171b191b161715191b1b1b1b1718161a1c1c1c1c15191719161a181a161a1a1a171b1b1b161817191719181a1717181818191819),
      (-1, 1, 0x191c13161a181d1b141414161418161717151519171a1818171715191b1b1919191a181c1c1c1c1c15171517161a1819161a1a18191b1b1b161617191719181a1717181818191819),
      (-1, 2, 0x1d1f15191e1c201e18171618161a18191a18181c1a1c1a1a1b1b191d1d1d1b1b1d1d1b1f1f1e1f1f17191719191d1b1b1a1c1c1a1c1e1e1e18181a1c191b1b1d19191b1a1a1c1a1b),
      (1, -2, 0x232621242422272520202024222624262121232725272727212121232527252722242226282828282125232522262626222426262327272722242325232524262323242424252425),
      (1, 1, 0x22281e24232129271f201f211f2321222321232725252523222020222426222425262428282728282022202222262624212325232527272721212325222424262222242323252324),
      (3, -2, 0x2b2f292d2c2a302e2829282c2a2e2c2e2a2a2c302e30302f2a29292b2d2f2d2f2b2d2b2f31303131292d2b2d2b2f2f2f2a2c2e2e2c3030302a2c2c2e2b2d2d2f2b2b2d2c2c2e2c2d),
      (3, -1, 0x2b31272d2c2a32302829282a282c2a2c2c2a2c302e2f2f2d2b29292b2d2f2b2d2d2f2d3131303131292b292b2b2f2f2e2a2c2e2c2e3030302a2a2c2e2b2d2d2f2b2b2d2c2c2e2c2d)]
  | 4 => [(-7, 9, 0x49484140484847474443424240424040434241413f413f3f474745474746454546464446464544444343414142424040464646444545454344424341454544444443424544434344),
      (-6, 7, 0x3d3c35343c3c3b3b383736363436343437363535333533333b3b393b3b3a39393a3a383a3a39383837373535363634343a3a3a383939393738363735393938383837363938373738),
      (-6, 9, 0x47483f4046464747424140403e403e3e434241413f413f3f4545434545444343464644464645444441413f3f42424040444444424545454342404341434344444341424442434243),
      (-5, 2, 0x2a2624202b292725252323272527252521222123212523242728262a2a292a2a24242226282826262428262622242224272929292327272525272323262824262426242527252526),
      (-5, 3, 0x2a2822202b292927252323252325232323222123212422222828262a2a29282826262428282826262426242422242223272929272527272525252323262824262426242527252526),
      (-5, 7, 0x3b3c33343a3a3b3b3635343432343232373635353335333339393739393837373a3a383a3a3938383535333336363434383838363939393736343735373738383735363836373637),
      (-3, 1, 0x221f1c1b2321201e1d1b1b1f1d211f201a1a1a1e1c201e1f1f201e22222222221d1d1b1f212121211c201e201b1f1d1f1f2121211c2020201d1f1c1e1e201d1f1d1e1d1e1f1e1e1f),
      (-3, 2, 0x22211a19232122201d1b1b1d1b1e1c1c1c1a1a1c1a1d1b1b20201e22222220201f1f1d2121211f1f1c1e1c1d1b1d1b1c1f21211f1e20201e1d1d1c1c1e201d1f1d1e1d1e1f1e1e1f),
      (-2, -1, 0x272623222826272522222226242826282121212523272527232523272929292922242226282828282327252722262426242828282327272724262325252724262425242526252526),
      (-2, 1, 0x1e211a1b1f1d22201919191d1b1f1d1e1c1a1a1e1c201e1f1c1c1a1e202020201e1f1d21212121211a1e1c1e1b1f1d1f1b1f1f1f1e2020201b1d1c1e1c1e1d1f1c1c1d1d1d1e1d1e),
      (-2, 3, 0x26281e202725292721201f211f2220202321212321232121242422262626242426262428282726262022202122242222232525232527272521212323222424262222242323252324),
      (-1, -1, 0x252621222624272520202024222624262121212523272527212321252727272722242226282828282125232522262426222626262327272722242325232524262323242424252425),
      (-1, 2, 0x24281e22252329271f201f211f2321222321212523252323222220242626242425262428282728282022202222262424212525232527272721212325222424262222242323252324)]
  | 5 => [(-4, 2, 0x292823202a28292724222226242725252321212321252324272725292929292926262428282826262327252622242224262828282527272524262323252724262425242526252526),
      (-3, 1, 0x272623222826272522222226242826272121212523272526242523272929292923242226282828282327252722262426242828282327272724262325252724262425242526252526),
      (-3, 2, 0x27281f222826292722202022202422232321212523262424252523272727252526262428282828282123212322262425242626242527272722222325232524262323242424252425)]
  | 6 => [(-5, 2, 0x322f2c293331302e2d2b2b2f2d302e2e2a2a2a2c2a2e2c2d2f302e32323232322d2d2b2f31312f2f2c302e2f2b2d2b2d2f3131312c30302e2d2f2c2c2e302d2f2d2e2d2e2f2e2e2f),
      (-5, 3, 0x32312a29333132302d2b2b2d2b2e2c2c2c2a2a2c2a2d2b2b30302e32323230302f2f2d3131312f2f2c2e2c2d2b2d2b2c2f31312f2e30302e2d2d2c2c2e302d2f2d2e2d2e2f2e2e2f),
      (-4, 1, 0x302f2c2b312f302e2b2b2b2f2d312f302a2a2a2e2c302e2f2d2e2c30323232322c2d2b2f313131312c302e302b2f2d2f2d3131312c3030302d2f2c2e2e302d2f2d2e2d2e2f2e2e2f),
      (-4, 3, 0x30312829312f32302b29292b292c2a2a2c2a2a2c2a2d2b2b2e2e2c3030302e2e2f2f2d3131312f2f2a2c2a2b2b2d2b2c2d2f2f2d2e30302e2b2b2c2c2c2e2d2f2c2c2d2d2d2e2d2e),
      (-3, 1, 0x2e2f2a2b2f2d302e2929292d2b2f2d2e2a2a2a2e2c302e2f2b2c2a2e303030302c2d2b2f313131312a2e2c2e2b2f2d2f2b2f2f2f2c3030302b2d2c2e2c2e2d2f2c2c2d2d2d2e2d2e),
      (-3, 2, 0x2e31282b2f2d32302929292b292d2b2c2c2a2a2e2c2f2d2d2c2c2a2e30302e2e2e2f2d31313131312a2c2a2c2b2f2d2e2b2f2f2d2e3030302b2b2c2e2c2e2d2f2c2c2d2d2d2e2d2e)]
  | _ => []

def packedBase (z : Vec) : ℕ :=
  match (baseRows z.x).find? (fun (y, w, _) => y == z.y && w == z.z) with
  | some (_, _, packed) => packed
  | none => 0

def decodeDistance (u packed : ℕ) : ℕ :=
  (packed >>> (8 * (u-1))) % 256

def baseDistance (u : ℕ) (z : Vec) : ℕ :=
  decodeDistance u (packedBase z)

/-- Factor a row into the common distance increment and its packed representative. -/
def distanceRowForCone (z : Vec) (c : Cone) : ℕ × ℕ :=
  let coordinates := fun k => (c.dual k).dot z
  let representative := supportCoordinate coordinates
  (packedBase (c.point representative),
    ∑ k, (c.ray k).length * (coordinates k - representative k).toNat)

def distanceRow (z : Vec) : ℕ × ℕ :=
  match cones.find? (containsCell z) with
  | none => (0, 0)
  | some c => distanceRowForCone z c

def readDistanceRow (u : ℕ) (row : ℕ × ℕ) : ℕ :=
  decodeDistance u row.1 + row.2

theorem readDistanceRow_eq (v : Vertex) :
    readDistanceRow v.1 (distanceRow (cell v)) = executableDistance baseDistance v := by
  cases h : cones.find? (containsCell (cell v)) <;>
    simp [distanceRow, distanceRowForCone, executableDistance, h, readDistanceRow, decodeDistance,
      distanceInCone, baseDistance]

theorem readDistanceRow_candidate (checked : PairsChecked) (v : Vertex) :
    readDistanceRow v.1 (distanceRow (cell v)) = candidateDistance baseDistance v :=
  (readDistanceRow_eq v).trans (executableDistance_eq baseDistance checked v)


end A299898

namespace A299898

def coneFace (c : Cone) (x : Fin 3 → ℤ) : Finset Ray :=
  (positiveIndices x).image c.ray

theorem ray_eq_of_shared (a b : Cone) (ha : a ∈ cones) (hb : b ∈ cones)
    (i j : Fin 3) (shared : a.shared b i = some j) :
    a.ray i = b.ray j := by
  have len := ray_length_eq a b ha hb i j shared
  have vec := shared_vector shared
  generalize a.ray i = r at len vec ⊢
  generalize b.ray j = s at len vec ⊢
  cases r
  cases s
  simp_all [Ray.vector]

theorem coneFace_eq (pairs : PairsChecked) (a b : Cone) (ha : a ∈ cones) (hb : b ∈ cones)
    (x y : Fin 3 → ℤ) (same : a.point x = b.point y)
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k) : coneFace a x = coneFace b y := by
  have sub (c d : Cone) (hc : c ∈ cones) (hd : d ∈ cones) (v w : Fin 3 → ℤ)
      (eq : c.point v = d.point w) (hnv : ∀ k, 0 ≤ v k) (hnw : ∀ k, 0 ≤ w k) :
      coneFace c v ⊆ coneFace d w := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨j, shared, positive⟩ := positive_coordinate_shared c d (pairs c d hc hd)
      (cone_det hd) v w eq hnv hnw i ((mem_positiveIndices v i).mp hi)
    exact Finset.mem_image.mpr ⟨j, (mem_positiveIndices w j).mpr positive,
      (ray_eq_of_shared c d hc hd i j shared).symm⟩
  exact Finset.Subset.antisymm (sub a b ha hb x y same hx hy) (sub b a hb ha y x same.symm hy hx)

def supportMasks : List (Fin 3 → ℤ) :=
  (List.range 2).flatMap fun (x : ℕ) => (List.range 2).flatMap fun (y : ℕ) =>
    (List.range 2).map fun (z : ℕ) => ![(x : ℤ), (y : ℤ), (z : ℤ)]

theorem support_mem_masks (x : Fin 3 → ℤ) : supportCoordinate x ∈ supportMasks := by
  have bound (k : Fin 3) : supportCoordinate x k = 0 ∨ supportCoordinate x k = 1 := by
    unfold supportCoordinate
    split <;> simp
  have castEq (k : Fin 3) :
      ((supportCoordinate x k).toNat : ℤ) = supportCoordinate x k := by
    rcases bound k with eq | eq <;> simp [eq]
  have lt (k : Fin 3) : (supportCoordinate x k).toNat < 2 := by
    rcases bound k with eq | eq <;> simp [eq]
  simp only [supportMasks, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨(supportCoordinate x 0).toNat, lt 0, (supportCoordinate x 1).toNat, lt 1,
    (supportCoordinate x 2).toNat, lt 2, ?_⟩
  funext k
  fin_cases k <;> simp [castEq]

theorem coneFace_support (c : Cone) (x : Fin 3 → ℤ) :
    coneFace c (supportCoordinate x) = coneFace c x := by
  have support : positiveIndices (supportCoordinate x) = positiveIndices x := by
    ext k
    by_cases h : 0 < x k <;> simp [supportCoordinate, h]
  rw [coneFace, coneFace, support]

abbrev FaceChart := Cone × (Fin 3 → ℤ)

def charts : List FaceChart :=
  cones.flatMap fun c => supportMasks.map fun x => (c, x)

def chartFace (chart : FaceChart) : Finset Ray := coneFace chart.1 chart.2

def openFaces : Finset (Finset Ray) := (charts.map chartFace).toFinset

theorem coneFace_listed (c : Cone) (hc : c ∈ cones) (x : Fin 3 → ℤ) :
    coneFace c x ∈ openFaces := by
  rw [← coneFace_support c x]
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨(c, supportCoordinate x), List.mem_flatMap.mpr
      ⟨c, hc, List.mem_map.mpr ⟨supportCoordinate x, support_mem_masks x, rfl⟩⟩, rfl⟩)

def chartFor (f : Finset Ray) : Option FaceChart :=
  charts.find? fun chart => decide (chartFace chart = f)

theorem chartFor_sound {f : Finset Ray} {chart : FaceChart} (h : chartFor f = some chart) :
    chart.1 ∈ cones ∧ chart.2 ∈ supportMasks ∧ chartFace chart = f := by
  have mem : chart ∈ charts := List.mem_of_find?_eq_some h
  obtain ⟨c, hc, mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  exact ⟨hc, hx, of_decide_eq_true
    (List.find?_some (p := fun c => decide (chartFace c = f)) h)⟩

theorem chartFor_exists {f : Finset Ray} (hf : f ∈ openFaces) : ∃ chart, chartFor f = some chart := by
  obtain ⟨chart, member, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
  cases h : chartFor f with
  | some c => exact ⟨c, rfl⟩
  | none =>
    exact False.elim ((List.find?_eq_none.mp h chart member) (decide_eq_true eq))

noncomputable def faceAt (z : Vec) : Finset Ray :=
  let cover := cone_coverage z
  coneFace (Classical.choose cover) (Classical.choose (Classical.choose_spec cover).2)

theorem faceAt_of_cone (pairs : PairsChecked) (z : Vec) (c : Cone) (hc : c ∈ cones)
    (x : Fin 3 → ℤ) (point : c.point x = z) (nonneg : ∀ k, 0 ≤ x k) :
    faceAt z = coneFace c x := by
  let cover := cone_coverage z
  exact coneFace_eq pairs _ c (Classical.choose_spec cover).1 hc _ x
    ((Classical.choose_spec (Classical.choose_spec cover).2).1.trans point.symm)
    (Classical.choose_spec (Classical.choose_spec cover).2).2 nonneg

theorem faceAt_listed (z : Vec) : faceAt z ∈ openFaces :=
  coneFace_listed _ (Classical.choose_spec (cone_coverage z)).1 _


end A299898

namespace A299898

open OMA.S_oeis_a299898

def smallCoordinates : List (Fin 3 → ℤ) :=
  (List.range 4).flatMap fun (x : ℕ) => (List.range 4).flatMap fun (y : ℕ) =>
    (List.range 4).map fun (z : ℕ) => ![(x : ℤ), (y : ℤ), (z : ℤ)]

theorem smallCoordinates_complete (x : Fin 3 → ℤ)
    (bound : ∀ k, 0 ≤ x k ∧ x k ≤ 3) : x ∈ smallCoordinates := by
  have coord (k : Fin 3) : ((x k).toNat : ℤ) = x k :=
    Int.toNat_of_nonneg (bound k).1
  have lt (k : Fin 3) : (x k).toNat < 4 := by
    have h := (bound k).2
    have eq := coord k
    omega
  simp only [smallCoordinates, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨(x 0).toNat, lt 0, (x 1).toNat, lt 1, (x 2).toNat, lt 2, ?_⟩
  funext k
  fin_cases k <;> simp [coord]

def atCell (u : ℕ) (z : Vec) : Vertex := (u, z.x, z.y, z.z)

@[simp] theorem cell_atCell (u : ℕ) (z : Vec) : cell (atCell u z) = z := by
  cases z
  rfl

@[simp] theorem atCell_cell (v : Vertex) : atCell v.1 (cell v) = v := by
  rcases v with ⟨u, x, y, z⟩
  rfl

def checkBaseCell (z : Vec) : Bool :=
  (List.range 72).all fun k =>
    checkBellmanAt (executableDistance baseDistance) (atCell (k+1) z)

def checkSmallCone (c : Cone) : Bool :=
  smallCoordinates.all fun coordinates => checkBaseCell (c.point coordinates)

theorem finite_bellman_of_checked (pairs : PairsChecked)
    (checked : ∀ c ∈ cones, checkSmallCone c = true) :
    ∀ v, ArchivedVertex v → ConeSmall v → BellmanAt (candidateDistance baseDistance) v := by
  intro v valid small
  obtain ⟨c, member, coordinates, p, bounds⟩ := small
  have checkCell : checkBaseCell (c.point coordinates) = true :=
    List.all_eq_true.mp (checked c member) coordinates (smallCoordinates_complete coordinates bounds)
  have vertexRange : v.1-1 ∈ List.range 72 := by
    have upper := valid.2
    simp only [List.mem_range]
    omega
  have checkVertex :=
    List.all_eq_true.mp checkCell (v.1-1) vertexRange
  have index : v.1 - 1 + 1 = v.1 := by have h := valid.1; omega
  change checkBellmanAt _ (atCell (v.1-1+1) (c.point coordinates)) = true at checkVertex
  rw [index, p, atCell_cell] at checkVertex
  have sound := checkBellmanAt_sound _ _ checkVertex
  have same : executableDistance baseDistance = candidateDistance baseDistance :=
    funext (executableDistance_eq baseDistance pairs)
  rwa [same] at sound

set_option maxHeartbeats 0 in
def origin_cell_checked : checkBaseCell ⟨0, 0, 0⟩ = true := by
  decide +kernel


end A299898

namespace A299898

theorem dot_point (axis : Vec) (c : Cone) (x : Fin 3 → ℤ) :
    axis.dot (c.point x) = ∑ i, axis.dot (c.ray i).vector * x i := by
  simp [Vec.dot, Cone.point, Vec.add, Vec.scale, Fin.sum_univ_three, Cone.ray]
  ring

theorem coordinates_of_face (pairs : PairsChecked) (c : Cone) (hc : c ∈ cones)
    (mask : Fin 3 → ℤ) (z : Vec) (face : faceAt z = coneFace c mask) :
    let coordinates := fun i => (c.dual i).dot z
    (∀ i, 0 ≤ coordinates i) ∧ positiveIndices coordinates = positiveIndices mask := by
  obtain ⟨b, hb, y, point, hy⟩ := cone_coverage z
  have rays : coneFace b y = coneFace c mask :=
    (faceAt_of_cone pairs z b hb y point hy).symm.trans face
  have nonneg : ∀ i, 0 ≤ (c.dual i).dot z := by
    intro i
    rw [← point, dot_point]
    apply Finset.sum_nonneg
    intro k _
    rcases eq_or_lt_of_le (hy k) with zero | pos
    · rw [← zero, mul_zero]
    · have inFace : b.ray k ∈ coneFace b y :=
        Finset.mem_image.mpr ⟨k, (mem_positiveIndices y k).mpr pos, rfl⟩
      rw [rays] at inFace
      obtain ⟨j, _, equal⟩ := Finset.mem_image.mp inFace
      rw [← equal, dual_dot_ray c (cone_det hc)]
      split <;> simp [hy k]
  have cPoint := point_of_dual c (cone_det hc) z
  have cFace := (faceAt_of_cone pairs z c hc _ cPoint nonneg).symm.trans face
  refine ⟨nonneg, ?_⟩
  apply Finset.Subset.antisymm
  · intro i hi
    have h : c.ray i ∈ coneFace c (fun k => (c.dual k).dot z) :=
      Finset.mem_image.mpr ⟨i, hi, rfl⟩
    rw [cFace] at h
    obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp h
    have e : j = i := ray_vector_injective c (cone_det hc) (congrArg Ray.vector eq)
    simpa [e] using hj
  · intro i hi
    have h : c.ray i ∈ coneFace c mask := Finset.mem_image.mpr ⟨i, hi, rfl⟩
    rw [← cFace] at h
    obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp h
    have e : j = i := ray_vector_injective c (cone_det hc) (congrArg Ray.vector eq)
    simpa [e] using hj

abbrev SupportedCoordinates (mask : Fin 3 → ℤ) :=
  {x : Fin 3 → ℤ // (∀ i, 0 ≤ x i) ∧ positiveIndices x = positiveIndices mask}

abbrev FacePoints (f : Finset Ray) := {z : Vec // faceAt z = f}

noncomputable def faceEquiv (pairs : PairsChecked) (c : Cone) (hc : c ∈ cones)
    (mask : Fin 3 → ℤ) : SupportedCoordinates mask ≃ FacePoints (coneFace c mask) where
  toFun x := ⟨c.point x.1, by
    rw [faceAt_of_cone pairs _ c hc x.1 rfl x.2.1, coneFace, coneFace, x.2.2]⟩
  invFun z := ⟨fun i => (c.dual i).dot z.1, coordinates_of_face pairs c hc mask z.1 z.2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    exact point_coord c (cone_det hc) x.1 i
  right_inv z := by
    apply Subtype.ext
    exact point_of_dual c (cone_det hc) z.1

theorem representative_of_support (c : Cone) (x mask : Fin 3 → ℤ)
    (same : positiveIndices x = positiveIndices mask) :
    c.point (supportCoordinate x) = c.point (supportCoordinate mask) := by
  congr 1
  funext i
  have positive : (0 < x i) ↔ (0 < mask i) := by
    rw [← mem_positiveIndices, ← mem_positiveIndices, same]
  simp only [supportCoordinate, positive]

theorem height_at_face (pairs : PairsChecked) (u : ℕ) (c : Cone) (hc : c ∈ cones)
    (mask : Fin 3 → ℤ) (x : SupportedCoordinates mask) :
    candidateDistance baseDistance (u, (c.point x.1).x, (c.point x.1).y, (c.point x.1).z) =
      baseDistance u (c.point (supportCoordinate mask)) +
        ∑ k, (c.ray k).length * (x.1 k - supportCoordinate x.1 k).toNat := by
  let z := c.point x.1
  let v : OMA.S_oeis_a299898.Vertex := (u, z.x, z.y, z.z)
  have coord : cell v = z := vec_eq_of_fields rfl rfl rfl
  change candidateDistance baseDistance v = _
  rw [candidateDistance_of_cone baseDistance pairs v c hc x.1 coord.symm x.2.1]
  unfold distanceInCone
  rw [representative_of_support c x.1 mask x.2.2]

abbrev FaceMultiplicity (mask : Fin 3 → ℤ) := ↥(positiveIndices mask) → ℕ

def putMultiplicity (mask : Fin 3 → ℤ) (counts : FaceMultiplicity mask) (i : Fin 3) : ℤ :=
  if h : i ∈ positiveIndices mask then (counts ⟨i, h⟩ : ℤ) + 1 else 0

theorem putMultiplicity_supported (mask : Fin 3 → ℤ) (counts : FaceMultiplicity mask) :
    (∀ i, 0 ≤ putMultiplicity mask counts i) ∧
      positiveIndices (putMultiplicity mask counts) = positiveIndices mask := by
  constructor
  · intro i
    unfold putMultiplicity
    split <;> omega
  · ext i
    by_cases h : i ∈ positiveIndices mask
    · rw [mem_positiveIndices]
      simp only [putMultiplicity, dif_pos h]
      exact iff_of_true (by omega) h
    · rw [mem_positiveIndices]
      simp [putMultiplicity, h]

def excessEquiv (mask : Fin 3 → ℤ) :
    SupportedCoordinates mask ≃ FaceMultiplicity mask where
  toFun x i := (x.1 i - 1).toNat
  invFun counts := ⟨putMultiplicity mask counts, putMultiplicity_supported mask counts⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ positiveIndices mask
    · have pos : 0 < x.1 i := (mem_positiveIndices x.1 i).mp (by rw [x.2.2]; exact h)
      simp only [putMultiplicity, dif_pos h]
      have conv : ((x.1 i - 1).toNat : ℤ) = x.1 i - 1 :=
        Int.toNat_of_nonneg (by omega)
      omega
    · have neg : ¬ 0 < x.1 i := by rw [← mem_positiveIndices, x.2.2]; exact h
      have nonneg := x.2.1 i
      simp only [putMultiplicity, dif_neg h]
      omega
  right_inv counts := by
    funext i
    simp [putMultiplicity, i.property]

def multiplicityWeight (c : Cone) (mask : Fin 3 → ℤ) (counts : FaceMultiplicity mask) : ℕ :=
  ∑ k : ↥(positiveIndices mask), (c.ray k).length * counts k

theorem excess_weight (c : Cone) (mask : Fin 3 → ℤ) (x : SupportedCoordinates mask) :
    (∑ k, (c.ray k).length * (x.1 k - supportCoordinate x.1 k).toNat) =
      multiplicityWeight c mask (excessEquiv mask x) := by
  have same (k : Fin 3) : k ∈ positiveIndices mask ↔ 0 < x.1 k := by
    exact (Iff.of_eq (congrArg (fun s : Finset (Fin 3) => k ∈ s) x.2.2.symm)).trans
      (mem_positiveIndices x.1 k)
  have sumEq :
      (∑ k, (c.ray k).length * (x.1 k - supportCoordinate x.1 k).toNat) =
        ∑ k ∈ positiveIndices mask, (c.ray k).length * (x.1 k - 1).toNat := by
    simp only [positiveIndices, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases yes : 0 < mask k
    · have pos := (same k).mp ((mem_positiveIndices mask k).mpr yes)
      simp [yes, supportCoordinate, pos]
    · have notPos : ¬ 0 < x.1 k := fun h => yes ((mem_positiveIndices mask k).mp ((same k).mpr h))
      have zero : x.1 k = 0 := by have := x.2.1 k; omega
      simp [yes, supportCoordinate, zero]
  rw [sumEq, multiplicityWeight, Finset.univ_eq_attach]
  exact (Finset.sum_attach _ (fun k => (c.ray k).length * (x.1 k - 1).toNat)).symm

theorem height_from_multiplicities (pairs : PairsChecked) (u : ℕ) (c : Cone) (hc : c ∈ cones)
    (mask : Fin 3 → ℤ) (counts : FaceMultiplicity mask) :
    let z := c.point (putMultiplicity mask counts)
    candidateDistance baseDistance (u, z.x, z.y, z.z) =
      baseDistance u (c.point (supportCoordinate mask)) + multiplicityWeight c mask counts := by
  let x := (excessEquiv mask).symm counts
  change candidateDistance baseDistance
    (u, (c.point x.1).x, (c.point x.1).y, (c.point x.1).z) = _
  rw [height_at_face pairs u c hc mask x, excess_weight c mask x]
  simp [x]

noncomputable def faceShellEquiv (pairs : PairsChecked) (u n : ℕ)
    (c : Cone) (hc : c ∈ cones) (mask : Fin 3 → ℤ) :
    { counts : FaceMultiplicity mask //
      baseDistance u (c.point (supportCoordinate mask)) + multiplicityWeight c mask counts = n } ≃
    { z : FacePoints (coneFace c mask) //
      candidateDistance baseDistance (u, z.1.x, z.1.y, z.1.z) = n } :=
  Equiv.subtypeEquiv ((excessEquiv mask).symm.trans (faceEquiv pairs c hc mask)) (by
    intro counts
    change _ ↔ candidateDistance baseDistance
      (u, (c.point (putMultiplicity mask counts)).x, (c.point (putMultiplicity mask counts)).y,
        (c.point (putMultiplicity mask counts)).z) = n
    rw [height_from_multiplicities pairs u c hc mask counts])


end A299898

namespace A299898

open OMA.S_oeis_a299898

structure Arc where
  source : ℕ
  destination : ℕ
  shift : Vec
  deriving DecidableEq

def directedArcs : List Arc :=
  edges.flatMap fun (u, v, x, y, z) =>
    [⟨u, v, ⟨x, y, z⟩⟩, ⟨v, u, ⟨-x, -y, -z⟩⟩]

theorem neighbor_iff_arc (u : ℕ) (z : Vec) (v : Vertex) :
    v ∈ neighbors (atCell u z) ↔
      ∃ e ∈ directedArcs, e.source = u ∧ v = atCell e.destination (z.add e.shift) := by
  constructor
  · intro h
    simp only [neighbors, List.mem_toFinset, List.mem_flatMap] at h
    obtain ⟨⟨a, b, x, y, w⟩, member, h⟩ := h
    simp only [List.mem_append] at h
    rcases h with h | h
    · by_cases eq : u = a
      · simp [atCell, eq] at h
        refine ⟨⟨a, b, ⟨x, y, w⟩⟩, ?_, eq.symm, ?_⟩
        · exact List.mem_flatMap.mpr ⟨(a, b, x, y, w), member, by simp⟩
        · simpa [Vec.add, atCell] using h
      · simp [atCell, eq] at h
    · by_cases eq : u = b
      · simp [atCell, eq] at h
        refine ⟨⟨b, a, ⟨-x, -y, -w⟩⟩, ?_, eq.symm, ?_⟩
        · exact List.mem_flatMap.mpr ⟨(a, b, x, y, w), member, by simp⟩
        · simpa [Vec.add, atCell, sub_eq_add_neg] using h
      · simp [atCell, eq] at h
  · rintro ⟨e, he, source, rfl⟩
    simp only [directedArcs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain ⟨⟨a, b, x, y, w⟩, member, first | second⟩ := he
    · subst e
      simp only [neighbors, List.mem_toFinset, List.mem_flatMap]
      refine ⟨(a, b, x, y, w), member, List.mem_append.mpr (Or.inl ?_)⟩
      simp [atCell, Vec.add, ← source]
    · subst e
      simp only [neighbors, List.mem_toFinset, List.mem_flatMap]
      refine ⟨(a, b, x, y, w), member, List.mem_append.mpr (Or.inr ?_)⟩
      simp [atCell, Vec.add, ← source, sub_eq_add_neg]

def directed_shifts_checked :
    directedArcs.all (fun e => decide (e.shift ∈ shifts)) = true := by
  decide +kernel

def arcsAt (s : Vec) : List Arc := directedArcs.filter fun e => decide (e.shift = s)

def endpointsAt : ℤ → ℤ → ℤ → List (ℕ × ℕ)
  | -1, 0, 0 => [(62, 33), (63, 33), (63, 34), (62, 35), (64, 35), (63, 36), (64, 36)]
  | -1, 1, -1 => [(52, 66), (60, 68), (69, 71), (70, 72)]
  | -1, 1, 0 => [(54, 41), (55, 41), (55, 42), (54, 43), (56, 43), (55, 44), (56, 44)]
  | 0, -1, 0 => [(42, 34), (45, 37), (60, 52), (61, 53), (67, 65), (68, 66), (70, 69), (72, 71)]
  | 0, -1, 1 => [(46, 49), (46, 50), (47, 49), (47, 51), (48, 50), (48, 51), (48, 53)]
  | 0, 0, -1 => [(57, 38), (58, 38), (57, 39), (59, 39), (58, 40), (59, 40), (61, 40)]
  | 0, 0, 0 => [(1, 2), (2, 1), (1, 3), (3, 1), (1, 4), (4, 1), (1, 5), (5, 1),
      (2, 6), (6, 2), (2, 7), (7, 2), (2, 8), (8, 2), (3, 6), (6, 3),
      (3, 9), (9, 3), (3, 10), (10, 3), (4, 7), (7, 4), (4, 11), (11, 4),
      (4, 12), (12, 4), (5, 8), (8, 5), (5, 10), (10, 5), (5, 12), (12, 5),
      (6, 13), (13, 6), (6, 14), (14, 6), (7, 15), (15, 7), (7, 16), (16, 7),
      (8, 14), (14, 8), (8, 16), (16, 8), (9, 17), (17, 9), (9, 18), (18, 9),
      (9, 19), (19, 9), (10, 14), (14, 10), (10, 20), (20, 10), (11, 21), (21, 11),
      (11, 22), (22, 11), (11, 23), (23, 11), (12, 16), (16, 12), (12, 24), (24, 12),
      (13, 25), (25, 13), (13, 26), (26, 13), (13, 27), (27, 13), (14, 28), (28, 14),
      (15, 29), (29, 15), (15, 30), (30, 15), (15, 31), (31, 15), (16, 32), (32, 16),
      (17, 27), (27, 17), (17, 33), (33, 17), (17, 34), (34, 17), (18, 33), (33, 18),
      (18, 35), (35, 18), (18, 36), (36, 18), (19, 34), (34, 19), (19, 36), (36, 19),
      (19, 37), (37, 19), (20, 38), (38, 20), (20, 39), (39, 20), (20, 40), (40, 20),
      (21, 31), (31, 21), (21, 41), (41, 21), (21, 42), (42, 21), (22, 41), (41, 22),
      (22, 43), (43, 22), (22, 44), (44, 22), (23, 42), (42, 23), (23, 44), (44, 23),
      (23, 45), (45, 23), (24, 46), (46, 24), (24, 47), (47, 24), (24, 48), (48, 24),
      (25, 49), (49, 25), (25, 50), (50, 25), (25, 51), (51, 25), (26, 50), (50, 26),
      (26, 52), (52, 26), (26, 53), (53, 26), (27, 51), (51, 27), (27, 53), (53, 27),
      (28, 54), (54, 28), (28, 55), (55, 28), (28, 56), (56, 28), (29, 57), (57, 29),
      (29, 58), (58, 29), (29, 59), (59, 29), (30, 58), (58, 30), (30, 60), (60, 30),
      (30, 61), (61, 30), (31, 59), (59, 31), (31, 61), (61, 31), (32, 62), (62, 32),
      (32, 63), (63, 32), (32, 64), (64, 32), (35, 43), (43, 35), (37, 65), (65, 37),
      (37, 66), (66, 37), (38, 56), (56, 38), (39, 65), (65, 39), (45, 67), (67, 45),
      (45, 68), (68, 45), (46, 64), (64, 46), (47, 67), (67, 47), (49, 57), (57, 49),
      (52, 69), (69, 52), (54, 69), (69, 54), (60, 70), (70, 60), (62, 70), (70, 62),
      (65, 71), (71, 65), (66, 71), (71, 66), (67, 72), (72, 67), (68, 72), (72, 68)]
  | 0, 0, 1 => [(38, 57), (38, 58), (39, 57), (39, 59), (40, 58), (40, 59), (40, 61)]
  | 0, 1, -1 => [(49, 46), (50, 46), (49, 47), (51, 47), (50, 48), (51, 48), (53, 48)]
  | 0, 1, 0 => [(34, 42), (37, 45), (52, 60), (53, 61), (65, 67), (66, 68), (69, 70), (71, 72)]
  | 1, -1, 0 => [(41, 54), (41, 55), (42, 55), (43, 54), (43, 56), (44, 55), (44, 56)]
  | 1, -1, 1 => [(66, 52), (68, 60), (71, 69), (72, 70)]
  | 1, 0, 0 => [(33, 62), (33, 63), (34, 63), (35, 62), (35, 64), (36, 63), (36, 64)]
  | _, _, _ => []

def tableMatches (s : Vec) : Bool :=
  decide (endpointsAt s.x s.y s.z = (arcsAt s).map fun e => (e.source, e.destination))

def edge_groups_checked : shifts.all tableMatches = true := by
  decide +kernel

theorem endpointsAt_eq (s : Vec) (hs : s ∈ shifts) :
    endpointsAt s.x s.y s.z = (arcsAt s).map fun e => (e.source, e.destination) :=
  of_decide_eq_true (List.all_eq_true.mp edge_groups_checked s hs)

abbrev DistanceRows := Vec → ℕ × ℕ

abbrev RowsRead (rows : DistanceRows) (distance : Vertex → ℕ) :=
  ∀ u z, readDistanceRow u (rows z) = distance (atCell u z)

def evaluatedArcs (rows : DistanceRows) (z : Vec) : List (ℕ × ℕ × ℕ) :=
  let home := rows z
  shifts.flatMap fun s =>
    let away := rows (z.add s)
    (endpointsAt s.x s.y s.z).map fun (u, v) =>
      (u, readDistanceRow u home, readDistanceRow v away)

theorem evaluatedArcs_spec (rows : DistanceRows) (distance : Vertex → ℕ)
    (reads : RowsRead rows distance) (z : Vec) (u d e : ℕ) :
    (u, d, e) ∈ evaluatedArcs rows z ↔
      d = distance (atCell u z) ∧
        ∃ v ∈ neighbors (atCell u z), e = distance v := by
  change (_ ∈ shifts.flatMap _) ↔ _
  rw [List.mem_flatMap]
  have reduce (s : Vec) (hs : s ∈ shifts) :
      (u, d, e) ∈ (endpointsAt s.x s.y s.z).map
        (fun (q, w) => (q, readDistanceRow q (rows z),
          readDistanceRow w (rows (z.add s)))) ↔
      ∃ arc ∈ directedArcs, arc.shift = s ∧ arc.source = u ∧
        readDistanceRow arc.source (rows z) = d ∧
        readDistanceRow arc.destination (rows (z.add s)) = e := by
    rw [endpointsAt_eq s hs, List.map_map]
    simp [arcsAt, List.mem_map, List.mem_filter, Function.comp_def, and_assoc]
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨arc, member, rfl, source, value, next⟩ := (reduce s hs).mp h
    subst u
    refine ⟨?_, atCell arc.destination (z.add arc.shift), ?_, ?_⟩
    · simpa [atCell, cell] using value.symm.trans
        (reads arc.source z)
    · exact (neighbor_iff_arc _ _ _).mpr ⟨arc, member, rfl, rfl⟩
    · simpa [atCell, cell] using next.symm.trans
        (reads arc.destination (z.add arc.shift))
  · rintro ⟨rfl, v, edge, rfl⟩
    obtain ⟨arc, member, source, rfl⟩ := (neighbor_iff_arc _ _ _).mp edge
    have memShift : arc.shift ∈ shifts :=
      of_decide_eq_true (List.all_eq_true.mp directed_shifts_checked arc member)
    refine ⟨arc.shift, memShift, (reduce arc.shift memShift).mpr ?_⟩
    refine ⟨arc, member, rfl, source, ?_, ?_⟩
    · simpa [atCell, cell, source] using reads arc.source z
    · simpa [atCell, cell] using reads arc.destination (z.add arc.shift)

def descendingSources (evaluations : List (ℕ × ℕ × ℕ)) : List ℕ :=
  evaluations.filterMap fun (u, d, e) => if d = e+1 then some u else none

def descendingMask (evaluations : List (ℕ × ℕ × ℕ)) : ℕ :=
  evaluations.foldl (fun mask (u, d, e) => if d = e+1 then mask ||| (1 <<< u) else mask) 0

theorem descendingMask_testBit (evaluations : List (ℕ × ℕ × ℕ)) (k : ℕ) :
    (descendingMask evaluations).testBit k = (descendingSources evaluations).contains k := by
  have fold (initial : ℕ) : ((evaluations.foldl
      (fun mask (u, d, e) => if d = e+1 then mask ||| (1 <<< u) else mask) initial).testBit k) =
      (initial.testBit k || (descendingSources evaluations).contains k) := by
    induction evaluations generalizing initial with
    | nil => simp [descendingSources]
    | cons arc arcs ih =>
      obtain ⟨u, d, e⟩ := arc
      by_cases h : d = e+1
      · simp only [List.foldl_cons, if_pos h]
        rw [ih]
        simp [descendingSources, h, Nat.shiftLeft_eq, Nat.testBit_two_pow, Bool.or_assoc,
          eq_comm, Bool.beq_eq_decide_eq]
      · simp [List.foldl_cons, ih, descendingSources, h]
  simpa [descendingMask] using fold 0

def checkPackedCell (rows : DistanceRows) (z : Vec) : Bool :=
  let evaluations := evaluatedArcs rows z
  let descending := descendingMask evaluations
  let home := rows z
  evaluations.all (fun (_, d, e) => decide (d ≤ e+1)) &&
    (List.range 72).all fun k =>
      let v := atCell (k+1) z
      decide (readDistanceRow (k+1) home = 0 ↔ v = seed) &&
        (decide (v = seed) || descending.testBit (k+1))

theorem checkPackedCell_sound (rows : DistanceRows) (distance : Vertex → ℕ)
    (reads : RowsRead rows distance) (z : Vec) (checked : checkPackedCell rows z = true)
    (u : ℕ) (valid : 1 ≤ u ∧ u ≤ 72) :
    BellmanAt distance (atCell u z) := by
  have both := Bool.and_eq_true_iff.mp checked
  have idx : u-1 ∈ List.range 72 := by simp only [List.mem_range]; omega
  have localCheck := Bool.and_eq_true_iff.mp (List.all_eq_true.mp both.2 (u-1) idx)
  have index : u-1+1 = u := by omega
  simp only [index, decide_eq_true_eq] at localCheck
  have zero := localCheck.1
  set v := atCell u z with hv
  refine ⟨?_, ?_, ?_⟩
  · have e : readDistanceRow u (rows z) = distance v := by
      exact reads u z
    change distance v = 0 ↔ v = seed
    rw [← e]
    exact zero
  · intro w incoming
    have edge := neighbor_symm incoming
    have mem := (evaluatedArcs_spec rows distance reads z u (distance v) (distance w)).2 ⟨rfl, w, edge, rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp both.1 _ mem)
  · intro nonseed
    have descend := (Bool.or_eq_true_iff.mp localCheck.2).resolve_left (by simpa using nonseed)
    rw [descendingMask_testBit] at descend
    have m := List.contains_iff_mem.mp descend
    obtain ⟨⟨source, d, e⟩, member, eq⟩ := List.mem_filterMap.mp m
    change (if d = e+1 then some source else none) = some u at eq
    by_cases hd : d = e+1
    · have eqSource : source = u := Option.some.inj (by simpa only [if_pos hd] using eq)
      subst source
      obtain ⟨same, w, edge, next⟩ := (evaluatedArcs_spec rows distance reads z u d e).mp member
      exact ⟨w, neighbor_symm edge, same.symm.trans (hd.trans (congrArg (·+1) next))⟩
    · simp [hd] at eq

def smallCells : List Vec :=
  cones.flatMap fun c => smallCoordinates.map c.point

theorem finite_bellman_of_packed (rows : DistanceRows)
    (reads : RowsRead rows (candidateDistance baseDistance))
    (checked : ∀ z ∈ smallCells, checkPackedCell rows z = true) :
    ∀ v, ArchivedVertex v → ConeSmall v → BellmanAt (candidateDistance baseDistance) v := by
  intro v valid small
  obtain ⟨c, member, coords, point, bounds⟩ := small
  have seen : cell v ∈ smallCells := List.mem_flatMap.mpr
    ⟨c, member, List.mem_map.mpr ⟨coords, smallCoordinates_complete coords bounds, point⟩⟩
  have localPass := checkPackedCell_sound rows _ reads (cell v) (checked _ seen) v.1 valid
  rw [atCell_cell] at localPass
  exact localPass

set_option maxHeartbeats 0 in
def packed_origin_checked : checkPackedCell distanceRow ⟨0, 0, 0⟩ = true := by
  decide +kernel


end A299898

namespace A299898

open OMA.S_oeis_a299898 PowerSeries

def supportOrder (mask : Fin 3 → ℤ) : List (Fin 3) :=
  (List.finRange 3).filter fun i => 0 < mask i

@[simp] theorem mem_supportOrder (mask : Fin 3 → ℤ) (i : Fin 3) :
    i ∈ supportOrder mask ↔ i ∈ positiveIndices mask := by
  simp [supportOrder]

noncomputable def supportEquiv (mask : Fin 3 → ℤ) : Fin (supportOrder mask).length ≃
    ↥(positiveIndices mask) :=
  Equiv.ofBijective (fun i => ⟨(supportOrder mask).get i,
    (mem_supportOrder _ _).mp (List.get_mem _ _)⟩) (by
    constructor
    · intro i j eq
      have nodup : (supportOrder mask).Nodup := (List.nodup_finRange 3).filter _
      apply nodup.injective_get
      exact congrArg Subtype.val eq
    · intro i
      have member := (mem_supportOrder mask i.1).mpr i.2
      obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp member
      exact ⟨⟨j, hj⟩, Subtype.ext eq⟩)

def chartPeriods (c : Cone) (mask : Fin 3 → ℤ) : List ℕ :=
  (supportOrder mask).map fun i => (c.ray i).length

theorem chartPeriods_ofFn (c : Cone) (mask : Fin 3 → ℤ) :
    chartPeriods c mask = List.ofFn (fun i => (c.ray (supportEquiv mask i)).length) := by
  exact (List.ofFn_getElem_eq_map (supportOrder mask) (fun i => (c.ray i).length)).symm

theorem chartPeriods_positive (c : Cone) (hc : c ∈ cones) (mask : Fin 3 → ℤ) :
    ∀ p ∈ chartPeriods c mask, 0 < p := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  exact cone_ray_positive hc i

theorem zipWeight_ofFn {m : ℕ} (a b : Fin m → ℕ) :
    weighted (List.ofFn a) (List.ofFn b) = ∑ i, a i * b i := by
  have zipped : List.zipWith (· * ·) (List.ofFn a) (List.ofFn b) =
      List.ofFn (fun i => a i * b i) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
      simp only [List.zipWith_cons_cons, List.cons.injEq, true_and]
      exact ih _ _
  rw [weighted, zipped, List.sum_ofFn]

noncomputable def encodeCounts (mask : Fin 3 → ℤ) (counts : FaceMultiplicity mask) : List ℕ :=
  List.ofFn (fun i => counts (supportEquiv mask i))

theorem encodeCounts_weight (c : Cone) (mask : Fin 3 → ℤ) (counts : FaceMultiplicity mask) :
    weighted (chartPeriods c mask) (encodeCounts mask counts) =
      multiplicityWeight c mask counts := by
  rw [chartPeriods_ofFn, encodeCounts, zipWeight_ofFn, multiplicityWeight]
  exact (supportEquiv mask).sum_comp (fun k => (c.ray k).length * counts k)

noncomputable def decodeCounts (mask : Fin 3 → ℤ) (xs : List ℕ)
    (size : xs.length = (supportOrder mask).length) : FaceMultiplicity mask :=
  fun j => xs.get (Fin.cast size.symm ((supportEquiv mask).symm j))

theorem decode_encode (mask : Fin 3 → ℤ) (counts : FaceMultiplicity mask)
    (size : (encodeCounts mask counts).length = (supportOrder mask).length) :
    decodeCounts mask (encodeCounts mask counts) size = counts := by
  funext j
  simp [decodeCounts, encodeCounts, Fin.cast]

theorem encode_decode (mask : Fin 3 → ℤ) (xs : List ℕ)
    (size : xs.length = (supportOrder mask).length) :
    encodeCounts mask (decodeCounts mask xs size) = xs := by
  apply List.ext_getElem
  · simpa only [encodeCounts, List.length_ofFn] using size.symm
  · intro i h₁ h₂
    simp [encodeCounts, decodeCounts]

noncomputable def assignmentEquiv (c : Cone) (hc : c ∈ cones) (mask : Fin 3 → ℤ) (n : ℕ) :
    { counts : FaceMultiplicity mask // multiplicityWeight c mask counts = n } ≃
      ↥(rayAssignments (chartPeriods c mask) n) where
  toFun counts := ⟨encodeCounts mask counts.1,
    (mem_rayAssignments _ (chartPeriods_positive c hc mask) _ _).mpr
      ⟨by simp [encodeCounts, chartPeriods], (encodeCounts_weight c mask counts.1).trans counts.2⟩⟩
  invFun xs := by
    have properties := (mem_rayAssignments _ (chartPeriods_positive c hc mask) _ _).mp xs.2
    have size : xs.1.length = (supportOrder mask).length := by
      simpa [chartPeriods] using properties.1
    refine ⟨decodeCounts mask xs.1 size, ?_⟩
    rw [← encodeCounts_weight, encode_decode]
    exact properties.2
  left_inv counts := by
    apply Subtype.ext
    exact decode_encode mask counts.1 (by simp [encodeCounts])
  right_inv xs := by
    apply Subtype.ext
    dsimp only
    apply encode_decode

abbrev FaceSphere (u n : ℕ) (f : Finset Ray) :=
  { z : FacePoints f // candidateDistance baseDistance (u, z.1.x, z.1.y, z.1.z) = n }

noncomputable def chartContribution (u : ℕ) (c : Cone) (mask : Fin 3 → ℤ) : Series :=
  (X : Series)^(baseDistance u (c.point (supportCoordinate mask))) *
    rayProduct (chartPeriods c mask)

theorem coeff_chartContribution (pairs : PairsChecked) (u n : ℕ)
    (c : Cone) (hc : c ∈ cones) (mask : Fin 3 → ℤ) :
    coeff n (chartContribution u c mask) = (Nat.card (FaceSphere u n (coneFace c mask)) : ℚ) := by
  let start := baseDistance u (c.point (supportCoordinate mask))
  change coeff n ((X : Series)^start * rayProduct (chartPeriods c mask)) = _
  rw [coeff_shifted_rayProduct]
  by_cases enough : start ≤ n
  · rw [if_pos enough]
    have same : ∀ counts : FaceMultiplicity mask,
        start + multiplicityWeight c mask counts = n ↔
          multiplicityWeight c mask counts = n-start := by
      intro counts
      omega
    let convert := (faceShellEquiv pairs u n c hc mask).symm.trans
      ((Equiv.subtypeEquivRight same).trans (assignmentEquiv c hc mask (n-start)))
    have cardinality := Nat.card_congr convert
    rw [cardinality, Nat.card_eq_fintype_card, Fintype.card_coe]
  · rw [if_neg enough]
    have empty : IsEmpty (FaceSphere u n (coneFace c mask)) := ⟨fun z => by
      have counted := ((faceShellEquiv pairs u n c hc mask).symm z).property
      change start + _ = n at counted
      omega⟩
    have cardinality : Nat.card (FaceSphere u n (coneFace c mask)) = 0 :=
      Nat.card_eq_zero.mpr (Or.inl empty)
    rw [cardinality]
    rfl


end A299898

namespace A299898

def hintPlane : ℤ → ℕ
  | -19 => 0x1717001616000000000000000000000000000000000000000000000000000000000000000000000000000000000000001700001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f000000000e0e000000000000000000000000000000000000000000000000000000000000000000000000000000000f00000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000707000505000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -18 => 0x1717001616000000000000000000000000000000000000000000000000000000000000000000000000000000000000171717161616000000000000000000000000000000000000000000000000000000000000000000000000000000000000171700161600000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f000000000e0e0000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f0000000e0e0e0000000000000000000000000000000000000000000000000000000000000000000000000000000f0f000000000e0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000707000505000000000000000000000000000000000000000000000000000000000000000000000000000000000000070707050505000000000000000000000000000000000000000000000000000000000000000000000000000000000000070700050500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -17 => 0x1717161600000000000000000000000000000000000000000000000000000000000000000000000000000000000000171716161600000000000000000000000000000000000000000000000000000000000000000000000000000000000000171716160000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0000000e0e000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f00000e0e0e000000000000000000000000000000000000000000000000000000000000000000000000000000000f07070005050e0000000000000000000000000000000000000000000000000000000000000000000000000000000000070707050505000000000000000000000000000000000000000000000000000000000000000000000000000000000000070700050500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -16 => 0x171716161600000000000000000000000000000000000000000000000000000000000000000000000000000000000017171716161600000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f1716160e0e000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f00000e0e0e000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0700050e0e0000000000000000000000000000000000000000000000000000000000000000000000000000000000070707050505000000000000000000000000000000000000000000000000000000000000000000000000000000000000070705050500000000000000000000000000000000000000000000000000000000000000000000000000000000000000070705050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -15 => 0x1717001616000000000000000000000000000000000000000000000000000000000000000000000000000000000000171717161616000000000000000000000000000000000000000000000000000000000000000000000000000000000000171716161600000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f17160e0e0e0000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f0f000e0e0e0e0000000000000000000000000000000000000000000000000000000000000000000000000000000f0f070705050e0e0000000000000000000000000000000000000000000000000000000000000000000000000000000000070705050500000000000000000000000000000000000000000000000000000000000000000000000000000000000007070705050500000000000000000000000000000000000000000000000000000000000000000000000000000000000007070005050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -14 => 0x171716160000000000000000000000000000000000000000000000000000000000000000000000000000000000000017171616160000000000000000000000000000000000000000000000000000000000000000000000000000000000000f171716160e00000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f160e0e0e000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f07050e0e0e000000000000000000000000000000000000000000000000000000000000000000000000000000000f07070505050e000000000000000000000000000000000000000000000000000000000000000000000000000000000007070705050500000000000000000000000000000000000000000000000000000000000000000000000000000000000007070505050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -13 => 0x1f1f001e1e000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00001e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000171716161600000000000000000000000000000000000000000000000000000000000000000000000000000000000017171716161600000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f1716160e0e000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0705050e0e000000000000000000000000000000000000000000000000000000000000000000000000001010000007070705050500000d0d000000000000000000000000000000000000000000000000000000000000000000001000000007070505050000000d00000000000000000000000000000000000000000000000000000000000000000000000000000007070505000000000000000000000000000000000000000000000000000000000000000000000000000000000808000000000000000303000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -12 => 0x1f1f001e1e0000000000000000000000000000000000000000000000000000000000000000000000000000000000001f1f1f1e1e1e0000000000000000000000000000000000000000000000000000000000000000000000000000000000001f1f001e1e000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00001e000000000000000000000000000000000000000000000000000000000000000000000000000000000000001717001616000000000000000000000000000000000000000000000000000000000000000000000000000000000000171717161616000000000000000000000000000000000000000000000000000000000000000000000000000000000000171716161600000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f17160e0e0e0000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f0f050e0e0e0d0000000000000000000000000000000000000000000000000000000000000000000000001010100f0f070705050e0d0d0d0d0000000000000000000000000000000000000000000000000000000000000000001010100000070705050500000d0d0d0000000000000000000000000000000000000000000000000000000000000000001010000007070705050300000d0d00000000000000000000000000000000000000000000000000000000000000000000000808080707000503030303000000000000000000000000000000000000000000000000000000000000000000000000080808000000000000030303000000000000000000000000000000000000000000000000000000000000000000000000080800000000000000030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -11 => 0x1f1f1e1e000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f1f1e1e1e0000000000000000000000000000000000000000000000000000000000000000000000000000000000001f1f1f1e1e1e0000000000000000000000000000000000000000000000000000000000000000000000000000000000001f1f001e1e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000171716160000000000000000000000000000000000000000000000000000000000000000000000000000000000000017171616160000000000000000000000000000000000000000000000000000000000000000000000000000000000000f171716160e00000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f160e0e0e000000000000000000000000000000000000000000000000000000000000000000000000000010100f0f0f07050e0e0d0d0d00000000000000000000000000000000000000000000000000000000000000000000001010100f07070505050d0d0d0d0000000000000000000000000000000000000000000000000000000000000000000010101000070707050503000d0d0d000000000000000000000000000000000000000000000000000000000000000000001008080807070505030303030d0000000000000000000000000000000000000000000000000000000000000000000000080808080000000003030303000000000000000000000000000000000000000000000000000000000000000000000000080808000000000003030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -10 => 0x3030000000002f2f000000000000002d2d000000002b2b000000000000000000000000000000000000000000000000003000000000002f00000000000000002d00000000002b000000000000000000000000000000000000000000000000000000000000000000001f1f1e1e1e0000000000000000000000000000000000000000000000000000000000000000202000000000000000001f1f1f1e1e1e00000000000000001c1c00000000000000000000000000000000000000000000200000000000000000001f1f1e1e1e0000000000000000001c00000000000000000000000000000000000000000000000000000000000000001f1f1f1e1e1e000000000000000000000000000000000000000000000000000000000000000000000000000000000000171716161600000000000000000000000000000000000000000000000000000000000000000000000000000000000017171716161600000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f1716160e0e000000000000000000000000000000000000000000000000000000000000000000001818000000100f0f0f0f0e0e0e0d0d0000001414000000000000000000000000000000000000000000000000000000001800001010100f0f0705050e0d0d0d0d00001400000000000000000000000000000000000000000000000000000000000000101010100707070505030d0d0d0d0000000000000000000000000000000000000000000000000000000000000000000010100808070705050303030d0d0000000000000000000000000000000000000000000000000000000000000000000000080808080707050303030303000000000000000000000000000000000000000000000000000000000000000000000000080808080000000303030300000000000000000000000000000000000000000000000000000000000000000000000000080800000000000003030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000606000000000000000101000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -9 => 0x3030000000002f2f000000000000002d2d000000002b2b0000000000000000000000000000000000000000000000003030300000002f2f2f0000000000002d2d2d0000002b2b2b0000000000000000000000000000000000000000000000003030303000002f2f2f00000000002d2d2d00002b2b2b2b000000000000000000000000000000000000000000000020200030300000002f2f001f1f1e1e002d2d0000002b2b001c1c00000000000000000000000000000000000000000020202020000000000000001f1f1e1e1e000000000000001c1c1c1c000000000000000000000000000000000000000000202020200000000000001f1f1f1e1e1e0000000000001c1c1c1c00000000000000000000000000000000000000000000000020000000000000001f1f1e1e1e000000000000001c00000000000000000000000000000000000000000000000000000000000000000000171717161616000000000000000000000000000000000000000000000000000000000000000000000000000000000000171716161600000000000000000000000000000000000000000000000000000000000000000000001818180000000f0f0f17160e0e0d000000141414000000000000000000000000000000000000000000000000000000181818180010100f0f0f050e0e0d0d0d0014141414000000000000000000000000000000000000000000000000000000181818001010100f070705050d0d0d0d0014141400000000000000000000000000000000000000000000000000000000000000101010080707050503030d0d0d000000000000000000000000000000000000000000000000000000000000000000000010080808070705030303030d000000000000000000000000000000000000000000000000000000000000000000000000080808080700030303030300000000000000000000000000000000000000000000000000000000000000000000000000080808000000000303030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006060000000000000101000000000000000000000000000000000000000000000000000000000000000000000000000606060000000000010101000000000000000000000000000000000000000000000000000000000000000000000000060606000000000000010101000000000000000000000000000000000000000000000000000000000000000000000000060600000000000000010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004040002020000000000000000000000000000000000000000000000000000000000000000000000000000000000000004040202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000040404020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000040400020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -8 => 0x3030000000002f2f0000000000002d2d000000002b2b000000000000000000000000000000000000000000000000003030303000002f2f2f00000000002d2d2d00002b2b2b2b0000000000000000000000000000000000000000000000000030303030002f2f2f2f000000002d2d2d2d002b2b2b2b0000000000000000000000000000000000000000000000002020203030302f2f2f2f1f1f1e1e1e2d2d2d2b2b2b2b1c1c1c0000000000000000000000000000000000000000000020202020203030002f2f1f1f1f1e1e1e2d2d002b2b1c1c1c1c1c00000000000000000000000000000000000000000000202020202000000000001f1f1e1e1e00000000001c1c1c1c1c00000000000000000000000000000000000000000000000020202020000000001f1f1f1e1e1e000000001c1c1c1c0000000000000000000000000000000000000000000000000000000018000000000017171616160000000000140000000000000000000000000000000000000000000000000000000000001818180000000f171716160e00000014141400000000000000000000000000000000000000000000000000000000001818181800100f0f0f160e0e0d0d001414141400000000000000000000000000000000000000000000000000000000181818181010100f0f07050e0d0d0d0d14141414000000000000000000000000000000000000000000000000000000001818181010101007070505030d0d0d0d1414140000000000000000000000000000000000000000000000000000000000000000101008080707050303030d0d000000000000000000000000000000000000000000000000000000000000000000000000080808080705030303030300000000000000000000000000000000000000000000000000000000000000000000000000080808080000030303030000000000000000000000000000000000000000000000000000000000000000000000000000060600000000000101000000000000000000000000000000000000000000000000000000000000000000000000000006060600000000010101000000000000000000000000000000000000000000000000000000000000000000000000000606060600000001010101000000000000000000000000000000000000000000000000000000000000000000000000060606060000000001010101000000000000000000000000000000000000000000000000000000000000000000000000060606040400020101010100000000000000000000000000000000000000000000000000000000000000000000000000000000040402020000000000000000000000000000000000000000000000000000000000000000000000000000000000000004040202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000404040202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000404020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000040404020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000040400020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -7 => 0x3d3d000000003c3c000000000000003a3a000000003838000000000000000000000000000000000000000000000000003d3d000000003c3c0000000000003a3a00000000383800000000000000000000000000000000000000000000000000003030000000002f2f00000000002d2d000000002b2b00000000000000000000000000000000000000000000000000003030303000002f2f2f000000002d2d2d00002b2b2b2b0000000000000000000000000000000000000000000000000000303030302f2f2f2f2f0000002d2d2d2d2b2b2b2b2b000000000000000000000000000000000000000000000000002020203030302f2f2f2f1f1f1e1e2d2d2d2b2b2b2b1c1c1c0000000000000000000000000000000000000000002e2e202020202030302f2f2f1f1f1e1e1e2d2d2b2b2b1c1c1c1c1c2929000000000000000000000000000000000000002e2e202020202020302f2f1f1f1f1e1e1e2d2b2b1c1c1c1c1c1c2929000000000000000000000000000000000000000000000020202020200000001f1f1e1e1e0000001c1c1c1c1c0000000000000000000000000000000000000000000000000000000018181818000017171716161600001414141400000000000000000000000000000000000000000000000000000000000018181818000f0f1716160e0d00141414140000000000000000000000000000000000000000000000000000000000001818181810100f0f0f0e0e0d0d0d141414140000000000000000000000000000000000000000000000000000002424181818181010100f0705050d0d0d0d1414141422220000000000000000000000000000000000000000000000000024241818181010100807070503030d0d0d141414222200000000000000000000000000000000000000000000000000000000000000100808080705030303030d0000000000000000000000000000000000000000000000000000000000000000000000000008080808070303030303000000000000000000000000000000000000000000000000000000000000000000000000000006060600000001010100000000000000000000000000000000000000000000000000000000000000000000000000000606060600000101010100000000000000000000000000000000000000000000000000000000000000000000000000060606060400010101010100000000000000000000000000000000000000000000000000000000000000000000000006060606040402010101010100000000000000000000000000000000000000000000000000000000000000000000000c060606040402020101010109000000000000000000000000000000000000000000000000000000000000000000000c0c000004040402020100000909000000000000000000000000000000000000000000000000000000000000000000000c0000000404020202000000090000000000000000000000000000000000000000000000000000000000000000000000000000040404020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000040402020200000000000000000000000000000000000000000000000000000000000000000000000000000000000004040402020200000000000000000000000000000000000000000000000000000000000000000000000000000000000b04040002020a000000000000000000000000000000000000000000000000000000000000000000000000000000000b0b000000000a0a000000000000000000000000000000000000000000000000000000000000000000000000000000000b00000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -6 => 0x3d3d000000003c3c000000000000003a3a0000000038380000000000000000000000000000000000000000000000003d3d3d0000003c3c3c0000000000003a3a3a0000003838380000000000000000000000000000000000000000000000003d3d3d3d00003c3c3c00000000003a3a3a000038383838000000000000000000000000000000000000000000000000003d3d3d3d00003c3c3c000000003a3a3a00003838383800000000000000000000000000000000000000000000000000003030303000002f2f2f0000002d2d2d00002b2b2b2b000000000000000000000000000000000000000000000000000000303030302f2f2f2f2f00002d2d2d2d2b2b2b2b2b00000000000000000000000000000000000000000000002e2e2e2020203030302f2f2f2f1f1e1e2d2d2d2b2b2b2b1c1c1c2929290000000000000000000000000000000000002e2e2e2e2020202030302f2f2f1f1f1e1e2d2d2b2b2b1c1c1c1c292929290000000000000000000000000000000000002e2e2e2e2020202020302f2f1f1f1e1e1e2d2b2b1c1c1c1c1c292929290000000000000000000000000000000000000000002e2e2020202020202f1f1f1f1e1e1e2b1c1c1c1c1c1c292900000000000000000000000000000000000000000000000000000018181818180017171616160014141414140000000000000000000000000000000000000000000000000000000000000018181818100f0f17160e0d0d14141414000000000000000000000000000000000000000000000000000000002424241818181810100f0f050e0d0d0d1414141422222200000000000000000000000000000000000000000000000024242424181818101010070705030d0d0d141414222222220000000000000000000000000000000000000000000000002424242418181010080807050303030d0d141422222222000000000000000000000000000000000000000000000000000000000000000808080807030303030300000000000000000000000000000000000000000000000000000000000000000000000000000606060600010101010000000000000000000000000000000000000000000000000000000000000000000000000000060606060401010101010000000000000000000000000000000000000000000000000000000000000000000000000006060606040201010101010000000000000000000000000000000000000000000000000000000000000000000000000c060606040402010101010900000000000000000000000000000000000000000000000000000000000000000000000c0c0606040402020101010909000000000000000000000000000000000000000000000000000000000000000000000c0c0c00040404020201000909090000000000000000000000000000000000000000000000000000000000000000000c0c0c0000040402020200000909090000000000000000000000000000000000000000000000000000000000000000000c0c000004040402020200000909000000000000000000000000000000000000000000000000000000000000000000000000000b04040202020a000000000000000000000000000000000000000000000000000000000000000000000000000000000b0b040402020a0a000000000000000000000000000000000000000000000000000000000000000000000000000000000b0b0400020a0a000000000000000000000000000000000000000000000000000000000000000000000000000000000b0b0b00000a0a0a0000000000000000000000000000000000000000000000000000000000000000000000000000000b0b0b0000000a0a0a0000000000000000000000000000000000000000000000000000000000000000000000000000000b0b000000000a0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -5 => 0x3d00000000003c00000000000000003a000000000038000000000000000000000000000000000000000000000000003d3d3d3d00003c3c3c00000000003a3a3a000038383838000000000000000000000000000000000000000000000000003d3d3d3d003c3c3c3c000000003a3a3a3a003838383800000000000000000000000000000000000000000000000000003d3d3d3d3c3c3c3c3c0000003a3a3a3a38383838380000000000000000000000000000000000000000000000000000003d3d3d3d3c3c3c3c3c00003a3a3a3a383838383800000000000000000000000000000000000000000000000000000000303030302f2f2f2f2f002d2d2d2d2b2b2b2b2b0000000000000000000000000000000000000000000000002e2e2e2e20203030302f2f2f2f1f1e2d2d2d2b2b2b2b1c1c29292929000000000000000000000000000000000000002e2e2e2e2e20202030302f2f2f1f1e1e2d2d2b2b2b1c1c1c292929292900000000000000000000000000000000000000002e2e2e2e20202020302f2f1f1f1e1e2d2b2b1c1c1c1c29292929000000000000000000000000000000000000000000002e2e2e2e20202020202f1f1f1e1e1e2b1c1c1c1c1c2929292900000000000000000000000000000000000000000000000000242418181818180f171716160d1414141414222200000000000000000000000000000000000000000000000000000024242418181818100f0f160e0d0d1414141422222200000000000000000000000000000000000000000000000000002424242418181810100f07050d0d0d141414222222220000000000000000000000000000000000000000000000000024242424241818101008070503030d0d14142222222222000000000000000000000000000000000000000000000000000024242424181008080807030303030d1422222222000000000000000000000000000000000000000000000000000000000000000000060606060101010101000000000000000000000000000000000000000000000000000000000000000000000000000006060606040101010101000000000000000000000000000000000000000000000000000000000000000000000000000c060606040201010101090000000000000000000000000000000000000000000000000000000000000000000000000c0c0606040402010101090900000000000000000000000000000000000000000000000000000000000000000000000c0c0c06040402020101090909000000000000000000000000000000000000000000000000000000000000000000000c0c0c0c04040402020109090909000000000000000000000000000000000000000000000000000000000000000000000c0c0c0b040402020209090909000000000000000000000000000000000000000000000000000000000000000000000c0c0c0b0b040402020a09090909000000000000000000000000000000000000000000000000000000000000000000000000000b0b0402020a0a000000000000000000000000000000000000000000000000000000000000000000000000000000000b0b0b04020a0a0a0000000000000000000000000000000000000000000000000000000000000000000000000000000b0b0b0b000a0a0a0a0000000000000000000000000000000000000000000000000000000000000000000000000000000b0b0b00000a0a0a000000000000000000000000000000000000000000000000000000000000000000000000000000000b0b0000000a0a000000000000000000000000000000000000000000000000000000000000000000000000000000000b0b000000000a0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -4 => 0x4949004848000000000000000000000000000000000000000000000000000000000000000000000000000000000000004949484800000000000000000000000000000000000000000000000000000000000000000000000000000000000000494948484800000000000000000000000000000000000000000000000000000000000000004a4a003d3d0000003c3c0049494848003a3a0000003838004545000000000000000000000000000000000000000000004a4a3d3d3d3d3c3c3c3c3c4948483a3a3a3a3838383838454500000000000000000000000000000000000000000000004a4a3d3d3d3d3c3c3c3c3c49483a3a3a3a383838383845450000000000000000000000000000000000000000003b3b3b3b4a3d3d3d3d3c3c3c3c3c483a3a3a3a38383838384535353535000000000000000000000000000000000000003b3b3b3b3b3d3d3d3d3c3c3c3c3c3a3a3a3a383838383835353535350000000000000000000000000000000000000000002e2e2e2e203030302f2f2f2f1e2d2d2d2b2b2b2b1c29292929000000000000000000000000000000000000000000002e2e2e2e2e202030302f2f2f1f1e2d2d2b2b2b1c1c2929292929000000000000000000000000000000000000000000002e2e2e2e2e202020302f2f1f1e1e2d2b2b1c1c1c29292929290000000000000000000000000000000000000000000000002e2e2e2e202020202f1f1f1e1e2b1c1c1c1c29292929000000000000000000000000000000000000000000000000000024242424181818180f1716160d141414142222222200000000000000000000000000000000000000000000000000000024242424181818100f0f0e0d0d141414222222220000000000000000000000000000000000000000000000000000002424242424181810100705030d0d14142222222222000000000000000000000000000000000000000000000000000000242424242418100808070303030d14222222222200000000000000000000000000000000000000000000000000000000002323232306060606010101010121212121000000000000000000000000000000000000000000000000000000000023232323150c060606040101010109112121212100000000000000000000000000000000000000000000000000002323232315150c0c0606040201010109091111212121210000000000000000000000000000000000000000000000000023231515150c0c0c06040402010109090911111121210000000000000000000000000000000000000000000000000000001515150c0c0c0c04040202010909090911111100000000000000000000000000000000000000000000000000000000151515000c0c0c0b040402020909090900111111000000000000000000000000000000000000000000000000000000001500000c0c0c0b0b0402020a0909090900001100000000000000000000000000000000000000000000000000000000000000000c0c0b0b0b04020a0a090909000000000000000000000000000000000000000000000000000000000000000000000000000b0b0b0b020a0a0a090000000000000000000000000000000000000000000000000000000000000000000000000000000b0b0b0b0a0a0a0a000000000000000000000000000000000000000000000000000000000000000000000000000000000b0b0b120a0a0a000000000000000000000000000000000000000000000000000000000000000000000000000000000b0b0b13120a0a0a000000000000000000000000000000000000000000000000000000000000000000000000000000000b0b1312120a0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000013131212000000000000000000000000000000000000000000000000000000000000000000000000000000000000001313001212000000000000000000000000000000000000000000000000000000000000000000000000000000000000001300001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -3 => 0x4949004848000000000000000000000000000000000000000000000000000000000000000000000000000000000000494949484848000000000000000000000000000000000000000000000000000000000000000000000000000000000000494948484800000000000000000000000000000000000000000000000000000000000000004a4a0000000000000000494949484848000000000000000045450000000000000000000000000000000000000000004a4a4a4a00000000000000494948484800000000000000454545450000000000000000000000000000000000000000004a4a4a4a3d3d3d003c3c3c494948483a3a3a003838384545454500000000000000000000000000000000000000003b3b3b4a4a4a3d3d3d3c3c3c3c4948483a3a3a383838384545453535350000000000000000000000000000000000003b3b3b3b3b4a4a3d3d3d3c3c3c3c49483a3a3a38383838454535353535350000000000000000000000000000000000003b3b3b3b3b3b4a3d3d3d3c3c3c3c483a3a3a383838384535353535353500000000000000000000000000000000000000003b3b3b3b3b3b3d3d3d3c3c3c3c3a3a3a3838383835353535353500000000000000000000000000000000000000000000002e2e2e2e2e2030302f2f2f1e2d2d2b2b2b1c2929292929000000000000000000000000000000000000000000000000002e2e2e2e2e2020302f2f1f1e2d2b2b1c1c292929292900000000000000000000000000000000000000000000000000002e2e2e2e2e2020202f1f1e1e2b1c1c1c292929292900000000000000000000000000000000000000000000000000000000242424241818180f17160d14141422222222000000000000000000000000000000000000000000000000000000000024242424241818100f050d0d14142222222222000000000000000000000000000000000000000000000000000000000024242424241810080703030d142222222222000000000000000000000000000000000000000000000000000000000000232323232306060601010101212121212100000000000000000000000000000000000000000000000000000000002323232323150c060604010101091121212121210000000000000000000000000000000000000000000000000000232323232315150c0c0604020101090911112121212121000000000000000000000000000000000000000000000000232323231515150c0c0c04040201090909111111212121210000000000000000000000000000000000000000000000002323151515150c0c0c0b040202090909091111111121210000000000000000000000000000000000000000000000000000151515150c0c0c0b0b04020a090909091111111100000000000000000000000000000000000000000000000000000015151515000c0c0b0b0b020a0a090909001111111100000000000000000000000000000000000000000000000000000015150000000c0b0b0b0b0a0a0a09090000001111000000000000000000000000000000000000000000000000000000000000000000000b0b0b120a0a0a000000000000000000000000000000000000000000000000000000000000000000000000000000000b0b0b13120a0a0a000000000000000000000000000000000000000000000000000000000000000000000000000000000b0b1312120a0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000b131312120a00000000000000000000000000000000000000000000000000000000000000000000000000000000000013131212120000000000000000000000000000000000000000000000000000000000000000000000000000000000001313131212120000000000000000000000000000000000000000000000000000000000000000000000000000000000001313121212000000000000000000000000000000000000000000000000000000000000000000000000000000000000131313121212000000000000000000000000000000000000000000000000000000000000000000000000000000000000131300121200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -2 => 0x4900004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000494900484800000000000000000000000000000000000000000000000000000000000000000000000000000000000049494948484800000000000000000000000000000000000000000000000000000000000000004a000000000000000000494948484800000000000000000045000000000000000000000000000000000000000000004a4a4a4a00000000000049494948484800000000000045454545000000000000000000000000000000000000000000004a4a4a4a4a00000000004949484848000000000045454545450000000000000000000000000000000000000000003b3b3b4a4a4a4a3d3d3c3c3c494948483a3a38383845454545353535000000000000000000000000000000000000003b3b3b3b3b4a4a4a3d3d3c3c3c4948483a3a383838454545353535353500000000000000000000000000000000000000003b3b3b3b3b4a4a3d3d3c3c3c49483a3a38383845453535353535000000000000000000000000000000000000000000003b3b3b3b3b3b4a3d3d3c3c3c483a3a383838453535353535350000000000000000000000000000000000000000000000003b3b3b3b3b3b3d3d3c3c3c3a3a3838383535353535350000000000000000000000000000000000000000000000000000002e2e2e2e2e20302f2f1e2d2b2b1c292929292900000000000000000000000000000000000000000000000000000000002e2e2e2e2e20202f1f1e2b1c1c2929292929000000000000000000000000000000000000000000000000000000000000242424242418180f160d14142222222222000000000000000000000000000000000000000000000000000000000000002424242424181007030d1422222222220000000000000000000000000000000000000000000000000000000000000000232323232306060101012121212121000000000000000000000000000000000000000000000000000000000000002323232323150c060401010911212121212100000000000000000000000000000000000000000000000000000000232323232315150c0c0402010909111121212121210000000000000000000000000000000000000000000000000000232323231515150c0c0b04020909091111112121212100000000000000000000000000000000000000000000000000232323151515150c0c0b0b020a09090911111111212121000000000000000000000000000000000000000000000000000000151515150c0c0b0b0b0a0a09090911111111000000000000000000000000000000000000000000000000000000000015151515000c0b0b0b120a0a09090011111111000000000000000000000000000000000000000000000000000000001515150000000b0b0b13120a0a09000000111111000000000000000000000000000000000000000000000000000000000000000000000b0b1312120a0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000b131312120a000000000000000000000000000000000000000000000000000000000000000000000000000000000000131312121200000000000000000000000000000000000000000000000000000000000000000000000000000000000013131312121200000000000000000000000000000000000000000000000000000000000000000000000000000000000013131212120000000000000000000000000000000000000000000000000000000000000000000000000000000000001313131212120000000000000000000000000000000000000000000000000000000000000000000000000000000000001313121212000000000000000000000000000000000000000000000000000000000000000000000000000000000000001313121200000000000000000000000000000000000000000000000000000000000000000000000000000000000000131300121200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -1 => 0x49000048000000000000000000000000000000000000000000000000000000000000000000000000000000000000004949004848000000000000000000000000000000000000000000000000000000000000000000000000000000000000494949484848000000000000000000000000000000000000000000000000000000000000000000004a000000000000004949484848000000000000004500000000000000000000000000000000000000000000000000004a4a4a4a00000000494949484848000000004545454500000000000000000000000000000000000000000000000000004a4a4a4a4a00000049494848480000004545454545000000000000000000000000000000000000000000000000003b3b3b4a4a4a4a3d3c3c494948483a38384545454535353500000000000000000000000000000000000000000000003b3b3b3b3b4a4a4a3d3c3c4948483a383845454535353535350000000000000000000000000000000000000000000000003b3b3b3b3b4a4a3d3c3c49483a38384545353535353500000000000000000000000000000000000000000000000000003b3b3b3b3b3b4a3d3c3c483a383845353535353535000000000000000000000000000000000000000000000000000000003b3b3b3b3b3b3d3c3c3a3838353535353535000000000000000000000000000000000000000000000000000000000000002e2e2e2e2e202f1e2b1c29292929290000000000000000000000000000000000000000000000000000000000000000002424242424180f0d14222222222200000000000000000000000000000000000000000000000000000000000000000000232323232306010121212121210000000000000000000000000000000000000000000000000000000000000000002323232323150c040109112121212121000000000000000000000000000000000000000000000000000000000000232323232315150c0b0209091111212121212100000000000000000000000000000000000000000000000000000000232323231515150c0b0b0a090911111121212121000000000000000000000000000000000000000000000000000000232323151515150c0b0b120a0909111111112121210000000000000000000000000000000000000000000000000000000000151515150c0b0b13120a0909111111110000000000000000000000000000000000000000000000000000000000000015151515000b0b1312120a0900111111110000000000000000000000000000000000000000000000000000000000001515150000000b131312120a0000001111110000000000000000000000000000000000000000000000000000000000000000000000001313121212000000000000000000000000000000000000000000000000000000000000000000000000000000000000131313121212000000000000000000000000000000000000000000000000000000000000000000000000000000000000131312121200000000000000000000000000000000000000000000000000000000000000000000000000000000000013131312121200000000000000000000000000000000000000000000000000000000000000000000000000000000000013131212120000000000000000000000000000000000000000000000000000000000000000000000000000000000000013131212000000000000000000000000000000000000000000000000000000000000000000000000000000000000001313001212000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0 => 0x494900484800000000000000000000000000000000000000000000000000000000000000000000000000000000000000494948480000000000000000000000000000000000000000000000000000000000000000000000000000000000000049494848480000000000000000000000000000000000000000000000000000000000000000000000000000000000004949494848480000000000000000000000000000000000000000000000000000000000000000000000004a000000000049494848480000000000450000000000000000000000000000000000000000000000000000000000004a4a4a4a00004949494848480000454545450000000000000000000000000000000000000000000000000000000000004a4a4a4a4a00494948484800454545454500000000000000000000000000000000000000000000000000000000003b3b3b4a4a4a4a3c4949484838454545453535350000000000000000000000000000000000000000000000000000003b3b3b3b3b4a4a4a3c494848384545453535353535000000000000000000000000000000000000000000000000000000003b3b3b3b3b4a4a3c494838454535353535350000000000000000000000000000000000000000000000000000000000003b3b3b3b3b3b4a3c48384535353535353500000000000000000000000000000000000000000000000000000000000000003b3b3b3b3b3b3c383535353535350000000000000000000000000000000000000000000000000000000000000000000000232323232301212121212100000000000000000000000000000000000000000000000000000000000000000000002323232323150b091121212121210000000000000000000000000000000000000000000000000000000000000000232323232315150b120911112121212121000000000000000000000000000000000000000000000000000000000000232323231515150b131209111111212121210000000000000000000000000000000000000000000000000000000023232323151515150b131212091111111121212121000000000000000000000000000000000000000000000000000000232315151515150b131312120911111111112121000000000000000000000000000000000000000000000000000000000015151515150013131212120011111111110000000000000000000000000000000000000000000000000000000000001515151500001313131212120000111111110000000000000000000000000000000000000000000000000000000000001500000000001313121212000000000011000000000000000000000000000000000000000000000000000000000000000000000000131313121212000000000000000000000000000000000000000000000000000000000000000000000000000000000000131312121200000000000000000000000000000000000000000000000000000000000000000000000000000000000000131312120000000000000000000000000000000000000000000000000000000000000000000000000000000000000013130012120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x51510050500000000000000000000000000000000000000000000000000000000000000000000000000000000000000051515050000000000000000000000000000000000000000000000000000000000000000000000000000000000000005151505050000000000000000000000000000000000000000000000000000000000000000000000000000000000000515151505050000000000000000000000000000000000000000000000000000000000000000000000000000000000000515150505000000000000000000000000000000000000000000000000000000000000000000000000000000000000051515150505000000000000000000000000000000000000000000000000000000000000000000000000000000000000051515050500000000000000000000000000000000000000000000000000000000000000000000000005252520000005151515050500000004e4e4e000000000000000000000000000000000000000000000000000000000000525252520059515150505057004e4e4e4e0000000000000000000000000000000000000000000000000000000000000052525252525951515050574e4e4e4e4e0000000000000000000000000000000000000000000000000000000000414141415252525259515050574e4e4e4e3f3f3f3f0000000000000000000000000000000000000000000000000000004141414141525252595150574e4e4e3f3f3f3f3f0000000000000000000000000000000000000000000000000000000041414141414152525950574e4e3f3f3f3f3f3f0000000000000000000000000000000000000000000000000000000000004141414141415259574e3f3f3f3f3f3f0000000000000000000000000000000000000000000000000000000000000000004040404040405b3e3e3e3e3e3e0000000000000000000000000000000000000000000000000000000000000000000039393939393934313333333333330000000000000000000000000000000000000000000000000000000000000000002c2c2c2c2c1d281a25192727272727000000000000000000000000000000000000000000000000000000000000002c2c2c2c2c1d1d281b1a2519192727272727000000000000000000000000000000000000000000000000000000002c2c2c2c2c1d1d1d281b1a1a25191919272727272700000000000000000000000000000000000000000000000000002c2c2c2c1d1d1d1d281b1b1a1a2519191919272727270000000000000000000000000000000000000000000000002c2c2c2c1d1d1d1d1d281b1b1a1a1a2519191919192727272700000000000000000000000000000000000000000000002c2c1d1d1d1d1d1d281b1b1b1a1a1a251919191919192727000000000000000000000000000000000000000000000000001d1d1d1d1d0000001b1b1a1a1a000000191919191900000000000000000000000000000000000000000000000000001d1d1d1d000000001b1b1b1a1a1a000000001919191900000000000000000000000000000000000000000000000000001d000000000000001b1b1a1a1a0000000000000019000000000000000000000000000000000000000000000000000000000000000000001b1b1b1a1a1a0000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1b001a1a000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b00001a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x51510050500000000000000000000000000000000000000000000000000000000000000000000000000000000000000051515050000000000000000000000000000000000000000000000000000000000000000000000000000000000000005151505050000000000000000000000000000000000000000000000000000000000000000000000000000000000000515151505050000000000000000000000000000000000000000000000000000000000000000000000000000000000000515150505000000000000000000000000000000000000000000000000000000000000000000000000000000000000051515150505000000000000000000000000000000000000000000000000000000000000000000000000000000000000051515050500000000000000000000000000000000000000000000000000000000000000000000000000000000000005151515050500000000000000000000000000000000000000000000000000000000000000000000000000000000000595151505050580000000000000000000000000000000000000000000000000000000000000000000052525200000059595151505058570000004e4e4e0000000000000000000000000000000000000000000000000000000052525252005a5959515050585757004e4e4e4e000000000000000000000000000000000000000000000000000000000052525252525a595951505857574e4e4e4e4e00000000000000000000000000000000000000000000000000000041414141525252525a5959505857574e4e4e4e3f3f3f3f0000000000000000000000000000000000000000000000000041414141415252525a59595857574e4e4e3f3f3f3f3f000000000000000000000000000000000000000000000000000041414141414152525a595f57574e4e3f3f3f3f3f3f00000000000000000000000000000000000000000000000000000000414141414141525a615d574e3f3f3f3f3f3f00000000000000000000000000000000000000000000000000000000000000404040404040605b5b3e3e3e3e3e3e00000000000000000000000000000000000000000000000000000000000000004040404040404f55534b3e3e3e3e3e3e00000000000000000000000000000000000000000000000000000000000000393939393939473443314233333333333300000000000000000000000000000000000000000000000000000000000039393939393936343432313133333333333300000000000000000000000000000000000000000000000000000000002c2c2c2c2c1d2a28281a2625251927272727270000000000000000000000000000000000000000000000000000002c2c2c2c2c1d1d2a28281b1a262525191927272727270000000000000000000000000000000000000000000000002c2c2c2c2c1d1d1d2a28281b1a1a2625251919192727272727000000000000000000000000000000000000000000002c2c2c2c1d1d1d1d2a28281b1b1a1a262525191919192727272700000000000000000000000000000000000000002c2c2c2c1d1d1d1d1d2a28281b1b1a1a1a262525191919191927272727000000000000000000000000000000000000002c2c1d1d1d1d1d1d2a28281b1b1b1a1a1a26252519191919191927270000000000000000000000000000000000000000001d1d1d1d1d00000000001b1b1a1a1a00000000001919191919000000000000000000000000000000000000000000001d1d1d1d0000000000001b1b1b1a1a1a00000000000019191919000000000000000000000000000000000000000000001d0000000000000000001b1b1a1a1a0000000000000000001900000000000000000000000000000000000000000000000000000000000000001b1b1b1a1a1a0000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1b001a1a000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b00001a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x51510050500000000000000000000000000000000000000000000000000000000000000000000000000000000000005151515050500000000000000000000000000000000000000000000000000000000000000000000000000000000000005151505050000000000000000000000000000000000000000000000000000000000000000000000000000000000000515151505050000000000000000000000000000000000000000000000000000000000000000000000000000000000000515150505000000000000000000000000000000000000000000000000000000000000000000000000000000000000051515150505000000000000000000000000000000000000000000000000000000000000000000000000000000000005951515050505800000000000000000000000000000000000000000000000000000000000000000000000000000000595951515050585800000000000000000000000000000000000000000000000000000000000000000000000000000000595951505058580000000000000000000000000000000000000000000000000000000000000000000052520000005a5959595150585857570000004e4e00000000000000000000000000000000000000000000000000000052525252005a5a595959505858575757004e4e4e4e00000000000000000000000000000000000000000000000000000052525252525a5a59595958585757574e4e4e4e4e0000000000000000000000000000000000000000000000000000414141525252525a5a59595f585757574e4e4e4e3f3f3f00000000000000000000000000000000000000000000000041414141415252525a5a59615f5757574e4e4e3f3f3f3f3f00000000000000000000000000000000000000000000000041414141414152525a5a615f5d57574e4e3f3f3f3f3f3f0000000000000000000000000000000000000000000000000000414141414141525a62615d5d574e3f3f3f3f3f3f000000000000000000000000000000000000000000000000000000000040404040404060605b5b5b3e3e3e3e3e3e0000000000000000000000000000000000000000000000000000000000004040404040404f565e5b534b3e3e3e3e3e3e00000000000000000000000000000000000000000000000000000000004040404040404f4f554c534b4b3e3e3e3e3e3e000000000000000000000000000000000000000000000000000000000039393939394747344443314242333333333300000000000000000000000000000000000000000000000000000000393939393939463734344332313142333333333333000000000000000000000000000000000000000000000000000039393939393936363434343232313131333333333333000000000000000000000000000000000000000000000000002c2c2c2c2c1d2a2a2828281a262625252519272727272700000000000000000000000000000000000000000000002c2c2c2c2c1d1d2a2a2828281b1a26262525251919272727272700000000000000000000000000000000000000002c2c2c2c2c1d1d1d2a2a2828281b1a1a262625252519191927272727270000000000000000000000000000000000002c2c2c2c1d1d1d1d2a2a2828281b1b1a1a262625252519191919272727270000000000000000000000000000000000002c2c1d1d1d1d1d2a2a2828281b1b1a1a1a26262525251919191919272700000000000000000000000000000000000000001d1d1d1d1d2a2a0028281b1b1b1a1a1a262600252519191919190000000000000000000000000000000000000000001d1d1d1d000000000000001b1b1a1a1a00000000000000191919190000000000000000000000000000000000000000001d1d00000000000000001b1b1b1a1a1a0000000000000000191900000000000000000000000000000000000000000000000000000000000000001b1b1a1a1a0000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1b1b1a1a1a0000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1b001a1a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x510000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000051510050500000000000000000000000000000000000000000000000000000000000000000000000000000000000000051515050000000000000000000000000000000000000000000000000000000000000000000000000000000000000595151505050580000000000000000000000000000000000000000000000000000000000000000000000000000000059595151505058580000000000000000000000000000000000000000000000000000000000000000000000000000000059595150505858000000000000000000000000000000000000000000000000000000000000000000000000000000005959595150585858000000000000000000000000000000000000000000000000000000000000000000000000000000595959595058585857000000000000000000000000000000000000000000000000000000000000000000000000005a5a5959595958585857575700000000000000000000000000000000000000000000000000000000000000005200005a5a5a5959595f58585757575700004e00000000000000000000000000000000000000000000000000000000525252005a5a5a5959615f5857575757004e4e4e00000000000000000000000000000000000000000000000000000000525252525a5a5a59615f5f575757574e4e4e4e0000000000000000000000000000000000000000000000000000004141415252525a5a5a61615f5d5757574e4e4e3f3f3f00000000000000000000000000000000000000000000000000414141414152525a5a62615f5d5d57574e4e3f3f3f3f3f00000000000000000000000000000000000000000000000000004141414141525a6262615d5d5d574e3f3f3f3f3f000000000000000000000000000000000000000000000000000000000040404040406060605b5b5b5b3e3e3e3e3e00000000000000000000000000000000000000000000000000000000004040404040404f56605e5b5b534b3e3e3e3e3e3e0000000000000000000000000000000000000000000000000000004040404040404f4f56555c53534b4b3e3e3e3e3e3e00000000000000000000000000000000000000000000000000000040404040404f4f4f554d4c534b4b4b3e3e3e3e3e00000000000000000000000000000000000000000000000000000039393939394747473444434331424242333333333300000000000000000000000000000000000000000000000000003939393939464737343444433231314242333333333300000000000000000000000000000000000000000000000039393939393946363734343443323231313142333333333333000000000000000000000000000000000000000000003939393939393636363434343432323231313131333333333333000000000000000000000000000000000000000000002c2c2c2c1d2a2a2a282828281a2626262525252519272727270000000000000000000000000000000000000000002c2c2c2c1d1d2a2a2a282828281b1a26262625252525191927272727000000000000000000000000000000000000002c2c2c1d1d1d2a2a2a282828281b1a1a262626252525251919192727270000000000000000000000000000000000000000001d1d1d2a2a2a282828281b1b1a1a2626262525252519191900000000000000000000000000000000000000000000001d1d1d2a2a2a282828281b1b1a1a1a26262625252525191919000000000000000000000000000000000000000000001d1d002a2a0000002828001b1b1a1a002626000000252500191900000000000000000000000000000000000000000000000000000000000000001b1b1a1a1a000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1b1a1a000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1b001a1a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x595900000000585800000000000000000000000000000000000000000000000000000000000000000000000000000000595900000058580000000000000000000000000000000000000000000000000000000000000000000000000000000059595900005858580000000000000000000000000000000000000000000000000000000000000000000000000000005959595900585858580000000000000000000000000000000000000000000000000000000000000000000000000000005959595958585858000000000000000000000000000000000000000000000000000000000000000000000000000000005959595f585858000000000000000000000000000000000000000000000000000000000000000000000000005a5a5a595959615f585857575757000000000000000000000000000000000000000000000000000000000000000000005a5a5a5959615f5f5857575757000000000000000000000000000000000000000000000000000000000000000000005a5a5a5a5961615f5f5757575757000000000000000000000000000000000000000000000000000000000000000000005a5a5a5a61615f5f5d5757575700000000000000000000000000000000000000000000000000000000000000000000005a5a5a6261615f5d5d5757570000000000000000000000000000000000000000000000000000000000000000000000005a5a6262615f5d5d5d5757000000000000000000000000000000000000000000000000000000000000000000000000005a626262615d5d5d5d570000000000000000000000000000000000000000000000000000000000000000000000000000606060605b5b5b5b5b00000000000000000000000000000000000000000000000000000000000000000040404040404f5660605e5b5b5b534b3e3e3e3e3e00000000000000000000000000000000000000000000000000004040404040404f4f56565e5c5b53534b4b3e3e3e3e3e3e0000000000000000000000000000000000000000000000000040404040404f4f4f5655555453534b4b4b3e3e3e3e3e0000000000000000000000000000000000000000000000000000404040404f4f4f4f554d4c4c534b4b4b4b3e3e3e3e0000000000000000000000000000000000000000000000000000003939394747474734444443433142424242333333000000000000000000000000000000000000000000000000003939393939464747373434444343323131424242333333333300000000000000000000000000000000000000000000393939393946463737343434444332323131314242333333333300000000000000000000000000000000000000003939393939394636363734343434433232323131313142333333333333000000000000000000000000000000000000003939393939363636363434343434323232323131313131333333333300000000000000000000000000000000000000000000001d2a2a2a2a282828282800262626262525252525000000000000000000000000000000000000000000000000000000002a2a2a2a282828282800002626262625252525250000000000000000000000000000000000000000000000000000002a2a2a2a282828282800000026262626252525252500000000000000000000000000000000000000000000000000002a2a2a2a002828282800000000262626260025252525000000000000000000000000000000000000000000000000002a2a2a2a00002828280000000000262626000025252525000000000000000000000000000000000000000000000000002a00000000002800000000000000002600000000002500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x59590000000058580000000000000000000000000000000000000000000000000000000000000000000000000000005959590000005858580000000000000000000000000000000000000000000000000000000000000000000000000000005959590000585858000000000000000000000000000000000000000000000000000000000000000000000000000000005959590058585800000000000000000000000000000000000000000000000000000000000000000000000000000000595959615f585858000000000000000000000000000000000000000000000000000000000000000000000000000000005959615f5f5858000000000000000000000000000000000000000000000000000000000000000000000000005a5a00005961615f5f58000057570000000000000000000000000000000000000000000000000000000000000000005a5a5a000061615f5f5f00005757570000000000000000000000000000000000000000000000000000000000000000005a5a5a006161615f5f5d00575757000000000000000000000000000000000000000000000000000000000000000000005a5a5a6261615f5f5d5d57575700000000000000000000000000000000000000000000000000000000000000000000005a5a626261615f5d5d5d57570000000000000000000000000000000000000000000000000000000000000000000000005a626262615f5d5d5d5d570000000000000000000000000000000000000000000000000000000000000000000000000062626262615d5d5d5d5d000000000000000000000000000000000000000000000000000000000000000000000000000060606060005b5b5b5b0000000000000000000000000000000000000000000000000000000000000000000000000000566060605e5b5b5b5b530000000000000000000000000000000000000000000000000000000000000040404040404f4f5656605e5c5b5b53534b4b3e3e3e3e3e00000000000000000000000000000000000000000000000040404040404f4f4f5656555e5c5353534b4b4b3e3e3e3e3e000000000000000000000000000000000000000000000000404040404f4f4f4f5655554c5453534b4b4b4b3e3e3e3e000000000000000000000000000000000000000000000000000000004f4f4f4f4f554d4d4c4c534b4b4b4b4b000000000000000000000000000000000000000000000000000000000000004747474747004444434343004242424242000000000000000000000000000000000000000000000000000000393939464747473734344444434332313142424242333333000000000000000000000000000000000000000000393939393946464737373434344443433232313131424242333333333300000000000000000000000000000000000039393939394646363737343434344443323232313131314242333333333300000000000000000000000000000000000039393939463636363734343434344332323232313131313142333333330000000000000000000000000000000000000000003936363636363434343434000032323232313131313100000000000000000000000000000000000000000000000000002a2a2a2a2a000028282800000026262600002525252500000000000000000000000000000000000000000000000000002a2a2a2a000028282800000000262626000025252525000000000000000000000000000000000000000000000000002a2a2a2a000028282800000000002626260000252525250000000000000000000000000000000000000000000000002a2a2a0000002828280000000000002626260000002525250000000000000000000000000000000000000000000000002a2a00000000282800000000000000262600000000252500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 7 => 0x5900000000005800000000000000000000000000000000000000000000000000000000000000000000000000000000595900000000585800000000000000000000000000000000000000000000000000000000000000000000000000000000595961005f585800000000000000000000000000000000000000000000000000000000000000000000000000000000005961615f5f5800000000000000000000000000000000000000000000000000000000000000000000000000000000000061615f5f5f0000000000000000000000000000000000000000000000000000000000000000000000000000000000006161615f5f5f00000000000000000000000000000000000000000000000000000000000000000000000000005a00000061615f5f5f00000057000000000000000000000000000000000000000000000000000000000000000000005a5a00006161615f5f5d00005757000000000000000000000000000000000000000000000000000000000000000000005a5a626261615f5f5d5d5d575700000000000000000000000000000000000000000000000000000000000000000000005a62626261615f5d5d5d5d570000000000000000000000000000000000000000000000000000000000000000000000006262626261005d5d5d5d5d000000000000000000000000000000000000000000000000000000000000000000000000006262626200005d5d5d5d00000000000000000000000000000000000000000000000000000000000000000000000000006060600000005b5b5b0000000000000000000000000000000000000000000000000000000000000000000000000000606060605e5b5b5b5b5b00000000000000000000000000000000000000000000000000000000000000000000000000565660605e5c5b5b5b5353000000000000000000000000000000000000000000000000000000000000004040404f4f4f5656565e5e5c5b5353534b4b4b3e3e3e000000000000000000000000000000000000000000000000004040404f4f4f4f565655555c545353534b4b4b4b3e3e3e0000000000000000000000000000000000000000000000000000004f4f4f4f4f5655554d4c5453534b4b4b4b4b0000000000000000000000000000000000000000000000000000000000004f4f4f4f00554d4d4c4c4c53004b4b4b4b00000000000000000000000000000000000000000000000000000000000047474747000044444443434300004242424200000000000000000000000000000000000000000000000000000000464747474737000044444343430000004242424242000000000000000000000000000000000000000000000039393946464747373734343444444343323231313142424242333333000000000000000000000000000000000000003939394646463737373434343444434332323231313131424242333333000000000000000000000000000000000000003939464636363737343434343444433232323231313131314242000000000000000000000000000000000000000000003946363636363734343434340000003232323231313131310000000000000000000000000000000000000000000000003636363636360000343434000000003232320000313131310000000000000000000000000000000000000000000000002a2a2a2a00000000282800000000002626000000002525000000000000000000000000000000000000000000000000002a2a2a0000000028280000000000002626000000002525000000000000000000000000000000000000000000000000002a2a00000000282800000000000000262600000000252500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 8 => 0x6161005f5f0000000000000000000000000000000000000000000000000000000000000000000000000000000000006161615f5f5f00000000000000000000000000000000000000000000000000000000000000000000000000000000000061615f5f5f0000000000000000000000000000000000000000000000000000000000000000000000000000000000006161615f5f5f00000000000000000000000000000000000000000000000000000000000000000000000000000000000061615f5f5f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000061615f5f000000000000000000000000000000000000000000000000000000000000000000000000000000006262626161005f5d5d5d5d00000000000000000000000000000000000000000000000000000000000000000000000062626262000000005d5d5d5d000000000000000000000000000000000000000000000000000000000000000000000000626262620000005d5d5d5d00000000000000000000000000000000000000000000000000000000000000000000000000626262000000005d5d5d0000000000000000000000000000000000000000000000000000000000000000000000000000606000000000005b5b00000000000000000000000000000000000000000000000000000000000000000000000000006060606000005b5b5b5b00000000000000000000000000000000000000000000000000000000000000000000000000566060605e5c5b5b5b5b53000000000000000000000000000000000000000000000000000000000000000000000000565656605e5e5c5b5b53535300000000000000000000000000000000000000000000000000000000000000004f4f4f4f565656555e5c5c535353534b4b4b4b000000000000000000000000000000000000000000000000000000004f4f4f4f4f565655555554545353534b4b4b4b4b000000000000000000000000000000000000000000000000000000004f4f4f4f005655554d4c4c545353004b4b4b4b00000000000000000000000000000000000000000000000000000000004f4f4f0000004d4d4d4c4c4c0000004b4b4b0000000000000000000000000000000000000000000000000000000000474747000000004444434343000000000042000000000000000000000000000000000000000000000000000000004747474747000000444444434343000000004242424200000000000000000000000000000000000000000000000046464747473737000000444443434300000000004242424242000000000000000000000000000000000000000000394646464737373734343434444443433232320031313142424242000000000000000000000000000000000000000039464646363737373434343434444343323232323131313131424200000000000000000000000000000000000000003946463636363737343434343400000000323232320031313131000000000000000000000000000000000000000000004636363636363700003434340000000000323232000031313131000000000000000000000000000000000000000000003636363636000000003434000000000000323200000000313100000000000000000000000000000000000000000000002a2a2a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 9 => 0x6161005f5f0000000000000000000000000000000000000000000000000000000000000000000000000000000000006161615f5f5f0000000000000000000000000000000000000000000000000000000000000000000000000000000000006161005f5f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000061615f5f000000000000000000000000000000000000000000000000000000000000000000000000000000000000006161005f5f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006262000000000000005d5d0000000000000000000000000000000000000000000000000000000000000000000000006262620000000000005d5d5d00000000000000000000000000000000000000000000000000000000000000000000000062626200000000005d5d5d0000000000000000000000000000000000000000000000000000000000000000000000000062620000000000005d5d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000606060000000005b5b5b00000000000000000000000000000000000000000000000000000000000000000000000000606060605e005b5b5b5b5b000000000000000000000000000000000000000000000000000000000000000000000000565660605e5e5c5b5b5b53530000000000000000000000000000000000000000000000000000000000000000000000565656565e5e5c5c5b53535353000000000000000000000000000000000000000000000000000000000000004f4f4f0056565655555e5c5453535353004b4b4b0000000000000000000000000000000000000000000000000000004f4f4f4f0056565555554c5454535353004b4b4b4b0000000000000000000000000000000000000000000000000000004f4f4f00000055554d4d4c4c54530000004b4b4b00000000000000000000000000000000000000000000000000000000000000000000004d4d4c4c4c00000000000000000000000000000000000000000000000000000000000000000000000047000000000044444443434300000000000000000000000000000000000000000000000000000000000000000047474747000000000044444343430000000000000042000000000000000000000000000000000000000000000000464747474737000000004444444343430000000000004242424200000000000000000000000000000000000000004646464747373737000000004444434343000000000000004242424200000000000000000000000000000000000000464646463737373734003434004444434300323200000031310042420000000000000000000000000000000000003946464636363737370000343434000000000032323200003131313100000000000000000000000000000000000000004646363636363737000034343400000000000032323200000031313100000000000000000000000000000000000000003636363636360000000034340000000000000032320000000031310000000000000000000000000000000000000000003636363600000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 10 => 0x6100005f000000000000000000000000000000000000000000000000000000000000000000000000000000000000006161005f5f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006200000000000000005d000000000000000000000000000000000000000000000000000000000000000000000000006262000000000000005d5d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060600000000000005b5b00000000000000000000000000000000000000000000000000000000000000000000000000606060600000005b5b5b5b000000000000000000000000000000000000000000000000000000000000000000000000566060605e5e5c5b5b5b5b530000000000000000000000000000000000000000000000000000000000000000000000565656605e5e5c5c5b5b5353530000000000000000000000000000000000000000000000000000000000000000000056565656555e5e5c5c5353535353000000000000000000000000000000000000000000000000000000000000004f00005656565555555c54545353535300004b000000000000000000000000000000000000000000000000000000004f4f000000565555554d4c545453530000004b4b00000000000000000000000000000000000000000000000000000000000000000000554d4d4c4c4c5400000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d4d4c4c4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000444443434300000000000000000000000000000000000000000000000000000000000000000047474700000000000044444443434300000000000000000000000000000000000000000000000000000000000000474747474700000000000044444343430000000000000000004200000000000000000000000000000000000000004646474747373700000000004444444343430000000000000000424200000000000000000000000000000000000046464646473737373700000000004444434343000000000000000000000000000000000000000000000000000000004646464636373737370000003400000000000000003200000000003100000000000000000000000000000000000000464646363636373737000000343400000000000000323200000000313100000000000000000000000000000000000000463636363636370000000000000000000000000000000000000000000000000000000000000000000000000000000000363636363600000000000000000000000000000000000000000000000000000000000000000000000000000000000000363636000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 11 => 0x60606000000000005b5b5b00000000000000000000000000000000000000000000000000000000000000000000000060606060000000005b5b5b5b0000000000000000000000000000000000000000000000000000000000000000000000565660605e5e5c5c5b5b5b535300000000000000000000000000000000000000000000000000000000000000000000565656005e5e5e5c5c5b005353530000000000000000000000000000000000000000000000000000000000000000000056565655555e5c5c54535353530000000000000000000000000000000000000000000000000000000000000000000000565655555555545454535353000000000000000000000000000000000000000000000000000000000000000000000000000055554d4c4c545400000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d4d4c4c4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d4c4c4c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000444443430000000000000000000000000000000000000000000000000000000000000000000047000000000000000044440043430000000000000000000000000000000000000000000000000000000000000047474747000000000000004444444343430000000000000000000000000000000000000000000000000000000000004747474737000000000000004444434343000000000000000000000000000000000000000000000000000000004646464747373737000000000000004444434300000000000000000000000000000000000000000000000000000000464646460037373737000000000000000000000000000000000000000000000000000000000000000000000000004646464636363737370000000000000000000000000000000000000000000000000000000000000000000000000000004646363636363737000000000000000000000000000000000000000000000000000000000000000000000000000000000036363636000000000000000000000000000000000000000000000000000000000000000000000000000000000000003636363600000000000000000000000000000000000000000000000000000000000000000000000000000000000000003600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 12 => 0x6060000000000000005b5b0000000000000000000000000000000000000000000000000000000000000000000000006060600000000000005b5b5b0000000000000000000000000000000000000000000000000000000000000000000000006060605e5e005c5b5b5b5b0000000000000000000000000000000000000000000000000000000000000000000000565600005e5e5e5c5c5b0000535300000000000000000000000000000000000000000000000000000000000000000056565600005e5e5c5c5c00005353530000000000000000000000000000000000000000000000000000000000000000005656565555555e5c545453535353000000000000000000000000000000000000000000000000000000000000000000000000555555554c5454545300000000000000000000000000000000000000000000000000000000000000000000000000000055554d4d4c4c545400000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d4c4c4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d4d4c4c4c00000000000000000000000000000000000000000000000000000000000000000000000000000000000044440043430000000000000000000000000000000000000000000000000000000000000000000000000000000000000044000043000000000000000000000000000000000000000000000000000000000000004747470000000000000000004444004343000000000000000000000000000000000000000000000000000000000000474747470000000000000000444444434343000000000000000000000000000000000000000000000000000000004600474700370000000000000000444400434300000000000000000000000000000000000000000000000000004646464600003737370000000000000000000000000000000000000000000000000000000000000000000000000000464646460000373737000000000000000000000000000000000000000000000000000000000000000000000000000000464600363600373700000000000000000000000000000000000000000000000000000000000000000000000000000000003636363600000000000000000000000000000000000000000000000000000000000000000000000000000000000000363636000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000363600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 13 => 0x6000000000000000005b000000000000000000000000000000000000000000000000000000000000000000000000006060000000000000005b5b000000000000000000000000000000000000000000000000000000000000000000000000000000005e5e5c5c000000000000000000000000000000000000000000000000000000000000000000000000000000560000005e5e5c5c5c000000530000000000000000000000000000000000000000000000000000000000000000000056560000555e5e5c5c5400005353000000000000000000000000000000000000000000000000000000000000000000000000005555555c545454000000000000000000000000000000000000000000000000000000000000000000000000000000005555554d4c54545400000000000000000000000000000000000000000000000000000000000000000000000000000000554d4d4c4c4c5400000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d4d4c4c4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d4c4c4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004700000000000000000000004400004300000000000000000000000000000000000000000000000000000000000000474700000000000000000000444400434300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004600000000003700000000000000000000000000000000000000000000000000000000000000000000000000000000464600000000373700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000363600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x5e5e5c5c5c0000000000000000000000000000000000000000000000000000000000000000000000000000000000005e5e5e5c5c5c000000000000000000000000000000000000000000000000000000000000000000000000000000000055555e5c5c54540000000000000000000000000000000000000000000000000000000000000000000000000000000055555555545454540000000000000000000000000000000000000000000000000000000000000000000000000000000055554d4c4c545400000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d4d4c4c4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d4c4c4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d4c4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0x5e5e005c5c0000000000000000000000000000000000000000000000000000000000000000000000000000000000005e5e5e5c5c5c0000000000000000000000000000000000000000000000000000000000000000000000000000000000005e5e5c5c5c00000000000000000000000000000000000000000000000000000000000000000000000000000000005555555e5c54545400000000000000000000000000000000000000000000000000000000000000000000000000000055555555005454545400000000000000000000000000000000000000000000000000000000000000000000000000000055554d4d4c4c545400000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d4c4c4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d4d4c4c4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d004c4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 16 => 0x5e5e5c5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e5e5c5c5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000555e5e5c5c5400000000000000000000000000000000000000000000000000000000000000000000000000000000005555550054545400000000000000000000000000000000000000000000000000000000000000000000000000000000555555000054545400000000000000000000000000000000000000000000000000000000000000000000000000000000554d4d4c4c4c5400000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d4d4c4c4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d4c4c4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 17 => 0x5e5e005c5c0000000000000000000000000000000000000000000000000000000000000000000000000000000000005e5e5e5c5c5c000000000000000000000000000000000000000000000000000000000000000000000000000000000055555e005c545400000000000000000000000000000000000000000000000000000000000000000000000000000000555555000054545400000000000000000000000000000000000000000000000000000000000000000000000000000000555500000054540000000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d4c4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d4c4c4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d4c4c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 18 => 0x5e5e005c5c0000000000000000000000000000000000000000000000000000000000000000000000000000000000005e5e5e5c5c5c0000000000000000000000000000000000000000000000000000000000000000000000000000000000005e5e005c5c00000000000000000000000000000000000000000000000000000000000000000000000000000000005555000000005454000000000000000000000000000000000000000000000000000000000000000000000000000000555555000000545454000000000000000000000000000000000000000000000000000000000000000000000000000000555500000000545400000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d004c4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d4d4c4c4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d004c4c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 19 => 0x5e00005c000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e5e005c5c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005500000000005400000000000000000000000000000000000000000000000000000000000000000000000000000000555500000000545400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d00004c000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d4d004c4c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

def coneHint (z : Vec) : ℕ :=
  if -22 ≤ z.y ∧ z.y ≤ 16 ∧ -19 ≤ z.z ∧ z.z ≤ 28 then
    (hintPlane z.x >>> (8 * ((z.y-(-22)).toNat * 48 + (z.z-(-19)).toNat))) % 256
  else 0

def hintedRow (z : Vec) : ℕ × ℕ :=
  if coneHint z = 0 then distanceRow z else
    match cones[coneHint z - 1]? with
    | none => distanceRow z
    | some c =>
      if containsCell z c then distanceRowForCone z c else distanceRow z

theorem hintedRow_reads (pairs : PairsChecked) :
    RowsRead hintedRow (candidateDistance baseDistance) := by
  intro u z
  have fallback : readDistanceRow u (distanceRow z) = candidateDistance baseDistance (atCell u z) := by
    have h := readDistanceRow_candidate pairs (atCell u z)
    rw [cell_atCell] at h
    exact h
  unfold hintedRow
  split
  · exact fallback
  split
  · exact fallback
  · rename_i c matchCone
    split
    · rename_i contains
      have mem : c ∈ cones := List.mem_of_getElem? matchCone
      have nonneg : ∀ k, 0 ≤ (c.dual k).dot z := fun k =>
        of_decide_eq_true (List.all_eq_true.mp contains k (List.mem_finRange k))
      have eq := candidateDistance_of_cone baseDistance pairs (atCell u z) c mem
        (fun k => (c.dual k).dot z) (by rw [cell_atCell, point_of_dual c (cone_det mem)]) nonneg
      exact eq.symm
    · exact fallback


end A299898

namespace A299898

open OMA.S_oeis_a299898 PowerSeries Finset

def shellVertices : ℕ → Finset Vertex
  | 0 => ball 0
  | n+1 => ball (n+1) \ ball n

theorem a_eq_shell_card (n : ℕ) : a n = (shellVertices n).card := by cases n <;> rfl

abbrev FiniteBellman := ∀ v, ArchivedVertex v → ConeSmall v →
  BellmanAt (candidateDistance baseDistance) v

theorem mem_shellVertices (pairs : PairsChecked) (finite : FiniteBellman)
    (n : ℕ) (v : Vertex) :
    v ∈ shellVertices n ↔ ArchivedVertex v ∧ candidateDistance baseDistance v = n := by
  cases n with
  | zero => simpa [shellVertices] using ball_iff_candidate baseDistance pairs finite 0 v
  | succ n => exact shell_iff_candidate baseDistance pairs finite n v

noncomputable def faceContribution (u : ℕ) (f : Finset Ray) : Series :=
  match chartFor f with
  | none => 0
  | some chart => chartContribution u chart.1 chart.2

theorem coeff_faceContribution (pairs : PairsChecked) (u n : ℕ) (f : Finset Ray)
    (member : f ∈ openFaces) :
    coeff n (faceContribution u f) = (Nat.card (FaceSphere u n f) : ℚ) := by
  obtain ⟨chart, h⟩ := chartFor_exists member
  obtain ⟨hc, _, exactFace⟩ := chartFor_sound h
  rw [faceContribution, h, coeff_chartContribution pairs u n chart.1 hc chart.2]
  rw [show coneFace chart.1 chart.2 = f from exactFace]

noncomputable def shellFaceFiber (u n : ℕ) (f : Finset Ray) : Finset Vertex :=
  (shellVertices n).filter fun v => (v.1, faceAt (cell v)) = (u, f)

theorem card_shellFaceFiber (pairs : PairsChecked) (finite : FiniteBellman)
    (u n : ℕ) (f : Finset Ray) (valid : 1 ≤ u ∧ u ≤ 72) :
    (shellFaceFiber u n f).card = Nat.card (FaceSphere u n f) := by
  let classify (v : ↥(shellFaceFiber u n f)) :=
    Finset.mem_filter.mp v.2
  let sameIndex (v : ↥(shellFaceFiber u n f)) : v.1.1 = u :=
    congrArg Prod.fst (classify v).2
  have sameVertex (v : ↥(shellFaceFiber u n f)) : atCell u (cell v.1) = v.1 :=
    (congrArg (fun i => atCell i (cell v.1)) (sameIndex v).symm).trans (atCell_cell v.1)
  let e : ↥(shellFaceFiber u n f) ≃ FaceSphere u n f := {
    toFun := fun v =>
      ⟨⟨cell v.1, congrArg Prod.snd (classify v).2⟩, by
        change candidateDistance baseDistance (atCell u (cell v.1)) = n
        rw [sameVertex v]
        exact ((mem_shellVertices pairs finite n v.1).mp (classify v).1).2⟩
    invFun := fun z =>
      ⟨atCell u z.1.1, Finset.mem_filter.mpr
        ⟨(mem_shellVertices pairs finite n _).mpr ⟨valid, z.2⟩, by
          change (u, faceAt (cell (atCell u z.1.1))) = (u, f)
          rw [cell_atCell, z.1.2]⟩⟩
    left_inv := fun v => Subtype.ext (sameVertex v)
    right_inv := fun z => Subtype.ext (Subtype.ext (cell_atCell u z.1.1))
  }
  have counts := Nat.card_congr e
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at counts
  exact counts

def quotientIndices : Finset ℕ := Finset.Icc 1 72

noncomputable def faceSum : Series :=
  ∑ u ∈ quotientIndices, ∑ f ∈ openFaces, faceContribution u f

theorem generatingFunction_eq_faceSum (pairs : PairsChecked) (finite : FiniteBellman) :
    generatingFunction = faceSum := by
  ext n
  rw [generatingFunction, coeff_mk, faceSum, map_sum]
  simp only [map_sum]
  rw [a_eq_shell_card]
  have partition :
      (shellVertices n).card =
        ∑ p ∈ quotientIndices ×ˢ openFaces, (shellFaceFiber p.1 n p.2).card := by
    apply card_eq_sum_card_fiberwise (f := fun v : Vertex => (v.1, faceAt (cell v)))
    intro v hv
    have valid := ((mem_shellVertices pairs finite n v).mp hv).1
    have vertexIndex : v.1 ∈ quotientIndices := mem_Icc.mpr valid
    change (v.1, faceAt (cell v)) ∈ quotientIndices ×ˢ openFaces
    rw [Finset.mem_product]
    exact ⟨vertexIndex, faceAt_listed (cell v)⟩
  rw [partition, Nat.cast_sum, sum_product]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro f hf
  rw [coeff_faceContribution pairs u n f hf,
    card_shellFaceFiber pairs finite u n f (mem_Icc.mp hu)]


end A299898

namespace A299898

def rawCellMask : ℤ → ℕ
  | -18 => 0x2400000000000000000000000000000000010400000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -17 => 0x2800000000000000000000000000000000010800000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -16 => 0x7800000000000000000000010800000000011000000000012000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -15 => 0x4800000000007000000000000000000000031800000000012000000000014000000000024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -14 => 0x500000000000f00000000001100000000003300000000001400000000003c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -13 => 0xf00000000000e00000000003300000000003600000000003c000000000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -12 => 0x240000000000000000000000000000000000000000000000900000000000e00000000001e00000000007700000000003c000000000438400000000048000000000000000000000402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -11 => 0x280000000000480000000000000000000000000000000000a00000000001e00000000003e00000000007e000000000238800000000478800000000000000000000606000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -10 => 0x780000000000500000000000900000000000000000000001e00000000001c00000000007e00000000017d00000000067980000000045100000000070e000000000404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -9 => 0x41008200000000000000000000000000000200700200000000f00000000000a00000000001200000000001c00000000003c0000000020fe08000000037b00000000067300000000079e00000000060c000000000000000000000000000000000000000000000000000000002010000000000000000000000000000000000000000000000000000000000000000000002400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -8 => 0x41010400000063031800000000000000000300f00c00000100e01000000001e00000000001400000000003c00000000107c1000000031fe3000000007770000000007fe00000000071c000000000408000000000000000000000000000000001010000000003030000000000000000000000000000000000000000000001200000000001400000000002400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -7 => 0x410208000000630630000000770ee000000380e03800000181e06000000081c08000000003c0000000008382000000018fc600000003bfee000000007fe0000000007bc000000000618000000000000000000000810000000001830000000003870000000000000000000000900000000000a00000000001e00000000001400000000002400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -6 => 0x410082000000410104000000410208000000410410000000630c60000000771dc000001ffffffe000001c1c1c0000000c3c300000000438400000000c78c00000001dfdc0000001fffff800000007fc000000000738000000000410000000000c30000000001c70000000003cf0000000004510000000008f10000000010e10000000001e00000000001400000000002400000000004400000000008400000000010400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -5 => 0x630318000000630630000000630c600000006318c0000000773b8000000ffffff800000ffffff0000000e38e00000000679800000000efb80000000fffff0000000ffffe000000007f8000000000630000000000e70000000001ef0000000003ff000000000673000000000cf30000000008e20000000001e0000000000360000000000660000000000c600000000008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -4 => 0x770ee0000000771dc0000000773b80000000777700000007ffffe0000007ffffc0000007ffff80000000777000000007fffe00000007fffc00000007fff800000000770000000000ff0000000001ff0000000003ff0000000007770000000006f60000000005f40000000003f00000000007700000000006600000000004400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -3 => 0x240000000000280000000000780000000200700200000300f00c00000380e03800001ffffffe00000ffffff8000007ffffe0000003ffff80000003ffff00000003fffe00000003fffc00000003fff800000003fff000000003ffe00000000ffff00000003ffff8000000fffffc0000003bfee000000063fc6000000083f82000000003f00000000003e00000000003c0000000000380000000000780000000000700000000000f00000000000a000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -2 => 0x480000000000500000000000f00000000100e01000000181e060000001c1c1c000000ffffff0000007ffffc0000003ffff00000001fffc00000001fff800000001fff000000001ffe000000001ffc000000007ffe00000001ffff00000007ffff80000001dfdc000000031f8c000000041f04000000001e00000000001c00000000003c00000000003800000000007800000000005000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | -1 => 0x900000000000a00000000001e00000000081c080000000c3c300000000e38e00000007ffff80000003fffe00000001fff800000000ffe000000000ffc000000000ff8000000003ffc00000000fffe00000003ffff00000000efb8000000018f18000000020e08000000001e00000000001c00000000003c00000000002800000000004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0 => 0x1200000000001400000000003c000000000438400000000679800000000777000000003fffc00000001fff000000000ffc0000000007f0000000001ff8000000007ffc00000001fffe00000000777000000000cf30000000010e10000000001e00000000001400000000002400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x900000000000a00000000001e00000000001c00000000003c000000000838200000000c78c00000000efb800000007fffe00000003fff800000001ffe000000000ff8000000001ff8000000003ff800000000fffc00000003fffe0000000fffff000000038e38000000061e18000000081c08000000003c00000000002800000000004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x480000000000500000000000f00000000000e00000000001e00000000001c00000000003c00000000107c1000000018fc600000001dfdc0000000fffff00000007fffc00000003fff000000001ffc000000003ffc000000007ffc00000000fffc00000001fffc00000007fffe0000001fffff0000007fffff8000001c1c1c000000303c0c000000403804000000007800000000005000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x240000000000280000000000780000000000700000000000f00000000000e00000000001e00000000003e00000000007e0000000020fe0800000031fe300000003bfee0000001fffff8000000ffffe00000007fff800000003ffe000000007ffe00000000fffe00000001fffe00000003fffe00000007fffe0000000ffffe0000003fffff000000ffffff800003ffffffc00000e0380e00000180780600000200700200000000f00000000000a000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x1100000000003300000000007700000000007e00000000017d00000000037b0000000007770000000007fe0000000007fc0000000007f800000000077000000000ffff00000001ffff00000003ffff0000000077700000000fffff0000001fffff0000003fffff0000000777700000000ee7700000001dc7700000003b8770000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x1080000000003180000000003300000000003600000000003c0000000002388000000006798000000006730000000007fe0000000007bc000000000738000000000630000000000ff000000003ffff80000007ffff80000000efb800000000cf3000000003ce380000007fffff800000ffffff8000001ee77000000018c630000000318630000000630630000000c60630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x1040000000001080000000001100000000001200000000001400000000003c00000000043840000000047880000000045100000000079e00000000071c000000000618000000000410000000000e70000000001ff00000000fffffc0000001dfdc000000018f18000000010e10000000071e180000001f1c1c000003ffffffc000007dc770000000718630000000410410000000820410000001040410000002080410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 7 => 0x1200000000001400000000003c00000000002800000000004800000000000000000000070e00000000060c000000000408000000000000000000000c30000000001ef0000000003ff000000003bfee000000031f8c000000020e08000000001e000000000c1c080000003c3c0c000000fc380e000001fb8770000001e30630000001820410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 8 => 0x12000000000014000000000024000000000000000000000000000000000000000000000606000000000404000000000000000000000000000000000810000000001c70000000003ff0000000007770000000063fc6000000041f04000000001e00000000001400000000103c00000000703804000001f07806000007700000000007c60630000007040410000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 9 => 0x12000000000000000000000000000000000000000000000000000000000000000000000402000000000000000000000000000000000000000000000000000000001830000000003cf0000000006730000000006f60000000083f82000000001e00000000001c00000000002400000000002800000000c07800000003c0700200000cc0000000001980000000001e080410000018000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 10 => 0x101000000000387000000000451000000000cf30000000005f40000000003f00000000001c00000000003c0000000000000000000000480000000100500000000700f000000011000000000063000000000044000000000070000000000040000000000000000000000000000000000000000000000000000000000
  | 11 => 0x3030000000000000000000008f10000000008e20000000003f00000000003e00000000003c0000000000280000000000000000000000000000000000900000000c00a000000000000000000084000000000108000000000000000000000180000000000000000000000000000000000000000000000
  | 12 => 0x2010000000000000000000000900000000010e10000000001e00000000007700000000003c00000000003800000000004800000000000000000000000000000000000000000010012000000000000000000000000000000410000000000000000000000000000000000400000000000000000000000
  | 13 => 0xa00000000001e00000000003600000000006600000000003800000000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x1e00000000001400000000006600000000004400000000007800000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0x120000000000140000000000240000000000c600000000000000000000007000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 16 => 0x140000000000240000000000440000000000840000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 17 => 0x240000000000000000000000840000000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 18 => 0x2400000000000000000000000000000000010400000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

def cellMask (x : ℤ) : ℕ :=
  if -18 ≤ x ∧ x ≤ 18 then rawCellMask x else 0

def cellsAtX (x : ℤ) : List (ℤ × ℤ) :=
  (List.range (39*48)).filterMap fun i =>
    if (cellMask x).testBit i then some ((i/48 : ℕ) - (22 : ℤ), (i%48 : ℕ) - (19 : ℤ))
    else none

theorem cellsAtX_outside (x : ℤ) (outside : ¬ (-18 ≤ x ∧ x ≤ 18)) :
    cellsAtX x = [] := by
  simp [cellsAtX, cellMask, outside]

def cellListed (z : Vec) : Bool :=
  if -22 ≤ z.y ∧ z.y ≤ 16 ∧ -19 ≤ z.z ∧ z.z ≤ 28 then
    (cellMask z.x).testBit ((z.y+22).toNat*48 + (z.z+19).toNat)
  else false

theorem listed_mem (x y z : ℤ) (listed : cellListed ⟨x, y, z⟩ = true) :
    (y, z) ∈ cellsAtX x := by
  unfold cellListed at listed
  split at listed
  · rename_i bounds
    change -22 ≤ y ∧ y ≤ 16 ∧ -19 ≤ z ∧ z ≤ 28 at bounds
    have hy : (((y+22).toNat : ℕ) : ℤ) = y+22 := Int.toNat_of_nonneg (by omega)
    have hz : (((z+19).toNat : ℕ) : ℤ) = z+19 := Int.toNat_of_nonneg (by omega)
    let i := (y+22).toNat*48 + (z+19).toNat
    have quotient : i/48 = (y+22).toNat := by dsimp [i]; omega
    have modulus : i%48 = (z+19).toNat := by dsimp [i]; omega
    apply List.mem_filterMap.mpr
    refine ⟨i, List.mem_range.mpr (by dsimp [i]; omega), ?_⟩
    simp only [show (cellMask x).testBit i = true from listed, if_true, quotient, modulus]
    simp [hy, hz]
  · contradiction

theorem all_of_chunks {α : Type*} (xs : List α) (p : α → Bool) (chunks : ℕ)
    (enough : xs.length ≤ 16*chunks)
    (each : ∀ i : Fin chunks, (((xs.drop (16*i.val)).take 16).all p) = true) :
    xs.all p = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  let j : Fin chunks := ⟨i/16, by omega⟩
  have present : (((xs.drop (16*j.val)).take 16)[i%16]?) = some xs[i] := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    rw [show 16*j.val+i%16 = i by dsimp [j]; omega, List.getElem?_eq_getElem hi]
  exact List.all_eq_true.mp (each j) _ (List.mem_of_getElem? present)

def checkPlaneList (x : ℤ) (ys : List (ℤ × ℤ)) : Bool :=
  ys.all fun (y, z) => checkPackedCell hintedRow ⟨x, y, z⟩

def checkConeCoverage (c : Cone) : Bool :=
  smallCoordinates.all fun coords => cellListed (c.point coords)

theorem smallCell_listed_of (verified : ∀ c ∈ cones, checkConeCoverage c = true)
    (z : Vec) (small : z ∈ smallCells) : cellListed z = true := by
  obtain ⟨c, mem, h⟩ := List.mem_flatMap.mp small
  obtain ⟨coords, inRange, rfl⟩ := List.mem_map.mp h
  exact List.all_eq_true.mp (verified c mem) coords inRange

theorem finite_bellman_of_planes (pairs : PairsChecked)
    (coverage : ∀ c ∈ cones, checkConeCoverage c = true)
    (verified : ∀ x, (cellsAtX x).all (fun (y, z) => checkPackedCell hintedRow ⟨x, y, z⟩) = true) :
    ∀ v, ArchivedVertex v → ConeSmall v → BellmanAt (candidateDistance baseDistance) v := by
  apply finite_bellman_of_packed hintedRow (hintedRow_reads pairs)
  rintro ⟨x, y, z⟩ mem
  have listed := smallCell_listed_of coverage _ mem
  have inPlane : (y, z) ∈ cellsAtX x := listed_mem x y z listed
  exact List.all_eq_true.mp (verified x) (y, z) inPlane

set_option maxHeartbeats 0 in
def cover_all_small : cones.all checkConeCoverage = true := by
  decide +kernel

theorem every_small_cell_listed (z : Vec) (small : z ∈ smallCells) : cellListed z = true :=
  smallCell_listed_of (List.all_eq_true.mp cover_all_small) z small


end A299898

namespace A299898

open OMA.S_oeis_a299898 PowerSeries

def commonPeriods : List ℕ := [9, 9, 9, 12, 12, 12, 16, 16, 16, 21, 21, 21, 30, 30, 30]

def allowedPeriods : List ℕ := [9, 12, 16, 21, 30]

def all_periods_allowed :
    cones.all (fun c => (List.finRange 3).all
      (fun i => allowedPeriods.contains (c.ray i).length)) = true := by
  decide +kernel

theorem chart_period_count_le (c : Cone) (hc : c ∈ cones) (mask : Fin 3 → ℤ) (d : ℕ) :
    (chartPeriods c mask).count d ≤ commonPeriods.count d := by
  by_cases present : d ∈ chartPeriods c mask
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp present
    have period : (c.ray i).length ∈ allowedPeriods := List.contains_iff_mem.mp
      (List.all_eq_true.mp (List.all_eq_true.mp all_periods_allowed c hc) i (List.mem_finRange i))
    have len : (chartPeriods c mask).length ≤ 3 := by
      simpa [chartPeriods, supportOrder] using
        List.length_filter_le (l := List.finRange 3) (p := fun j => decide (0 < mask j))
    have countEq : commonPeriods.count (c.ray i).length = 3 := by
      simp only [allowedPeriods, List.mem_cons, List.not_mem_nil, or_false] at period
      rcases period with e | e | e | e | e <;> rw [e] <;> decide
    rw [countEq]
    exact List.count_le_length.trans len
  · rw [List.count_eq_zero_of_not_mem present]
    exact Nat.zero_le _

theorem common_perm (c : Cone) (hc : c ∈ cones) (mask : Fin 3 → ℤ) :
    commonPeriods.Perm (chartPeriods c mask ++ commonPeriods.diff (chartPeriods c mask)) := by
  apply List.perm_iff_count.mpr
  intro d
  rw [List.count_append, List.count_diff]
  have bound := chart_period_count_le c hc mask d
  omega

theorem rayDenominator_eq_prod (ds : List ℕ) :
    rayDenominator ds = (ds.map fun d => 1 - (X : Series)^d).prod := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [rayDenominator, ih]

theorem rayDenominator_append (ds es : List ℕ) :
    rayDenominator (ds ++ es) = rayDenominator ds * rayDenominator es := by
  simp [rayDenominator_eq_prod]

theorem rayDenominator_perm {ds es : List ℕ} (eq : ds.Perm es) :
    rayDenominator ds = rayDenominator es := by
  rw [rayDenominator_eq_prod, rayDenominator_eq_prod]
  exact (eq.map _).prod_eq

abbrev IntPoly := Polynomial ℤ

noncomputable def evaluate : IntPoly →+* Series :=
  Polynomial.eval₂RingHom (Int.castRingHom Series) PowerSeries.X

@[simp] theorem evaluate_X : evaluate Polynomial.X = (PowerSeries.X : Series) :=
  Polynomial.eval₂_X _ _

noncomputable def periodPoly : List ℕ → IntPoly
  | [] => 1
  | d :: ds => (1 - Polynomial.X^d) * periodPoly ds

@[simp] theorem evaluate_periodPoly (ds : List ℕ) :
    evaluate (periodPoly ds) = rayDenominator ds := by
  induction ds with
  | nil => simp [periodPoly, rayDenominator]
  | cons d ds ih =>
    simp only [periodPoly, rayDenominator, map_mul, map_sub, map_one, map_pow, ih, evaluate_X]

noncomputable def clearedChart (u : ℕ) (c : Cone) (mask : Fin 3 → ℤ) : IntPoly :=
  Polynomial.X^(baseDistance u (c.point (supportCoordinate mask))) *
    periodPoly (commonPeriods.diff (chartPeriods c mask))

theorem clear_chart (u : ℕ) (c : Cone) (hc : c ∈ cones) (mask : Fin 3 → ℤ) :
    rayDenominator commonPeriods * chartContribution u c mask = evaluate (clearedChart u c mask) := by
  let ds := chartPeriods c mask
  let es := commonPeriods.diff ds
  have factors : rayDenominator commonPeriods = rayDenominator ds * rayDenominator es :=
    (rayDenominator_perm (common_perm c hc mask)).trans (rayDenominator_append _ _)
  rw [factors, chartContribution, clearedChart, map_mul, map_pow, evaluate_periodPoly, evaluate_X]
  change (rayDenominator ds * rayDenominator es) *
    ((X : Series)^(baseDistance u (c.point (supportCoordinate mask))) * rayProduct ds) =
      (X : Series)^(baseDistance u (c.point (supportCoordinate mask))) * rayDenominator es
  calc
    _ = (rayDenominator ds * rayProduct ds) *
        ((X : Series)^(baseDistance u (c.point (supportCoordinate mask))) * rayDenominator es) := by ring
    _ = _ := by rw [rayProduct_cancel ds (chartPeriods_positive c hc mask), one_mul]

noncomputable def clearedFace (u : ℕ) (f : Finset Ray) : IntPoly :=
  match chartFor f with
  | none => 0
  | some chart => clearedChart u chart.1 chart.2

noncomputable def clearedSum : IntPoly :=
  ∑ u ∈ quotientIndices, ∑ f ∈ openFaces, clearedFace u f

theorem clear_face (u : ℕ) (f : Finset Ray) :
    rayDenominator commonPeriods * faceContribution u f = evaluate (clearedFace u f) := by
  cases h : chartFor f with
  | none => simp [faceContribution, clearedFace, h]
  | some c =>
    rw [faceContribution, clearedFace, h]
    exact clear_chart u c.1 (chartFor_sound h).1 c.2

theorem clear_faceSum : rayDenominator commonPeriods * faceSum = evaluate clearedSum := by
  simp only [faceSum, clearedSum, Finset.mul_sum, map_sum, clear_face]

noncomputable def numeratorPoly : IntPoly :=
  let x : IntPoly := Polynomial.X
  1 + 3*x + 5*x^2 + 7*x^3 + 11*x^4 + 17*x^5 + 22*x^6 + 27*x^7 +
    32*x^8 + 35*x^9 + 36*x^10 + 36*x^11 + 35*x^12 + 32*x^13 +
    27*x^14 + 22*x^15 + 18*x^16 + 13*x^17 + 8*x^18 + 5*x^19 + 3*x^20 + x^21

noncomputable def denominatorPoly : IntPoly :=
  let x : IntPoly := Polynomial.X
  (1-x)^3 * (1+x+x^2) * (1+x^4) * (1+x^3+x^6) *
    (1+x+x^2+x^3+x^4+x^5+x^6)

@[simp] theorem evaluate_numeratorPoly : evaluate numeratorPoly = numerator := by
  simp only [numeratorPoly, numerator, map_mul, map_pow, map_add, map_one, map_ofNat, evaluate_X]

@[simp] theorem evaluate_denominatorPoly : evaluate denominatorPoly = denominator := by
  simp only [denominatorPoly, denominator, map_mul, map_pow, map_add, map_one, map_sub, evaluate_X]

theorem rational_of_cleared_polynomial (p : IntPoly)
    (cleared : rayDenominator commonPeriods * faceSum = evaluate p)
    (identity : denominatorPoly * p = numeratorPoly * periodPoly commonPeriods) :
    denominator * faceSum = numerator := by
  have good : ∀ d ∈ commonPeriods, 0 < d := by
    intro d h
    simp [commonPeriods] at h
    rcases h with e | e | e | e | e <;> rw [e] <;> decide
  have inverse := rayProduct_cancel commonPeriods good
  have eq := congrArg evaluate identity
  simp only [map_mul, evaluate_numeratorPoly, evaluate_denominatorPoly, evaluate_periodPoly,
    ← cleared] at eq
  calc
    denominator * faceSum =
        (denominator * (rayDenominator commonPeriods * faceSum)) * rayProduct commonPeriods := by
      calc
        _ = denominator * faceSum * (rayDenominator commonPeriods * rayProduct commonPeriods) := by
          rw [inverse, mul_one]
        _ = _ := by ring
    _ = numerator := by rw [eq, mul_assoc, inverse, mul_one]

theorem rational_of_polynomial_identity
    (identity : denominatorPoly * clearedSum = numeratorPoly * periodPoly commonPeriods) :
    denominator * faceSum = numerator :=
  rational_of_cleared_polynomial clearedSum clear_faceSum identity


end A299898

namespace A299898

namespace Coefficients

abbrev Code := List ℤ

def add : Code → Code → Code
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: add p q

def scale (k : ℤ) (q : Code) : Code :=
  q.map (k * ·)

def multiply : Code → Code → Code
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: multiply p q)

def monomial (n : ℕ) : Code := List.replicate n 0 ++ [1]

def factors : List ℕ → Code
  | [] => [1]
  | d :: ds => multiply (add [1] (scale (-1) (monomial d))) (factors ds)

noncomputable def denote : Code → IntPoly
  | [] => 0
  | a :: p => Polynomial.C a + Polynomial.X * denote p

@[simp] theorem denote_add (p q : Code) : denote (add p q) = denote p + denote q := by
  induction p generalizing q with
  | nil => simp [add, denote]
  | cons a p ih =>
    cases q with
    | nil => simp [add, denote]
    | cons b q =>
      simp [add, denote, ih, map_add]
      ring

@[simp] theorem denote_scale (k : ℤ) (q : Code) :
    denote (scale k q) = Polynomial.C k * denote q := by
  induction q with
  | nil => simp [denote, scale]
  | cons a q ih =>
    simp only [scale, List.map_cons, denote, map_mul] at ih ⊢
    rw [ih]
    ring

@[simp] theorem denote_multiply (p q : Code) :
    denote (multiply p q) = denote p * denote q := by
  induction p with
  | nil => simp [multiply, denote]
  | cons a p ih =>
    simp [multiply, denote, ih]
    ring

@[simp] theorem denote_monomial (n : ℕ) : denote (monomial n) = Polynomial.X^n := by
  induction n with
  | zero => simp [monomial, denote]
  | succ n ih =>
    have shape : monomial (n+1) = 0 :: monomial n := by rfl
    rw [shape, denote, ih, map_zero, zero_add, pow_succ, mul_comm]

@[simp] theorem denote_factors (ds : List ℕ) : denote (factors ds) = periodPoly ds := by
  induction ds with
  | nil => simp [factors, periodPoly, denote]
  | cons d ds ih =>
    simp [factors, periodPoly, ih, denote, sub_eq_add_neg]

def shift (d : ℕ) (p : Code) : Code := List.replicate d 0 ++ p

@[simp] theorem denote_shift (d : ℕ) (p : Code) :
    denote (shift d p) = Polynomial.X^d * denote p := by
  induction d with
  | zero => simp [shift]
  | succ d ih =>
    have h : shift (d+1) p = 0 :: shift d p := by rfl
    rw [h, denote, ih, map_zero, zero_add, pow_succ']
    ring

def applyFactors : List ℕ → Code → Code
  | [], p => p
  | d :: ds, p => applyFactors ds (add p (shift d (scale (-1) p)))

@[simp] theorem denote_applyFactors (ds : List ℕ) (p : Code) :
    denote (applyFactors ds p) = denote p * periodPoly ds := by
  induction ds generalizing p with
  | nil => simp [applyFactors, periodPoly]
  | cons d ds ih =>
    simp only [applyFactors, periodPoly, ih, denote_add, denote_shift, denote_scale, map_neg, map_one]
    ring

def truncateZeros : Code → Code
  | [] => []
  | a :: p =>
    let q := truncateZeros p
    if a = 0 ∧ q = [] then [] else a :: q

@[simp] theorem denote_truncateZeros (p : Code) : denote (truncateZeros p) = denote p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    unfold truncateZeros
    dsimp only
    split
    · rename_i zero
      obtain ⟨rfl, empty⟩ := zero
      rw [empty, denote] at ih
      simp [denote, ← ih]
    · rw [denote, denote, ih]

end Coefficients


end A299898

namespace A299898

open Coefficients OMA.S_oeis_a299898

def sumCodes : List Code → Code
  | [] => []
  | p :: ps => add p (sumCodes ps)

theorem denote_sumCodes (ps : List Code) :
    denote (sumCodes ps) = (ps.map denote).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [sumCodes, ih]

def polynomialForChart (chart : FaceChart) : Code :=
  let representative := chart.1.point (supportCoordinate chart.2)
  applyFactors (commonPeriods.diff (chartPeriods chart.1 chart.2))
    (sumCodes ((List.range' 1 72).map fun u => monomial (baseDistance u representative)))

theorem denote_polynomialForChart (chart : FaceChart) :
    denote (polynomialForChart chart) =
      ∑ u ∈ quotientIndices, clearedChart u chart.1 chart.2 := by
  simp only [polynomialForChart, denote_applyFactors, denote_sumCodes, List.map_map,
    Function.comp_def, denote_monomial, clearedChart, ← Finset.sum_mul]
  congr 1

def polynomialForFace (f : Finset Ray) : Code :=
  match chartFor f with
  | none => []
  | some chart => polynomialForChart chart

theorem denote_polynomialForFace (f : Finset Ray) :
    denote (polynomialForFace f) = ∑ u ∈ quotientIndices, clearedFace u f := by
  cases h : chartFor f with
  | none => simp [polynomialForFace, clearedFace, h, denote]
  | some chart => simpa [polynomialForFace, clearedFace, h] using denote_polynomialForChart chart

def chartRepresentative (chart : FaceChart) : Vec :=
  chart.1.point (supportCoordinate chart.2)

theorem representative_identifies_face (pairs : PairsChecked) (chart : FaceChart)
    (member : chart.1 ∈ cones) :
    faceAt (chartRepresentative chart) = chartFace chart := by
  rw [chartRepresentative, faceAt_of_cone pairs _ chart.1 member _ rfl]
  · exact coneFace_support chart.1 chart.2
  · intro i
    unfold supportCoordinate
    split <;> decide

theorem same_face_representative (a b : FaceChart) (ha : a.1 ∈ cones) (hb : b.1 ∈ cones)
    (faces : chartFace a = chartFace b) : chartRepresentative a = chartRepresentative b := by
  have sum (chart : FaceChart) (mem : chart.1 ∈ cones) (axis : Vec → ℤ)
      (axisAdd : ∀ v w, axis (v.add w) = axis v + axis w)
      (axisScale : ∀ t v, axis (v.scale t) = t * axis v) :
      axis (chartRepresentative chart) = ∑ r ∈ chartFace chart, axis r.vector := by
    rw [chartRepresentative, support_point_field _ _ axis axisAdd axisScale, chartFace, coneFace,
      Finset.sum_image]
    intro i _ j _ eq
    exact ray_vector_injective chart.1 (cone_det mem) (congrArg Ray.vector eq)
  apply vec_eq_of_fields
  · rw [sum a ha Vec.x (fun _ _ => rfl) (fun _ _ => rfl),
      sum b hb Vec.x (fun _ _ => rfl) (fun _ _ => rfl), faces]
  · rw [sum a ha Vec.y (fun _ _ => rfl) (fun _ _ => rfl),
      sum b hb Vec.y (fun _ _ => rfl) (fun _ _ => rfl), faces]
  · rw [sum a ha Vec.z (fun _ _ => rfl) (fun _ _ => rfl),
      sum b hb Vec.z (fun _ _ => rfl) (fun _ _ => rfl), faces]

def faceList : List (Finset Ray) := (charts.map chartFace).dedup

theorem faceList_faces : faceList.toFinset = openFaces := by
  ext f
  simp [faceList, openFaces]

def clearedCode : Code := sumCodes (faceList.map polynomialForFace)

theorem denote_clearedCode : denote clearedCode = clearedSum := by
  have dup : faceList.Nodup := List.nodup_dedup _
  rw [clearedCode, denote_sumCodes, List.map_map, ← List.sum_toFinset _ dup,
    faceList_faces, clearedSum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  exact denote_polynomialForFace f

def numeratorCode : Code :=
  [1, 3, 5, 7, 11, 17, 22, 27, 32, 35, 36, 36, 35, 32, 27, 22, 18, 13, 8, 5, 3, 1]

def denominatorCode : Code :=
  multiply (factors [1, 1, 1])
    (multiply [1, 1, 1] (multiply [1, 0, 0, 0, 1]
      (multiply [1, 0, 0, 1, 0, 0, 1] [1, 1, 1, 1, 1, 1, 1])))

theorem denote_numeratorCode : denote numeratorCode = numeratorPoly := by
  simp [numeratorCode, numeratorPoly, denote]
  ring

theorem denote_denominatorCode : denote denominatorCode = denominatorPoly := by
  simp [denominatorCode, denominatorPoly, periodPoly, denote]
  ring

def crossMultiplication : Bool :=
  truncateZeros (multiply denominatorCode clearedCode) ==
    truncateZeros (multiply numeratorCode (factors commonPeriods))

theorem crossMultiplication_sound (checked : crossMultiplication = true) :
    denominator * faceSum = numerator := by
  apply rational_of_polynomial_identity
  have equal := congrArg denote (beq_iff_eq.mp checked)
  simpa only [denote_truncateZeros, denote_multiply, denote_clearedCode,
    denote_numeratorCode, denote_denominatorCode, denote_factors] using equal


end A299898

namespace A299898

open OMA.S_oeis_a299898 PowerSeries Coefficients Finset

set_option maxHeartbeats 0 in
def entry (p : Code) (i : ℕ) : ℤ := p[i]?.getD 0

set_option maxHeartbeats 0 in
def convolutionAt (p : Code) (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ range p.length, if k ≤ n then (entry p k : ℚ) * f (n-k) else 0

set_option maxHeartbeats 0 in
@[simp] theorem evaluate_denote_cons (a : ℤ) (p : Code) :
    evaluate (denote (a::p)) = C (a : ℚ) + X * evaluate (denote p) := by
  simp only [denote, map_add, map_mul, evaluate_X]
  congr 1
  change (Polynomial.C a).eval₂ (Int.castRingHom Series) X = C (a : ℚ)
  rw [Polynomial.eval₂_C]
  change (a : Series) = C (a : ℚ)
  exact (map_intCast (PowerSeries.C : ℚ →+* Series) a).symm

set_option maxHeartbeats 0 in
theorem coeff_convolutionAt (p : Code) (f : ℕ → ℚ) (n : ℕ) :
    coeff n (evaluate (denote p) * PowerSeries.mk f) = convolutionAt p f n := by
  induction p generalizing n with
  | nil => simp [denote, convolutionAt]
  | cons a p ih =>
    rw [evaluate_denote_cons, add_mul, mul_assoc, map_add, coeff_C_mul, coeff_mk]
    simp only [convolutionAt, List.length_cons, sum_range_succ', entry,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Nat.zero_le, if_true, Nat.sub_zero]
    cases n with
    | zero =>
      rw [coeff_zero_X_mul]
      simp
    | succ n =>
      rw [coeff_succ_X_mul, ih, convolutionAt]
      simp only [entry, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
      ring

set_option maxHeartbeats 0 in
theorem coeff_denote_entry (p : Code) (n : ℕ) :
    coeff n (evaluate (denote p)) = (entry p n : ℚ) := by
  induction p generalizing n with
  | nil => simp [denote, entry]
  | cons a p ih =>
    rw [evaluate_denote_cons, map_add, coeff_C]
    cases n with
    | zero => simp [entry, coeff_zero_X_mul]
    | succ n => simp [entry, coeff_succ_X_mul, ih]

set_option maxHeartbeats 0 in
def denominatorMoment (j : ℕ) : ℚ :=
  ∑ k ∈ range denominatorCode.length, (entry denominatorCode k : ℚ) * (k : ℚ)^j

set_option maxHeartbeats 0 in
def denominator_moments :
    denominatorMoment 0 = 0 ∧ denominatorMoment 1 = 0 ∧ denominatorMoment 2 = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem quadratic_annihilated (n : ℕ) (enough : denominatorCode.length ≤ n) :
    ∑ k ∈ range denominatorCode.length,
      (entry denominatorCode k : ℚ) * quadraticPart (n-k) = 0 := by
  have formula (k : ℕ) (hk : k ∈ range denominatorCode.length) :
      (entry denominatorCode k : ℚ) * quadraticPart (n-k) =
        ((entry denominatorCode k : ℚ) * (k : ℚ)^0) * quadraticPart n +
        ((entry denominatorCode k : ℚ) * (k : ℚ)^1) *
          (13/63 - (22/7 : ℚ)*(n : ℚ)) +
        ((entry denominatorCode k : ℚ) * (k : ℚ)^2) * (11/7) := by
    unfold quadraticPart
    rw [Nat.cast_sub (by have := mem_range.mp hk; omega)]
    ring
  rw [sum_congr rfl formula]
  simp only [sum_add_distrib, ← sum_mul]
  change denominatorMoment 0 * quadraticPart n +
    denominatorMoment 1 * (13/63 - (22/7 : ℚ)*(n : ℚ)) +
    denominatorMoment 2 * (11/7) = 0
  simp [denominator_moments.1, denominator_moments.2.1, denominator_moments.2.2]

set_option maxHeartbeats 0 in
theorem convolution_closedForm_large (n : ℕ) (enough : denominatorCode.length ≤ n) :
    convolutionAt denominatorCode closedForm n =
      ∑ k ∈ range denominatorCode.length, (entry denominatorCode k : ℚ) * periodicPart (n-k) := by
  have each (k : ℕ) (member : k ∈ range denominatorCode.length) :
      (if k ≤ n then (entry denominatorCode k : ℚ) * closedForm (n-k) else 0) =
        (entry denominatorCode k : ℚ) * quadraticPart (n-k) +
        (entry denominatorCode k : ℚ) * periodicPart (n-k) := by
    have smaller : k < n := (mem_range.mp member).trans_le enough
    rw [if_pos smaller.le, closedForm_parts, if_neg (by omega : n-k ≠ 0), sub_zero, mul_add]
  rw [convolutionAt, sum_congr rfl each, sum_add_distrib, quadratic_annihilated n enough, zero_add]

set_option maxHeartbeats 0 in
theorem convolution_closedForm_step (n : ℕ) (enough : denominatorCode.length ≤ n) :
    convolutionAt denominatorCode closedForm (n+504) = convolutionAt denominatorCode closedForm n := by
  rw [convolution_closedForm_large _ (by omega), convolution_closedForm_large n enough]
  apply sum_congr rfl
  intro k hk
  have le : k ≤ n := (mem_range.mp hk).le.trans enough
  rw [show n+504-k = n-k+504 by omega, periodicPart_step]

set_option maxHeartbeats 0 in
def convolutionList (f : ℕ → ℚ) : Code → ℕ → ℚ
  | [], _ => 0
  | a :: _, 0 => (a : ℚ) * f 0
  | a :: p, n+1 => (a : ℚ) * f (n+1) + convolutionList f p n

set_option maxHeartbeats 0 in
theorem convolutionList_eq (f : ℕ → ℚ) (p : Code) (n : ℕ) :
    convolutionList f p n = convolutionAt p f n := by
  induction p generalizing n with
  | nil => simp [convolutionList, convolutionAt]
  | cons a p ih =>
    simp only [convolutionAt, List.length_cons, sum_range_succ', entry,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Nat.zero_le, if_true, Nat.sub_zero]
    cases n with
    | zero => simp [convolutionList]
    | succ n =>
      rw [convolutionList, ih, convolutionAt]
      simp only [entry, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
      ring

set_option maxHeartbeats 0 in
def prefixBound : ℕ := 544

set_option maxHeartbeats 0 in
def checkPrefixRow (row : ℕ) : Bool :=
  (List.range 32).all fun k =>
    let n := 32*row+k
    decide (convolutionList closedForm denominatorCode n = (entry numeratorCode n : ℚ))

section
set_option maxHeartbeats 0 in
private def prefix0 : checkPrefixRow 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def prefix1 : checkPrefixRow 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def prefix2 : checkPrefixRow 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def prefix3 : checkPrefixRow 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def prefix4 : checkPrefixRow 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def prefix5 : checkPrefixRow 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def prefix6 : checkPrefixRow 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def prefix7 : checkPrefixRow 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def prefix8 : checkPrefixRow 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def prefix9 : checkPrefixRow 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def prefix10 : checkPrefixRow 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def prefix11 : checkPrefixRow 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def prefix12 : checkPrefixRow 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def prefix13 : checkPrefixRow 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def prefix14 : checkPrefixRow 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def prefix15 : checkPrefixRow 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def prefix16 : checkPrefixRow 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem closedForm_prefix_checked (n : ℕ) (bound : n < prefixBound) :
    convolutionAt denominatorCode closedForm n = (entry numeratorCode n : ℚ) := by
  have rowBound : n/32 < 17 := by unfold prefixBound at bound; omega
  have rowChecked (row : ℕ) (small : row < 17) : checkPrefixRow row = true := by
    interval_cases row
    · exact prefix0
    · exact prefix1
    · exact prefix2
    · exact prefix3
    · exact prefix4
    · exact prefix5
    · exact prefix6
    · exact prefix7
    · exact prefix8
    · exact prefix9
    · exact prefix10
    · exact prefix11
    · exact prefix12
    · exact prefix13
    · exact prefix14
    · exact prefix15
    · exact prefix16

  have pass := rowChecked (n/32) rowBound
  have member : n%32 ∈ List.range 32 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have eq := of_decide_eq_true (List.all_eq_true.mp pass (n%32) member)
  rwa [convolutionList_eq, show 32*(n/32)+n%32 = n by omega] at eq

end

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem convolution_closedForm (n : ℕ) :
    convolutionAt denominatorCode closedForm n = (entry numeratorCode n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases initial : n < prefixBound
    · exact closedForm_prefix_checked n initial
    · have lower : max denominatorCode.length numeratorCode.length + 504 ≤ n := by
        exact (show max denominatorCode.length numeratorCode.length + 504 ≤ prefixBound by decide).trans
          (Nat.le_of_not_gt initial)
      let k := n-504
      have splitN : n = k+504 := by dsimp [k]; omega
      have small : k < n := by dsimp [k]; omega
      have kd : denominatorCode.length ≤ k := by
        have h := le_max_left denominatorCode.length numeratorCode.length
        omega
      have kp : numeratorCode.length ≤ k := by
        have h := le_max_right denominatorCode.length numeratorCode.length
        omega
      have z (i : ℕ) (hi : numeratorCode.length ≤ i) : entry numeratorCode i = 0 := by
        rw [entry, List.getElem?_eq_none hi]
        rfl
      rw [splitN, convolution_closedForm_step k kd, ih k small, z k kp, z (k+504) (by omega)]

set_option maxHeartbeats 0 in
noncomputable def closedSeries : Series := PowerSeries.mk closedForm

set_option maxHeartbeats 0 in
theorem closedSeries_rational : denominator * closedSeries = numerator := by
  ext n
  rw [closedSeries, ← evaluate_denominatorPoly, ← denote_denominatorCode,
    coeff_convolutionAt, ← evaluate_numeratorPoly, ← denote_numeratorCode, coeff_denote_entry,
    convolution_closedForm]

set_option maxHeartbeats 0 in
theorem closed_form_of_rational (rational : denominator * generatingFunction = numerator)
    (n : ℕ) : (a n : ℚ) = closedForm n := by
  have d0 : constantCoeff denominator ≠ 0 := by
    simp [denominator, map_sub, map_add, map_mul, map_pow, constantCoeff_X]
  have inv := PowerSeries.mul_inv_cancel denominator d0
  have equal : generatingFunction = closedSeries := by
    calc
      generatingFunction = (denominator * generatingFunction) * denominator⁻¹ := by
        rw [mul_right_comm, inv, one_mul]
      _ = (denominator * closedSeries) * denominator⁻¹ := by rw [rational, closedSeries_rational]
      _ = closedSeries := by rw [mul_right_comm, inv, one_mul]
  simpa [generatingFunction, closedSeries, coeff_mk] using congrArg (coeff n) equal


end A299898

namespace A299898

open Coefficients OMA.S_oeis_a299898

abbrev FaceEntry := Vec × ℕ × ℕ

def entriesAtX : ℤ → List (ℤ × ℤ × ℕ × ℕ)
  | -6 => [(3, -2, 4, 7), (3, -1, 6, 7), (4, -3, 13, 7), (4, -1, 14, 7), (5, -3, 21, 7),
      (5, -2, 22, 7)]
  | -5 => [(3, -2, 4, 6), (3, -1, 6, 6), (4, -2, 21, 6)]
  | -4 => [(1, -2, 2, 7), (1, 1, 7, 7), (2, -3, 12, 7), (2, -1, 4, 5), (2, 1, 15, 7),
      (3, -2, 13, 5), (3, -1, 14, 5), (5, -3, 29, 7), (5, -2, 30, 7)]
  | -3 => [(-3, 1, 1, 7), (-3, 2, 3, 7), (-1, -1, 0, 7), (-1, 2, 5, 7), (1, -2, 2, 5),
      (1, -1, 2, 6), (1, 0, 6, 3), (1, 1, 7, 5), (2, -4, 19, 7), (2, -2, 12, 6),
      (2, -1, 4, 4), (2, 0, 14, 3), (2, 2, 23, 7), (3, -2, 21, 3), (3, -1, 22, 3),
      (4, -6, 27, 7), (4, -2, 29, 5), (4, 2, 31, 7), (5, -6, 42, 7), (5, -4, 44, 7),
      (5, -1, 46, 7), (5, 1, 47, 7)]
  | -2 => [(-4, 1, 9, 7), (-4, 3, 10, 7), (-3, 1, 1, 3), (-3, 2, 3, 3), (-2, -1, 8, 7),
      (-2, 1, 1, 5), (-2, 3, 11, 7), (-1, -1, 0, 3), (-1, 0, 0, 5), (-1, 1, 3, 6),
      (-1, 2, 5, 3), (0, -1, 0, 6), (0, 1, 5, 6), (1, -4, 33, 7), (1, -3, 19, 3),
      (1, -2, 12, 3), (1, -1, 2, 4), (1, 0, 6, 2), (1, 1, 15, 3), (1, 2, 23, 3),
      (1, 3, 35, 7), (2, -3, 19, 5), (2, -1, 21, 2), (2, 1, 23, 5), (3, -6, 40, 7),
      (3, -5, 27, 3), (3, -4, 27, 5), (3, -3, 42, 6), (3, -2, 29, 3), (3, -1, 30, 3),
      (3, 0, 46, 5), (3, 1, 31, 5), (3, 2, 31, 3), (3, 3, 45, 7), (4, -5, 42, 3),
      (4, -3, 44, 3), (4, -1, 46, 3), (4, 1, 47, 3), (5, -6, 55, 7), (5, -4, 57, 7),
      (5, -1, 59, 7), (5, 1, 60, 7)]
  | -1 => [(-5, 2, 17, 7), (-5, 3, 18, 7), (-4, 2, 17, 6), (-3, 1, 9, 3), (-3, 2, 10, 3),
      (-2, -2, 16, 7), (-2, 0, 8, 3), (-2, 1, 1, 1), (-2, 2, 10, 5), (-2, 4, 20, 7),
      (-1, -3, 32, 7), (-1, -2, 16, 5), (-1, -1, 8, 5), (-1, 0, 0, 1), (-1, 1, 3, 2),
      (-1, 2, 11, 5), (-1, 3, 20, 5), (-1, 4, 34, 7), (0, -2, 32, 5), (0, -1, 0, 2),
      (0, 0, 0, 4), (0, 1, 5, 2), (0, 2, 34, 5), (1, -3, 33, 3), (1, -2, 19, 1),
      (1, -1, 12, 2), (1, 0, 14, 1), (1, 1, 23, 1), (1, 2, 35, 3), (2, -4, 40, 3),
      (2, -3, 27, 1), (2, -2, 42, 2), (2, -1, 29, 1), (2, 0, 46, 1), (2, 1, 31, 1),
      (2, 2, 45, 3), (3, -6, 52, 7), (3, -5, 52, 5), (3, -4, 55, 3), (3, -3, 55, 5),
      (3, -2, 57, 5), (3, -1, 59, 5), (3, 0, 59, 3), (3, 1, 60, 3), (3, 2, 58, 5),
      (3, 3, 58, 7), (4, -6, 68, 7), (4, -2, 71, 5), (4, 2, 73, 7), (5, -3, 71, 7),
      (5, -2, 72, 7)]
  | 0 => [(-3, 1, 17, 3), (-3, 2, 18, 3), (-2, -1, 16, 3), (-2, 1, 17, 2), (-2, 3, 20, 3),
      (-1, -2, 32, 3), (-1, -1, 16, 1), (-1, 0, 8, 1), (-1, 1, 10, 1), (-1, 2, 20, 1),
      (-1, 3, 34, 3), (0, -1, 32, 1), (0, 0, 0, 0), (0, 1, 34, 1), (1, -3, 52, 3),
      (1, -2, 52, 1), (1, -1, 55, 1), (1, 0, 59, 1), (1, 1, 58, 1), (1, 2, 58, 3),
      (2, -3, 68, 3), (2, -1, 71, 1), (2, 1, 73, 3), (3, -2, 71, 3), (3, -1, 72, 3)]
  | 1 => [(-5, 2, 25, 7), (-5, 3, 26, 7), (-4, -2, 24, 7), (-4, 2, 25, 5), (-4, 6, 28, 7),
      (-3, -3, 38, 7), (-3, -2, 24, 3), (-3, -1, 24, 5), (-3, 0, 36, 5), (-3, 1, 25, 3),
      (-3, 2, 26, 3), (-3, 3, 39, 6), (-3, 4, 28, 5), (-3, 5, 28, 3), (-3, 6, 43, 7),
      (-2, -2, 38, 3), (-2, -1, 24, 1), (-2, 0, 36, 1), (-2, 1, 25, 1), (-2, 2, 39, 2),
      (-2, 3, 28, 1), (-2, 4, 43, 3), (-1, -2, 50, 5), (-1, -1, 50, 1), (-1, 0, 48, 1),
      (-1, 1, 51, 1), (-1, 2, 56, 1), (-1, 3, 56, 5), (0, -2, 61, 5), (0, -1, 61, 1),
      (0, 0, 90, 2), (0, 1, 63, 1), (0, 2, 63, 5), (1, -4, 62, 7), (1, -3, 62, 3),
      (1, -2, 77, 3), (1, -1, 86, 2), (1, 0, 88, 1), (1, 1, 81, 3), (1, 2, 64, 3),
      (1, 3, 64, 7), (2, -4, 77, 7), (2, -2, 86, 6), (2, -1, 79, 1), (2, 0, 88, 5),
      (2, 2, 81, 7), (3, -2, 79, 5), (3, -1, 80, 5), (4, -2, 79, 3), (5, -3, 79, 7),
      (5, -2, 80, 7)]
  | 2 => [(-5, -1, 36, 7), (-5, 1, 37, 7), (-5, 4, 39, 7), (-5, 6, 41, 7), (-4, -1, 36, 3),
      (-4, 1, 37, 3), (-4, 3, 39, 3), (-4, 5, 41, 3), (-3, -3, 50, 7), (-3, -2, 50, 3),
      (-3, -1, 48, 5), (-3, 0, 48, 3), (-3, 1, 49, 3), (-3, 2, 51, 3), (-3, 3, 51, 5),
      (-3, 4, 53, 2), (-3, 5, 56, 3), (-3, 6, 56, 7), (-2, -1, 65, 3), (-2, 1, 66, 1),
      (-2, 3, 70, 5), (-1, -3, 61, 7), (-1, -2, 61, 3), (-1, -1, 74, 3), (-1, 0, 82, 1),
      (-1, 1, 84, 2), (-1, 2, 78, 3), (-1, 3, 63, 3), (-1, 4, 63, 7), (0, -1, 90, 6),
      (0, 1, 95, 6), (1, -2, 86, 3), (1, -1, 92, 5), (1, 0, 96, 3), (1, 1, 89, 3),
      (2, -3, 86, 7), (2, -1, 94, 5), (2, 1, 89, 7), (3, -2, 87, 3), (3, -1, 88, 3),
      (4, -3, 87, 7), (4, -1, 88, 7)]
  | 3 => [(-5, -1, 48, 7), (-5, 1, 49, 7), (-5, 4, 51, 7), (-5, 6, 53, 6), (-5, 7, 53, 3),
      (-4, -2, 65, 7), (-4, 2, 66, 5), (-4, 5, 54, 3), (-4, 6, 69, 6), (-3, 1, 66, 3),
      (-3, 2, 67, 3), (-2, -2, 74, 7), (-2, 0, 82, 3), (-2, 1, 75, 1), (-2, 2, 84, 6),
      (-2, 4, 78, 7), (-1, -1, 82, 5), (-1, 0, 90, 3), (-1, 1, 93, 6), (-1, 2, 85, 5),
      (1, -2, 92, 7), (1, 1, 97, 7), (3, -2, 94, 7), (3, -1, 96, 7)]
  | 4 => [(-7, 9, 53, 7), (-6, 7, 54, 7), (-6, 9, 69, 7), (-5, 2, 66, 7), (-5, 3, 67, 7),
      (-5, 7, 70, 7), (-3, 1, 75, 5), (-3, 2, 76, 5), (-2, -1, 82, 7), (-2, 1, 91, 5),
      (-2, 3, 85, 7), (-1, -1, 90, 7), (-1, 2, 95, 7)]
  | 5 => [(-4, 2, 75, 3), (-3, 1, 83, 3), (-3, 2, 84, 3)]
  | 6 => [(-5, 2, 75, 7), (-5, 3, 76, 7), (-4, 1, 83, 7), (-4, 3, 84, 7), (-3, 1, 91, 7),
      (-3, 2, 93, 7)]
  | _ => []

def entries : List FaceEntry :=
  (List.range 13).flatMap fun (i : ℕ) =>
    let x := (i : ℤ)-6
    (entriesAtX x).map fun (y, z, c, m) => (⟨x, y, z⟩, c, m)

def decodeEntry (entry : FaceEntry) : Option FaceChart := do
  let c ← cones[entry.2.1]?
  let m ← supportMasks[entry.2.2]?
  pure (c, m)

def goodEntry (entry : FaceEntry) : Bool :=
  match decodeEntry entry with
  | none => false
  | some chart => decide (chartRepresentative chart = entry.1)

def representativeListed (z : Vec) : Bool :=
  decide (-6 ≤ z.x ∧ z.x ≤ 6) &&
    (entriesAtX z.x).any fun (y, w, _, _) => decide (z.y = y ∧ z.z = w)

set_option maxHeartbeats 0 in
def all_entries_valid : entries.all goodEntry = true := by decide +kernel

set_option maxHeartbeats 0 in
def all_reps_listed :
    charts.all (fun c => representativeListed (chartRepresentative c)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
def entries_nodup : (entries.map Prod.fst).Nodup := by decide +kernel

theorem decodeEntry_mem (e : FaceEntry) (h : decodeEntry e = some (c, mask)) :
    c ∈ cones ∧ mask ∈ supportMasks := by
  unfold decodeEntry at h
  cases a : cones[e.2.1]? <;> cases b : supportMasks[e.2.2]? <;> simp [a, b] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨List.mem_of_getElem? a, List.mem_of_getElem? b⟩

theorem decoded_rep {e : FaceEntry} {chart : FaceChart} (mem : e ∈ entries)
    (dec : decodeEntry e = some chart) : chartRepresentative chart = e.1 := by
  have ok := List.all_eq_true.mp all_entries_valid _ mem
  simpa [goodEntry, dec] using ok

theorem from_listed (z : Vec) (h : representativeListed z = true) :
    ∃ e ∈ entries, e.1 = z := by
  obtain ⟨bound, found⟩ := Bool.and_eq_true_iff.mp h
  have inRange : -6 ≤ z.x ∧ z.x ≤ 6 := of_decide_eq_true bound
  obtain ⟨⟨y, w, c, m⟩, member, equal⟩ := List.any_eq_true.mp found
  have matching : z.y = y ∧ z.z = w := of_decide_eq_true equal
  let i := (z.x+6).toNat
  have exactX : (i : ℤ)-6 = z.x := by
    have h := Int.toNat_of_nonneg (show 0 ≤ z.x+6 by omega)
    omega
  have small : i < 13 := by omega
  refine ⟨(⟨z.x,y,w⟩, c, m), List.mem_flatMap.mpr ?_, ?_⟩
  · refine ⟨i, List.mem_range.mpr small, ?_⟩
    exact List.mem_map.mpr ⟨(y,w,c,m), by rwa [exactX], by simp [exactX]⟩
  · exact vec_eq_of_fields rfl matching.1.symm matching.2.symm

def selectedCharts : List FaceChart := entries.filterMap decodeEntry

theorem selected_valid {chart : FaceChart} (mem : chart ∈ selectedCharts) :
    chart.1 ∈ cones ∧ chart.2 ∈ supportMasks := by
  obtain ⟨e, _, dec⟩ := List.mem_filterMap.mp mem
  rcases chart with ⟨c, mask⟩
  exact decodeEntry_mem e dec

theorem selected_cover (pairs : PairsChecked) (f : Finset Ray) :
    f ∈ (selectedCharts.map chartFace).toFinset ↔ f ∈ openFaces := by
  constructor
  · intro h
    obtain ⟨chart, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact coneFace_listed _ (selected_valid mem).1 _
  · intro h
    obtain ⟨chart, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    have listed := List.all_eq_true.mp all_reps_listed chart mem
    obtain ⟨entry, inEntries, rep⟩ := from_listed _ listed
    cases decoded : decodeEntry entry with
    | none =>
      have ok := List.all_eq_true.mp all_entries_valid _ inEntries
      simp [goodEntry, decoded] at ok
    | some picked =>
      have chosen : picked ∈ selectedCharts := List.mem_filterMap.mpr ⟨entry, inEntries, decoded⟩
      have same := (decoded_rep inEntries decoded).trans rep
      have chartValid : chart.1 ∈ cones := by
        obtain ⟨c, hc, member⟩ := List.mem_flatMap.mp mem
        obtain ⟨m, _, rfl⟩ := List.mem_map.mp member
        exact hc
      have face := (representative_identifies_face pairs picked (selected_valid chosen).1).symm.trans
        ((congrArg faceAt same).trans (representative_identifies_face pairs chart chartValid))
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨picked, chosen, face⟩)

theorem selected_nodup : (selectedCharts.map chartFace).Nodup := by
  change List.Pairwise (· ≠ ·) (selectedCharts.map chartFace)
  rw [List.pairwise_map, selectedCharts, List.pairwise_filterMap]
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp entries_nodup)
  intro e e' mem mem' distinct a da b db faceEq
  have aMem : a.1 ∈ cones := (selected_valid (List.mem_filterMap.mpr ⟨e, mem, da⟩)).1
  have bMem : b.1 ∈ cones := (selected_valid (List.mem_filterMap.mpr ⟨e', mem', db⟩)).1
  apply distinct
  exact (decoded_rep mem da).symm.trans
    ((same_face_representative a b aMem bMem faceEq).trans (decoded_rep mem' db))

theorem evaluate_chart_matches (pairs : PairsChecked) (u : ℕ) (c : FaceChart)
    (mem : c ∈ selectedCharts) :
    evaluate (clearedChart u c.1 c.2) = evaluate (clearedFace u (chartFace c)) := by
  have valid := (selected_valid mem).1
  rw [← clear_chart u c.1 valid c.2, ← clear_face]
  congr 1
  ext n
  exact (coeff_chartContribution pairs u n c.1 valid c.2).trans
    (coeff_faceContribution pairs u n (chartFace c) (coneFace_listed _ valid _)).symm

def compactCode : Code := sumCodes (selectedCharts.map polynomialForChart)

theorem evaluated_compactCode (pairs : PairsChecked) :
    evaluate (denote compactCode) = evaluate clearedSum := by
  rw [compactCode, denote_sumCodes, List.map_map]
  have foldEq :
      (selectedCharts.map (evaluate ∘ denote ∘ polynomialForChart)).sum =
        (selectedCharts.map (fun c => ∑ u ∈ quotientIndices,
          evaluate (clearedFace u (chartFace c)))).sum := by
    congr 1
    apply List.map_congr_left
    intro c h
    simp only [Function.comp_apply, denote_polynomialForChart, map_sum]
    exact Finset.sum_congr rfl (fun u _ => evaluate_chart_matches pairs u c h)
  rw [map_list_sum, List.map_map]
  change (selectedCharts.map (evaluate ∘ denote ∘ polynomialForChart)).sum = _
  rw [foldEq]
  have faces : (selectedCharts.map chartFace).toFinset = openFaces :=
    Finset.ext (selected_cover pairs)
  calc
    _ = ((selectedCharts.map chartFace).map (fun f =>
      ∑ u ∈ quotientIndices, evaluate (clearedFace u f))).sum := by
      simp only [List.map_map, Function.comp_def]
    _ = _ := by
      rw [← List.sum_toFinset _ selected_nodup, faces, clearedSum, map_sum]
      simp only [map_sum]
      rw [Finset.sum_comm]

def compactCrossMultiplication : Bool :=
  truncateZeros (multiply denominatorCode compactCode) ==
    truncateZeros (multiply numeratorCode (factors commonPeriods))

theorem compact_cross_sound (pairs : PairsChecked) (checked : compactCrossMultiplication = true) :
    denominator * faceSum = numerator := by
  apply rational_of_cleared_polynomial (denote compactCode)
  · rw [evaluated_compactCode pairs]
    exact clear_faceSum
  · have equal := congrArg denote (beq_iff_eq.mp checked)
    simpa only [denote_truncateZeros, denote_multiply, denote_numeratorCode, denote_denominatorCode,
      denote_factors] using equal


end A299898

namespace A299898

open OMA.S_oeis_a299898 Polynomial Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def recurrenceWeight {R : Type*} [Ring R] (k : ℕ) (x : R) : R :=
  let (c3, c2, c1) := recurrenceCoefficients[k]?.getD (0, 0, 0)
  c3*x^3 + c2*x^2 + c1*x

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def closedRecurrence (n : ℕ) : ℚ :=
  ∑ k ∈ range recurrenceCoefficients.length, recurrenceWeight k (n : ℚ) * closedForm (n+k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def progression (r : ℕ) : ℚ[X] := C (r : ℚ) + C 504 * X

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def progressionForm (r : ℕ) : ℚ[X] :=
  C (11/7) * progression r ^ 2 - C (13/63) * progression r + C (31/42 + periodicPart r)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def progressionRecurrence (r : ℕ) : ℚ[X] :=
  ∑ k ∈ range recurrenceCoefficients.length,
    recurrenceWeight k (progression r) * progressionForm (r+k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem progression_degree (r : ℕ) : (progression r).natDegree ≤ 1 := by
  unfold progression
  exact (natDegree_add_le _ _).trans (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem progressionForm_degree (r : ℕ) : (progressionForm r).natDegree ≤ 2 := by
  have d := progression_degree r
  have square : ((progression r)^2).natDegree ≤ 2 :=
    natDegree_pow_le.trans (by omega)
  unfold progressionForm
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by simpa using square)
    · exact natDegree_mul_le.trans (by simpa using d.trans (show 1 ≤ 2 by decide))
  · simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem recurrenceWeight_degree (k r : ℕ) : (recurrenceWeight k (progression r)).natDegree ≤ 3 := by
  have d := progression_degree r
  unfold recurrenceWeight
  split
  rename_i a b c _
  have bound (m : ℕ) (hm : m ≤ 3) : ((progression r)^m).natDegree ≤ 3 :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left _ d).trans (by simpa))
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by simpa using bound 3 (by decide))
    · exact natDegree_mul_le.trans (by simpa using bound 2 (by decide))
  · exact natDegree_mul_le.trans (by simpa using d.trans (show 1 ≤ 3 by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem progressionRecurrence_degree (r : ℕ) : (progressionRecurrence r).natDegree ≤ 5 := by
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact natDegree_mul_le_of_le (recurrenceWeight_degree k r) (progressionForm_degree (r+k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem eval_progression (r t : ℕ) : (progression r).eval (t : ℚ) = ((r+504*t : ℕ) : ℚ) := by
  simp [progression]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem eval_progressionForm (r t : ℕ) (pos : 0 < r) :
    (progressionForm r).eval (t : ℚ) = closedForm (r+504*t) := by
  rw [closedForm_parts, periodicPart_add_periods, if_neg (by omega : r+504*t ≠ 0)]
  simp [progressionForm, eval_progression, quadraticPart]
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem eval_progressionRecurrence (r t : ℕ) (pos : 0 < r) :
    (progressionRecurrence r).eval (t : ℚ) = closedRecurrence (r+504*t) := by
  unfold progressionRecurrence closedRecurrence
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro k _
  rw [eval_mul, eval_progressionForm _ _ (by omega), show r+k+504*t = r+504*t+k by omega]
  congr 1
  unfold recurrenceWeight
  split
  simp [eval_progression]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem recurrence_of_closedRecurrence (closed : ∀ n, (a n : ℚ) = closedForm n)
    (zero : ∀ n, closedRecurrence n = 0) (n : ℕ) : recurrenceSum n = 0 := by
  have eq : (recurrenceSum n : ℚ) = closedRecurrence n := by
    unfold recurrenceSum closedRecurrence
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro k _
    unfold recurrenceWeight
    split
    simp_all [Int.cast_natCast]
  exact Int.cast_eq_zero.mp (eq.trans (zero n))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def scaledRemainder (n modulus : ℕ) : ℤ := (n % modulus : ℕ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def scaledForm (n : ℕ) : ℤ :=
  let r7 := scaledRemainder (3*n^2+3*n+1) 7 + scaledRemainder n 7 + scaledRemainder (n+1) 7
    - scaledRemainder (n+2) 7 - scaledRemainder (n+4) 7
  let r8 := 4 * scaledRemainder (n+5) 8 + 3 * scaledRemainder (n+4) 8
    - 4 * scaledRemainder (n+7) 8 - 3 * scaledRemainder n 8
  let r9 := scaledRemainder (7*n+4) 9 + 2 * scaledRemainder n 9 + scaledRemainder (n+1) 9
    + scaledRemainder (n+2) 9 - scaledRemainder (n+3) 9 - 2 * scaledRemainder (n+4) 9
    - 2 * scaledRemainder (n+5) 9 + scaledRemainder (n+8) 9
  792 * (n : ℤ)^2 - 104*n + 372 + 72*r7 + 504*scaledRemainder (n^2+n+2) 4
    + 63*r8 + 56*r9 - (if n = 0 then 504 else 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem scaledForm_cast (n : ℕ) : (scaledForm n : ℚ) = 504 * closedForm n := by
  unfold scaledForm scaledRemainder closedForm remQ
  split <;> simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_zero] <;> ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def scaledRecurrence (n : ℕ) : ℤ :=
  ∑ k ∈ range recurrenceCoefficients.length, recurrenceWeight k (n : ℤ) * scaledForm (n+k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem scaledRecurrence_cast (n : ℕ) :
    (scaledRecurrence n : ℚ) = 504 * closedRecurrence n := by
  unfold scaledRecurrence closedRecurrence
  rw [Int.cast_sum, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [Int.cast_mul, scaledForm_cast]
  unfold recurrenceWeight
  split
  push_cast
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem closedRecurrence_of_scaled_zero (n : ℕ) (h : scaledRecurrence n = 0) :
    closedRecurrence n = 0 := by
  have eq := scaledRecurrence_cast n
  rw [h, Int.cast_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def checkRecurrenceRow (row : ℕ) : Bool :=
  (List.range 12).all fun offset =>
    (List.range 6).all fun t => decide (scaledRecurrence (12*row+offset+1+504*t) = 0)

section

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow0 : checkRecurrenceRow 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow1 : checkRecurrenceRow 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow2 : checkRecurrenceRow 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow3 : checkRecurrenceRow 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow4 : checkRecurrenceRow 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow5 : checkRecurrenceRow 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow6 : checkRecurrenceRow 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow7 : checkRecurrenceRow 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow8 : checkRecurrenceRow 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow9 : checkRecurrenceRow 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow10 : checkRecurrenceRow 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow11 : checkRecurrenceRow 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow12 : checkRecurrenceRow 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow13 : checkRecurrenceRow 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow14 : checkRecurrenceRow 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow15 : checkRecurrenceRow 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow16 : checkRecurrenceRow 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow17 : checkRecurrenceRow 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow18 : checkRecurrenceRow 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow19 : checkRecurrenceRow 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow20 : checkRecurrenceRow 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow21 : checkRecurrenceRow 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow22 : checkRecurrenceRow 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow23 : checkRecurrenceRow 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow24 : checkRecurrenceRow 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow25 : checkRecurrenceRow 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow26 : checkRecurrenceRow 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow27 : checkRecurrenceRow 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow28 : checkRecurrenceRow 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow29 : checkRecurrenceRow 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow30 : checkRecurrenceRow 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow31 : checkRecurrenceRow 31 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow32 : checkRecurrenceRow 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow33 : checkRecurrenceRow 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow34 : checkRecurrenceRow 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow35 : checkRecurrenceRow 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow36 : checkRecurrenceRow 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow37 : checkRecurrenceRow 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow38 : checkRecurrenceRow 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow39 : checkRecurrenceRow 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow40 : checkRecurrenceRow 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private def recurrenceRow41 : checkRecurrenceRow 41 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem closedRecurrence_samples (r t : ℕ) (pos : 0 < r) (bound : r ≤ 504) (sample : t < 6) :
    closedRecurrence (r+504*t) = 0 := by
  have checked (row : ℕ) (small : row < 42) : checkRecurrenceRow row = true := by
    interval_cases row
    · exact recurrenceRow0
    · exact recurrenceRow1
    · exact recurrenceRow2
    · exact recurrenceRow3
    · exact recurrenceRow4
    · exact recurrenceRow5
    · exact recurrenceRow6
    · exact recurrenceRow7
    · exact recurrenceRow8
    · exact recurrenceRow9
    · exact recurrenceRow10
    · exact recurrenceRow11
    · exact recurrenceRow12
    · exact recurrenceRow13
    · exact recurrenceRow14
    · exact recurrenceRow15
    · exact recurrenceRow16
    · exact recurrenceRow17
    · exact recurrenceRow18
    · exact recurrenceRow19
    · exact recurrenceRow20
    · exact recurrenceRow21
    · exact recurrenceRow22
    · exact recurrenceRow23
    · exact recurrenceRow24
    · exact recurrenceRow25
    · exact recurrenceRow26
    · exact recurrenceRow27
    · exact recurrenceRow28
    · exact recurrenceRow29
    · exact recurrenceRow30
    · exact recurrenceRow31
    · exact recurrenceRow32
    · exact recurrenceRow33
    · exact recurrenceRow34
    · exact recurrenceRow35
    · exact recurrenceRow36
    · exact recurrenceRow37
    · exact recurrenceRow38
    · exact recurrenceRow39
    · exact recurrenceRow40
    · exact recurrenceRow41

  let row := (r-1)/12
  let offset := (r-1)%12
  have rowBound : row < 42 := by dsimp [row]; omega
  have offsetBound : offset ∈ List.range 12 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have tBound : t ∈ List.range 6 := List.mem_range.mpr sample
  have each := List.all_eq_true.mp (checked row rowBound) offset offsetBound
  have eq := of_decide_eq_true (List.all_eq_true.mp each t tBound)
  apply closedRecurrence_of_scaled_zero
  rwa [show 12*row+offset+1 = r by dsimp [row, offset]; omega] at eq

end

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem closedRecurrence_zero (n : ℕ) : closedRecurrence n = 0 := by
  by_cases atZero : n = 0
  · subst n
    unfold closedRecurrence
    apply sum_eq_zero
    intro k _
    unfold recurrenceWeight
    split
    simp
  let r := (n-1)%504+1
  let t := (n-1)/504
  have pos : 0 < r := by dsimp [r]; omega
  have bound : r ≤ 504 := by dsimp [r]; omega
  have form : n = r+504*t := by dsimp [r, t]; omega
  have polyZero : progressionRecurrence r = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun i : Fin 6 => (i.val : ℚ))
    · intro i j eq
      exact Fin.ext (Nat.cast_injective eq)
    · intro i
      rw [eval_progressionRecurrence _ _ pos]
      exact closedRecurrence_samples r i pos bound i.isLt
    · simpa using (progressionRecurrence_degree r).trans_lt (show 5 < 6 by decide)
  rw [form, ← eval_progressionRecurrence _ _ pos, polyZero, eval_zero]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem recurrence_of_rational (rational : denominator * generatingFunction = numerator)
    (n : ℕ) : recurrenceSum n = 0 :=
  recurrence_of_closedRecurrence (closed_form_of_rational rational) closedRecurrence_zero n


end A299898

namespace A299898

open Coefficients OMA.S_oeis_a299898

def partialCode (cs : List FaceChart) : Code :=
  truncateZeros (sumCodes (cs.map polynomialForChart))

theorem denote_partialCode (cs : List FaceChart) :
    denote (partialCode cs) = (cs.map (denote ∘ polynomialForChart)).sum := by
  rw [partialCode, denote_truncateZeros, denote_sumCodes, List.map_map]

theorem denote_parts (cs : List FaceChart) (n : ℕ) :
    denote (partialCode cs) = denote (partialCode (cs.take n)) +
      denote (partialCode (cs.drop n)) := by
  simp only [denote_partialCode, ← List.sum_append, ← List.map_append, List.take_append_drop]

def chunkCode (i : ℕ) : Code := partialCode ((selectedCharts.drop (8*i)).take 8)

theorem checked_chunks (count : ℕ) (expected : ℕ → Code)
    (bound : selectedCharts.length ≤ 8*count)
    (values : ∀ i < count, chunkCode i = expected i) :
    denote compactCode = denote (sumCodes ((List.range count).map expected)) := by
  have iterate (start remain : ℕ)
      (limit : selectedCharts.length ≤ 8*(start+remain))
      (check : ∀ j < remain, chunkCode (start+j) = expected (start+j)) :
      denote (partialCode (selectedCharts.drop (8*start))) =
        denote (sumCodes ((List.range remain).map (fun j => expected (start+j)))) := by
    induction remain generalizing start with
    | zero =>
      have out : selectedCharts.length ≤ 8*start := by simpa using limit
      simp [List.drop_eq_nil_of_le out, partialCode, sumCodes, truncateZeros, denote]
    | succ remain ih =>
      rw [denote_parts _ 8, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, sumCodes, denote_add]
      have first := check 0 (by omega)
      simp only [Nat.add_zero] at first
      rw [show partialCode ((selectedCharts.drop (8*start)).take 8) = expected start from first]
      rw [List.drop_drop, show 8*start+8 = 8*(start+1) by omega]
      have newLimit : selectedCharts.length ≤ 8*(start+1+remain) := by omega
      have tail : ∀ j < remain, chunkCode (start+1+j) = expected (start+1+j) := by
        intro j hj
        have h := check (j+1) (by omega)
        simpa only [Nat.add_assoc, Nat.add_comm 1 j] using h
      rw [ih (start+1) newLimit tail]
      simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
  have all := iterate 0 count (by simpa using bound) (by simpa using values)
  simpa [partialCode, compactCode] using all


end A299898

namespace A299898


set_option maxHeartbeats 0 in
private def row0 :
    (cones.all fun b => checkGroupedPair (cones[0]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row1 :
    (cones.all fun b => checkGroupedPair (cones[1]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row2 :
    (cones.all fun b => checkGroupedPair (cones[2]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row3 :
    (cones.all fun b => checkGroupedPair (cones[3]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row4 :
    (cones.all fun b => checkGroupedPair (cones[4]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row5 :
    (cones.all fun b => checkGroupedPair (cones[5]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row6 :
    (cones.all fun b => checkGroupedPair (cones[6]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row7 :
    (cones.all fun b => checkGroupedPair (cones[7]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row8 :
    (cones.all fun b => checkGroupedPair (cones[8]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row9 :
    (cones.all fun b => checkGroupedPair (cones[9]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row10 :
    (cones.all fun b => checkGroupedPair (cones[10]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row11 :
    (cones.all fun b => checkGroupedPair (cones[11]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row12 :
    (cones.all fun b => checkGroupedPair (cones[12]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row13 :
    (cones.all fun b => checkGroupedPair (cones[13]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row14 :
    (cones.all fun b => checkGroupedPair (cones[14]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row15 :
    (cones.all fun b => checkGroupedPair (cones[15]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row16 :
    (cones.all fun b => checkGroupedPair (cones[16]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row17 :
    (cones.all fun b => checkGroupedPair (cones[17]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row18 :
    (cones.all fun b => checkGroupedPair (cones[18]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row19 :
    (cones.all fun b => checkGroupedPair (cones[19]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row20 :
    (cones.all fun b => checkGroupedPair (cones[20]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row21 :
    (cones.all fun b => checkGroupedPair (cones[21]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row22 :
    (cones.all fun b => checkGroupedPair (cones[22]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row23 :
    (cones.all fun b => checkGroupedPair (cones[23]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row24 :
    (cones.all fun b => checkGroupedPair (cones[24]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row25 :
    (cones.all fun b => checkGroupedPair (cones[25]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row26 :
    (cones.all fun b => checkGroupedPair (cones[26]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row27 :
    (cones.all fun b => checkGroupedPair (cones[27]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row28 :
    (cones.all fun b => checkGroupedPair (cones[28]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row29 :
    (cones.all fun b => checkGroupedPair (cones[29]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row30 :
    (cones.all fun b => checkGroupedPair (cones[30]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row31 :
    (cones.all fun b => checkGroupedPair (cones[31]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row32 :
    (cones.all fun b => checkGroupedPair (cones[32]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row33 :
    (cones.all fun b => checkGroupedPair (cones[33]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row34 :
    (cones.all fun b => checkGroupedPair (cones[34]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row35 :
    (cones.all fun b => checkGroupedPair (cones[35]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row36 :
    (cones.all fun b => checkGroupedPair (cones[36]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row37 :
    (cones.all fun b => checkGroupedPair (cones[37]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row38 :
    (cones.all fun b => checkGroupedPair (cones[38]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row39 :
    (cones.all fun b => checkGroupedPair (cones[39]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row40 :
    (cones.all fun b => checkGroupedPair (cones[40]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row41 :
    (cones.all fun b => checkGroupedPair (cones[41]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row42 :
    (cones.all fun b => checkGroupedPair (cones[42]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row43 :
    (cones.all fun b => checkGroupedPair (cones[43]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row44 :
    (cones.all fun b => checkGroupedPair (cones[44]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row45 :
    (cones.all fun b => checkGroupedPair (cones[45]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row46 :
    (cones.all fun b => checkGroupedPair (cones[46]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row47 :
    (cones.all fun b => checkGroupedPair (cones[47]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row48 :
    (cones.all fun b => checkGroupedPair (cones[48]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row49 :
    (cones.all fun b => checkGroupedPair (cones[49]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row50 :
    (cones.all fun b => checkGroupedPair (cones[50]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row51 :
    (cones.all fun b => checkGroupedPair (cones[51]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row52 :
    (cones.all fun b => checkGroupedPair (cones[52]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row53 :
    (cones.all fun b => checkGroupedPair (cones[53]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row54 :
    (cones.all fun b => checkGroupedPair (cones[54]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row55 :
    (cones.all fun b => checkGroupedPair (cones[55]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row56 :
    (cones.all fun b => checkGroupedPair (cones[56]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row57 :
    (cones.all fun b => checkGroupedPair (cones[57]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row58 :
    (cones.all fun b => checkGroupedPair (cones[58]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row59 :
    (cones.all fun b => checkGroupedPair (cones[59]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row60 :
    (cones.all fun b => checkGroupedPair (cones[60]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row61 :
    (cones.all fun b => checkGroupedPair (cones[61]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row62 :
    (cones.all fun b => checkGroupedPair (cones[62]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row63 :
    (cones.all fun b => checkGroupedPair (cones[63]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row64 :
    (cones.all fun b => checkGroupedPair (cones[64]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row65 :
    (cones.all fun b => checkGroupedPair (cones[65]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row66 :
    (cones.all fun b => checkGroupedPair (cones[66]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row67 :
    (cones.all fun b => checkGroupedPair (cones[67]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row68 :
    (cones.all fun b => checkGroupedPair (cones[68]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row69 :
    (cones.all fun b => checkGroupedPair (cones[69]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row70 :
    (cones.all fun b => checkGroupedPair (cones[70]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row71 :
    (cones.all fun b => checkGroupedPair (cones[71]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row72 :
    (cones.all fun b => checkGroupedPair (cones[72]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row73 :
    (cones.all fun b => checkGroupedPair (cones[73]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row74 :
    (cones.all fun b => checkGroupedPair (cones[74]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row75 :
    (cones.all fun b => checkGroupedPair (cones[75]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row76 :
    (cones.all fun b => checkGroupedPair (cones[76]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row77 :
    (cones.all fun b => checkGroupedPair (cones[77]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row78 :
    (cones.all fun b => checkGroupedPair (cones[78]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row79 :
    (cones.all fun b => checkGroupedPair (cones[79]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row80 :
    (cones.all fun b => checkGroupedPair (cones[80]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row81 :
    (cones.all fun b => checkGroupedPair (cones[81]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row82 :
    (cones.all fun b => checkGroupedPair (cones[82]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row83 :
    (cones.all fun b => checkGroupedPair (cones[83]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row84 :
    (cones.all fun b => checkGroupedPair (cones[84]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row85 :
    (cones.all fun b => checkGroupedPair (cones[85]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row86 :
    (cones.all fun b => checkGroupedPair (cones[86]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row87 :
    (cones.all fun b => checkGroupedPair (cones[87]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row88 :
    (cones.all fun b => checkGroupedPair (cones[88]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row89 :
    (cones.all fun b => checkGroupedPair (cones[89]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row90 :
    (cones.all fun b => checkGroupedPair (cones[90]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row91 :
    (cones.all fun b => checkGroupedPair (cones[91]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row92 :
    (cones.all fun b => checkGroupedPair (cones[92]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row93 :
    (cones.all fun b => checkGroupedPair (cones[93]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row94 :
    (cones.all fun b => checkGroupedPair (cones[94]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row95 :
    (cones.all fun b => checkGroupedPair (cones[95]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row96 :
    (cones.all fun b => checkGroupedPair (cones[96]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def row97 :
    (cones.all fun b => checkGroupedPair (cones[97]'(by decide)) b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem coneCount : cones.length = 98 := rfl

set_option maxHeartbeats 0 in
private theorem byIndex (i : Fin 98) :
    (cones.all fun b => checkGroupedPair (cones[i.val]'(by simpa only [coneCount] using i.isLt)) b) = true := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92
  · exact row93
  · exact row94
  · exact row95
  · exact row96
  · exact row97

set_option maxHeartbeats 0 in
theorem all_grouped_pairs (a b : Cone) (ha : a ∈ cones) (hb : b ∈ cones) :
    checkGroupedPair a b = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  exact List.all_eq_true.mp (byIndex ⟨i, by simpa only [coneCount] using hi⟩) b hb


end A299898

namespace A299898


set_option maxHeartbeats 0 in
private def p0_0 :
    checkPlaneList (-18) (((cellsAtX (-18)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p0 : checkPlaneList (-18) (cellsAtX (-18)) = true := by
  apply all_of_chunks _ _ 1
  · decide +kernel
  · intro i
    fin_cases i
    · exact p0_0

set_option maxHeartbeats 0 in
private def p1_0 :
    checkPlaneList (-17) (((cellsAtX (-17)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p1 : checkPlaneList (-17) (cellsAtX (-17)) = true := by
  apply all_of_chunks _ _ 1
  · decide +kernel
  · intro i
    fin_cases i
    · exact p1_0

set_option maxHeartbeats 0 in
private def p2_0 :
    checkPlaneList (-16) (((cellsAtX (-16)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p2 : checkPlaneList (-16) (cellsAtX (-16)) = true := by
  apply all_of_chunks _ _ 1
  · decide +kernel
  · intro i
    fin_cases i
    · exact p2_0

set_option maxHeartbeats 0 in
private def p3_0 :
    checkPlaneList (-15) (((cellsAtX (-15)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p3 : checkPlaneList (-15) (cellsAtX (-15)) = true := by
  apply all_of_chunks _ _ 1
  · decide +kernel
  · intro i
    fin_cases i
    · exact p3_0

set_option maxHeartbeats 0 in
private def p4_0 :
    checkPlaneList (-14) (((cellsAtX (-14)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p4_1 :
    checkPlaneList (-14) (((cellsAtX (-14)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p4 : checkPlaneList (-14) (cellsAtX (-14)) = true := by
  apply all_of_chunks _ _ 2
  · decide +kernel
  · intro i
    fin_cases i
    · exact p4_0
    · exact p4_1

set_option maxHeartbeats 0 in
private def p5_0 :
    checkPlaneList (-13) (((cellsAtX (-13)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p5_1 :
    checkPlaneList (-13) (((cellsAtX (-13)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p5 : checkPlaneList (-13) (cellsAtX (-13)) = true := by
  apply all_of_chunks _ _ 2
  · decide +kernel
  · intro i
    fin_cases i
    · exact p5_0
    · exact p5_1

set_option maxHeartbeats 0 in
private def p6_0 :
    checkPlaneList (-12) (((cellsAtX (-12)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p6_1 :
    checkPlaneList (-12) (((cellsAtX (-12)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p6 : checkPlaneList (-12) (cellsAtX (-12)) = true := by
  apply all_of_chunks _ _ 2
  · decide +kernel
  · intro i
    fin_cases i
    · exact p6_0
    · exact p6_1

set_option maxHeartbeats 0 in
private def p7_0 :
    checkPlaneList (-11) (((cellsAtX (-11)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p7_1 :
    checkPlaneList (-11) (((cellsAtX (-11)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p7_2 :
    checkPlaneList (-11) (((cellsAtX (-11)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p7 : checkPlaneList (-11) (cellsAtX (-11)) = true := by
  apply all_of_chunks _ _ 3
  · decide +kernel
  · intro i
    fin_cases i
    · exact p7_0
    · exact p7_1
    · exact p7_2

set_option maxHeartbeats 0 in
private def p8_0 :
    checkPlaneList (-10) (((cellsAtX (-10)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p8_1 :
    checkPlaneList (-10) (((cellsAtX (-10)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p8_2 :
    checkPlaneList (-10) (((cellsAtX (-10)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p8 : checkPlaneList (-10) (cellsAtX (-10)) = true := by
  apply all_of_chunks _ _ 3
  · decide +kernel
  · intro i
    fin_cases i
    · exact p8_0
    · exact p8_1
    · exact p8_2

set_option maxHeartbeats 0 in
private def p9_0 :
    checkPlaneList (-9) (((cellsAtX (-9)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p9_1 :
    checkPlaneList (-9) (((cellsAtX (-9)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p9_2 :
    checkPlaneList (-9) (((cellsAtX (-9)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p9_3 :
    checkPlaneList (-9) (((cellsAtX (-9)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p9 : checkPlaneList (-9) (cellsAtX (-9)) = true := by
  apply all_of_chunks _ _ 4
  · decide +kernel
  · intro i
    fin_cases i
    · exact p9_0
    · exact p9_1
    · exact p9_2
    · exact p9_3

set_option maxHeartbeats 0 in
private def p10_0 :
    checkPlaneList (-8) (((cellsAtX (-8)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p10_1 :
    checkPlaneList (-8) (((cellsAtX (-8)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p10_2 :
    checkPlaneList (-8) (((cellsAtX (-8)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p10_3 :
    checkPlaneList (-8) (((cellsAtX (-8)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p10_4 :
    checkPlaneList (-8) (((cellsAtX (-8)).drop 64).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p10_5 :
    checkPlaneList (-8) (((cellsAtX (-8)).drop 80).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p10 : checkPlaneList (-8) (cellsAtX (-8)) = true := by
  apply all_of_chunks _ _ 6
  · decide +kernel
  · intro i
    fin_cases i
    · exact p10_0
    · exact p10_1
    · exact p10_2
    · exact p10_3
    · exact p10_4
    · exact p10_5

set_option maxHeartbeats 0 in
private def p11_0 :
    checkPlaneList (-7) (((cellsAtX (-7)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p11_1 :
    checkPlaneList (-7) (((cellsAtX (-7)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p11_2 :
    checkPlaneList (-7) (((cellsAtX (-7)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p11_3 :
    checkPlaneList (-7) (((cellsAtX (-7)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p11_4 :
    checkPlaneList (-7) (((cellsAtX (-7)).drop 64).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p11_5 :
    checkPlaneList (-7) (((cellsAtX (-7)).drop 80).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p11_6 :
    checkPlaneList (-7) (((cellsAtX (-7)).drop 96).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p11_7 :
    checkPlaneList (-7) (((cellsAtX (-7)).drop 112).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p11 : checkPlaneList (-7) (cellsAtX (-7)) = true := by
  apply all_of_chunks _ _ 8
  · decide +kernel
  · intro i
    fin_cases i
    · exact p11_0
    · exact p11_1
    · exact p11_2
    · exact p11_3
    · exact p11_4
    · exact p11_5
    · exact p11_6
    · exact p11_7

set_option maxHeartbeats 0 in
private def p12_0 :
    checkPlaneList (-6) (((cellsAtX (-6)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p12_1 :
    checkPlaneList (-6) (((cellsAtX (-6)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p12_2 :
    checkPlaneList (-6) (((cellsAtX (-6)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p12_3 :
    checkPlaneList (-6) (((cellsAtX (-6)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p12_4 :
    checkPlaneList (-6) (((cellsAtX (-6)).drop 64).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p12_5 :
    checkPlaneList (-6) (((cellsAtX (-6)).drop 80).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p12_6 :
    checkPlaneList (-6) (((cellsAtX (-6)).drop 96).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p12_7 :
    checkPlaneList (-6) (((cellsAtX (-6)).drop 112).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p12_8 :
    checkPlaneList (-6) (((cellsAtX (-6)).drop 128).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p12_9 :
    checkPlaneList (-6) (((cellsAtX (-6)).drop 144).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p12_10 :
    checkPlaneList (-6) (((cellsAtX (-6)).drop 160).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p12_11 :
    checkPlaneList (-6) (((cellsAtX (-6)).drop 176).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p12_12 :
    checkPlaneList (-6) (((cellsAtX (-6)).drop 192).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p12 : checkPlaneList (-6) (cellsAtX (-6)) = true := by
  apply all_of_chunks _ _ 13
  · decide +kernel
  · intro i
    fin_cases i
    · exact p12_0
    · exact p12_1
    · exact p12_2
    · exact p12_3
    · exact p12_4
    · exact p12_5
    · exact p12_6
    · exact p12_7
    · exact p12_8
    · exact p12_9
    · exact p12_10
    · exact p12_11
    · exact p12_12

set_option maxHeartbeats 0 in
private def p13_0 :
    checkPlaneList (-5) (((cellsAtX (-5)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p13_1 :
    checkPlaneList (-5) (((cellsAtX (-5)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p13_2 :
    checkPlaneList (-5) (((cellsAtX (-5)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p13_3 :
    checkPlaneList (-5) (((cellsAtX (-5)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p13_4 :
    checkPlaneList (-5) (((cellsAtX (-5)).drop 64).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p13_5 :
    checkPlaneList (-5) (((cellsAtX (-5)).drop 80).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p13_6 :
    checkPlaneList (-5) (((cellsAtX (-5)).drop 96).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p13_7 :
    checkPlaneList (-5) (((cellsAtX (-5)).drop 112).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p13_8 :
    checkPlaneList (-5) (((cellsAtX (-5)).drop 128).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p13_9 :
    checkPlaneList (-5) (((cellsAtX (-5)).drop 144).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p13_10 :
    checkPlaneList (-5) (((cellsAtX (-5)).drop 160).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p13_11 :
    checkPlaneList (-5) (((cellsAtX (-5)).drop 176).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p13_12 :
    checkPlaneList (-5) (((cellsAtX (-5)).drop 192).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p13_13 :
    checkPlaneList (-5) (((cellsAtX (-5)).drop 208).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p13_14 :
    checkPlaneList (-5) (((cellsAtX (-5)).drop 224).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p13 : checkPlaneList (-5) (cellsAtX (-5)) = true := by
  apply all_of_chunks _ _ 15
  · decide +kernel
  · intro i
    fin_cases i
    · exact p13_0
    · exact p13_1
    · exact p13_2
    · exact p13_3
    · exact p13_4
    · exact p13_5
    · exact p13_6
    · exact p13_7
    · exact p13_8
    · exact p13_9
    · exact p13_10
    · exact p13_11
    · exact p13_12
    · exact p13_13
    · exact p13_14

set_option maxHeartbeats 0 in
private def p14_0 :
    checkPlaneList (-4) (((cellsAtX (-4)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p14_1 :
    checkPlaneList (-4) (((cellsAtX (-4)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p14_2 :
    checkPlaneList (-4) (((cellsAtX (-4)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p14_3 :
    checkPlaneList (-4) (((cellsAtX (-4)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p14_4 :
    checkPlaneList (-4) (((cellsAtX (-4)).drop 64).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p14_5 :
    checkPlaneList (-4) (((cellsAtX (-4)).drop 80).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p14_6 :
    checkPlaneList (-4) (((cellsAtX (-4)).drop 96).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p14_7 :
    checkPlaneList (-4) (((cellsAtX (-4)).drop 112).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p14_8 :
    checkPlaneList (-4) (((cellsAtX (-4)).drop 128).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p14_9 :
    checkPlaneList (-4) (((cellsAtX (-4)).drop 144).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p14_10 :
    checkPlaneList (-4) (((cellsAtX (-4)).drop 160).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p14_11 :
    checkPlaneList (-4) (((cellsAtX (-4)).drop 176).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p14_12 :
    checkPlaneList (-4) (((cellsAtX (-4)).drop 192).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p14_13 :
    checkPlaneList (-4) (((cellsAtX (-4)).drop 208).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p14_14 :
    checkPlaneList (-4) (((cellsAtX (-4)).drop 224).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p14_15 :
    checkPlaneList (-4) (((cellsAtX (-4)).drop 240).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p14 : checkPlaneList (-4) (cellsAtX (-4)) = true := by
  apply all_of_chunks _ _ 16
  · decide +kernel
  · intro i
    fin_cases i
    · exact p14_0
    · exact p14_1
    · exact p14_2
    · exact p14_3
    · exact p14_4
    · exact p14_5
    · exact p14_6
    · exact p14_7
    · exact p14_8
    · exact p14_9
    · exact p14_10
    · exact p14_11
    · exact p14_12
    · exact p14_13
    · exact p14_14
    · exact p14_15

set_option maxHeartbeats 0 in
private def p15_0 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_1 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_2 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_3 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_4 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 64).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_5 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 80).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_6 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 96).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_7 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 112).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_8 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 128).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_9 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 144).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_10 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 160).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_11 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 176).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_12 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 192).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_13 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 208).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_14 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 224).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_15 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 240).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_16 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 256).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_17 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 272).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_18 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 288).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_19 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 304).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_20 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 320).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15_21 :
    checkPlaneList (-3) (((cellsAtX (-3)).drop 336).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p15 : checkPlaneList (-3) (cellsAtX (-3)) = true := by
  apply all_of_chunks _ _ 22
  · decide +kernel
  · intro i
    fin_cases i
    · exact p15_0
    · exact p15_1
    · exact p15_2
    · exact p15_3
    · exact p15_4
    · exact p15_5
    · exact p15_6
    · exact p15_7
    · exact p15_8
    · exact p15_9
    · exact p15_10
    · exact p15_11
    · exact p15_12
    · exact p15_13
    · exact p15_14
    · exact p15_15
    · exact p15_16
    · exact p15_17
    · exact p15_18
    · exact p15_19
    · exact p15_20
    · exact p15_21

set_option maxHeartbeats 0 in
private def p16_0 :
    checkPlaneList (-2) (((cellsAtX (-2)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p16_1 :
    checkPlaneList (-2) (((cellsAtX (-2)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p16_2 :
    checkPlaneList (-2) (((cellsAtX (-2)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p16_3 :
    checkPlaneList (-2) (((cellsAtX (-2)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p16_4 :
    checkPlaneList (-2) (((cellsAtX (-2)).drop 64).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p16_5 :
    checkPlaneList (-2) (((cellsAtX (-2)).drop 80).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p16_6 :
    checkPlaneList (-2) (((cellsAtX (-2)).drop 96).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p16_7 :
    checkPlaneList (-2) (((cellsAtX (-2)).drop 112).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p16_8 :
    checkPlaneList (-2) (((cellsAtX (-2)).drop 128).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p16_9 :
    checkPlaneList (-2) (((cellsAtX (-2)).drop 144).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p16_10 :
    checkPlaneList (-2) (((cellsAtX (-2)).drop 160).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p16_11 :
    checkPlaneList (-2) (((cellsAtX (-2)).drop 176).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p16_12 :
    checkPlaneList (-2) (((cellsAtX (-2)).drop 192).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p16_13 :
    checkPlaneList (-2) (((cellsAtX (-2)).drop 208).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p16_14 :
    checkPlaneList (-2) (((cellsAtX (-2)).drop 224).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p16_15 :
    checkPlaneList (-2) (((cellsAtX (-2)).drop 240).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p16_16 :
    checkPlaneList (-2) (((cellsAtX (-2)).drop 256).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p16 : checkPlaneList (-2) (cellsAtX (-2)) = true := by
  apply all_of_chunks _ _ 17
  · decide +kernel
  · intro i
    fin_cases i
    · exact p16_0
    · exact p16_1
    · exact p16_2
    · exact p16_3
    · exact p16_4
    · exact p16_5
    · exact p16_6
    · exact p16_7
    · exact p16_8
    · exact p16_9
    · exact p16_10
    · exact p16_11
    · exact p16_12
    · exact p16_13
    · exact p16_14
    · exact p16_15
    · exact p16_16

set_option maxHeartbeats 0 in
private def p17_0 :
    checkPlaneList (-1) (((cellsAtX (-1)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p17_1 :
    checkPlaneList (-1) (((cellsAtX (-1)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p17_2 :
    checkPlaneList (-1) (((cellsAtX (-1)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p17_3 :
    checkPlaneList (-1) (((cellsAtX (-1)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p17_4 :
    checkPlaneList (-1) (((cellsAtX (-1)).drop 64).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p17_5 :
    checkPlaneList (-1) (((cellsAtX (-1)).drop 80).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p17_6 :
    checkPlaneList (-1) (((cellsAtX (-1)).drop 96).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p17_7 :
    checkPlaneList (-1) (((cellsAtX (-1)).drop 112).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p17_8 :
    checkPlaneList (-1) (((cellsAtX (-1)).drop 128).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p17_9 :
    checkPlaneList (-1) (((cellsAtX (-1)).drop 144).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p17_10 :
    checkPlaneList (-1) (((cellsAtX (-1)).drop 160).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p17_11 :
    checkPlaneList (-1) (((cellsAtX (-1)).drop 176).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p17_12 :
    checkPlaneList (-1) (((cellsAtX (-1)).drop 192).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p17 : checkPlaneList (-1) (cellsAtX (-1)) = true := by
  apply all_of_chunks _ _ 13
  · decide +kernel
  · intro i
    fin_cases i
    · exact p17_0
    · exact p17_1
    · exact p17_2
    · exact p17_3
    · exact p17_4
    · exact p17_5
    · exact p17_6
    · exact p17_7
    · exact p17_8
    · exact p17_9
    · exact p17_10
    · exact p17_11
    · exact p17_12

set_option maxHeartbeats 0 in
private def p18_0 :
    checkPlaneList (0) (((cellsAtX (0)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p18_1 :
    checkPlaneList (0) (((cellsAtX (0)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p18_2 :
    checkPlaneList (0) (((cellsAtX (0)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p18_3 :
    checkPlaneList (0) (((cellsAtX (0)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p18_4 :
    checkPlaneList (0) (((cellsAtX (0)).drop 64).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p18_5 :
    checkPlaneList (0) (((cellsAtX (0)).drop 80).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p18_6 :
    checkPlaneList (0) (((cellsAtX (0)).drop 96).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p18_7 :
    checkPlaneList (0) (((cellsAtX (0)).drop 112).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p18_8 :
    checkPlaneList (0) (((cellsAtX (0)).drop 128).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p18_9 :
    checkPlaneList (0) (((cellsAtX (0)).drop 144).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p18 : checkPlaneList (0) (cellsAtX (0)) = true := by
  apply all_of_chunks _ _ 10
  · decide +kernel
  · intro i
    fin_cases i
    · exact p18_0
    · exact p18_1
    · exact p18_2
    · exact p18_3
    · exact p18_4
    · exact p18_5
    · exact p18_6
    · exact p18_7
    · exact p18_8
    · exact p18_9

set_option maxHeartbeats 0 in
private def p19_0 :
    checkPlaneList (1) (((cellsAtX (1)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p19_1 :
    checkPlaneList (1) (((cellsAtX (1)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p19_2 :
    checkPlaneList (1) (((cellsAtX (1)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p19_3 :
    checkPlaneList (1) (((cellsAtX (1)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p19_4 :
    checkPlaneList (1) (((cellsAtX (1)).drop 64).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p19_5 :
    checkPlaneList (1) (((cellsAtX (1)).drop 80).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p19_6 :
    checkPlaneList (1) (((cellsAtX (1)).drop 96).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p19_7 :
    checkPlaneList (1) (((cellsAtX (1)).drop 112).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p19_8 :
    checkPlaneList (1) (((cellsAtX (1)).drop 128).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p19_9 :
    checkPlaneList (1) (((cellsAtX (1)).drop 144).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p19_10 :
    checkPlaneList (1) (((cellsAtX (1)).drop 160).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p19_11 :
    checkPlaneList (1) (((cellsAtX (1)).drop 176).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p19_12 :
    checkPlaneList (1) (((cellsAtX (1)).drop 192).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p19 : checkPlaneList (1) (cellsAtX (1)) = true := by
  apply all_of_chunks _ _ 13
  · decide +kernel
  · intro i
    fin_cases i
    · exact p19_0
    · exact p19_1
    · exact p19_2
    · exact p19_3
    · exact p19_4
    · exact p19_5
    · exact p19_6
    · exact p19_7
    · exact p19_8
    · exact p19_9
    · exact p19_10
    · exact p19_11
    · exact p19_12

set_option maxHeartbeats 0 in
private def p20_0 :
    checkPlaneList (2) (((cellsAtX (2)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p20_1 :
    checkPlaneList (2) (((cellsAtX (2)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p20_2 :
    checkPlaneList (2) (((cellsAtX (2)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p20_3 :
    checkPlaneList (2) (((cellsAtX (2)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p20_4 :
    checkPlaneList (2) (((cellsAtX (2)).drop 64).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p20_5 :
    checkPlaneList (2) (((cellsAtX (2)).drop 80).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p20_6 :
    checkPlaneList (2) (((cellsAtX (2)).drop 96).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p20_7 :
    checkPlaneList (2) (((cellsAtX (2)).drop 112).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p20_8 :
    checkPlaneList (2) (((cellsAtX (2)).drop 128).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p20_9 :
    checkPlaneList (2) (((cellsAtX (2)).drop 144).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p20_10 :
    checkPlaneList (2) (((cellsAtX (2)).drop 160).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p20_11 :
    checkPlaneList (2) (((cellsAtX (2)).drop 176).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p20_12 :
    checkPlaneList (2) (((cellsAtX (2)).drop 192).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p20_13 :
    checkPlaneList (2) (((cellsAtX (2)).drop 208).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p20_14 :
    checkPlaneList (2) (((cellsAtX (2)).drop 224).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p20_15 :
    checkPlaneList (2) (((cellsAtX (2)).drop 240).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p20_16 :
    checkPlaneList (2) (((cellsAtX (2)).drop 256).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p20 : checkPlaneList (2) (cellsAtX (2)) = true := by
  apply all_of_chunks _ _ 17
  · decide +kernel
  · intro i
    fin_cases i
    · exact p20_0
    · exact p20_1
    · exact p20_2
    · exact p20_3
    · exact p20_4
    · exact p20_5
    · exact p20_6
    · exact p20_7
    · exact p20_8
    · exact p20_9
    · exact p20_10
    · exact p20_11
    · exact p20_12
    · exact p20_13
    · exact p20_14
    · exact p20_15
    · exact p20_16

set_option maxHeartbeats 0 in
private def p21_0 :
    checkPlaneList (3) (((cellsAtX (3)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_1 :
    checkPlaneList (3) (((cellsAtX (3)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_2 :
    checkPlaneList (3) (((cellsAtX (3)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_3 :
    checkPlaneList (3) (((cellsAtX (3)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_4 :
    checkPlaneList (3) (((cellsAtX (3)).drop 64).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_5 :
    checkPlaneList (3) (((cellsAtX (3)).drop 80).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_6 :
    checkPlaneList (3) (((cellsAtX (3)).drop 96).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_7 :
    checkPlaneList (3) (((cellsAtX (3)).drop 112).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_8 :
    checkPlaneList (3) (((cellsAtX (3)).drop 128).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_9 :
    checkPlaneList (3) (((cellsAtX (3)).drop 144).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_10 :
    checkPlaneList (3) (((cellsAtX (3)).drop 160).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_11 :
    checkPlaneList (3) (((cellsAtX (3)).drop 176).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_12 :
    checkPlaneList (3) (((cellsAtX (3)).drop 192).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_13 :
    checkPlaneList (3) (((cellsAtX (3)).drop 208).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_14 :
    checkPlaneList (3) (((cellsAtX (3)).drop 224).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_15 :
    checkPlaneList (3) (((cellsAtX (3)).drop 240).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_16 :
    checkPlaneList (3) (((cellsAtX (3)).drop 256).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_17 :
    checkPlaneList (3) (((cellsAtX (3)).drop 272).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_18 :
    checkPlaneList (3) (((cellsAtX (3)).drop 288).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_19 :
    checkPlaneList (3) (((cellsAtX (3)).drop 304).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_20 :
    checkPlaneList (3) (((cellsAtX (3)).drop 320).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21_21 :
    checkPlaneList (3) (((cellsAtX (3)).drop 336).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p21 : checkPlaneList (3) (cellsAtX (3)) = true := by
  apply all_of_chunks _ _ 22
  · decide +kernel
  · intro i
    fin_cases i
    · exact p21_0
    · exact p21_1
    · exact p21_2
    · exact p21_3
    · exact p21_4
    · exact p21_5
    · exact p21_6
    · exact p21_7
    · exact p21_8
    · exact p21_9
    · exact p21_10
    · exact p21_11
    · exact p21_12
    · exact p21_13
    · exact p21_14
    · exact p21_15
    · exact p21_16
    · exact p21_17
    · exact p21_18
    · exact p21_19
    · exact p21_20
    · exact p21_21

set_option maxHeartbeats 0 in
private def p22_0 :
    checkPlaneList (4) (((cellsAtX (4)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p22_1 :
    checkPlaneList (4) (((cellsAtX (4)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p22_2 :
    checkPlaneList (4) (((cellsAtX (4)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p22_3 :
    checkPlaneList (4) (((cellsAtX (4)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p22_4 :
    checkPlaneList (4) (((cellsAtX (4)).drop 64).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p22_5 :
    checkPlaneList (4) (((cellsAtX (4)).drop 80).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p22_6 :
    checkPlaneList (4) (((cellsAtX (4)).drop 96).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p22_7 :
    checkPlaneList (4) (((cellsAtX (4)).drop 112).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p22_8 :
    checkPlaneList (4) (((cellsAtX (4)).drop 128).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p22_9 :
    checkPlaneList (4) (((cellsAtX (4)).drop 144).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p22_10 :
    checkPlaneList (4) (((cellsAtX (4)).drop 160).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p22_11 :
    checkPlaneList (4) (((cellsAtX (4)).drop 176).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p22_12 :
    checkPlaneList (4) (((cellsAtX (4)).drop 192).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p22_13 :
    checkPlaneList (4) (((cellsAtX (4)).drop 208).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p22_14 :
    checkPlaneList (4) (((cellsAtX (4)).drop 224).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p22_15 :
    checkPlaneList (4) (((cellsAtX (4)).drop 240).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p22 : checkPlaneList (4) (cellsAtX (4)) = true := by
  apply all_of_chunks _ _ 16
  · decide +kernel
  · intro i
    fin_cases i
    · exact p22_0
    · exact p22_1
    · exact p22_2
    · exact p22_3
    · exact p22_4
    · exact p22_5
    · exact p22_6
    · exact p22_7
    · exact p22_8
    · exact p22_9
    · exact p22_10
    · exact p22_11
    · exact p22_12
    · exact p22_13
    · exact p22_14
    · exact p22_15

set_option maxHeartbeats 0 in
private def p23_0 :
    checkPlaneList (5) (((cellsAtX (5)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p23_1 :
    checkPlaneList (5) (((cellsAtX (5)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p23_2 :
    checkPlaneList (5) (((cellsAtX (5)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p23_3 :
    checkPlaneList (5) (((cellsAtX (5)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p23_4 :
    checkPlaneList (5) (((cellsAtX (5)).drop 64).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p23_5 :
    checkPlaneList (5) (((cellsAtX (5)).drop 80).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p23_6 :
    checkPlaneList (5) (((cellsAtX (5)).drop 96).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p23_7 :
    checkPlaneList (5) (((cellsAtX (5)).drop 112).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p23_8 :
    checkPlaneList (5) (((cellsAtX (5)).drop 128).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p23_9 :
    checkPlaneList (5) (((cellsAtX (5)).drop 144).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p23_10 :
    checkPlaneList (5) (((cellsAtX (5)).drop 160).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p23_11 :
    checkPlaneList (5) (((cellsAtX (5)).drop 176).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p23_12 :
    checkPlaneList (5) (((cellsAtX (5)).drop 192).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p23_13 :
    checkPlaneList (5) (((cellsAtX (5)).drop 208).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p23_14 :
    checkPlaneList (5) (((cellsAtX (5)).drop 224).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p23 : checkPlaneList (5) (cellsAtX (5)) = true := by
  apply all_of_chunks _ _ 15
  · decide +kernel
  · intro i
    fin_cases i
    · exact p23_0
    · exact p23_1
    · exact p23_2
    · exact p23_3
    · exact p23_4
    · exact p23_5
    · exact p23_6
    · exact p23_7
    · exact p23_8
    · exact p23_9
    · exact p23_10
    · exact p23_11
    · exact p23_12
    · exact p23_13
    · exact p23_14

set_option maxHeartbeats 0 in
private def p24_0 :
    checkPlaneList (6) (((cellsAtX (6)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p24_1 :
    checkPlaneList (6) (((cellsAtX (6)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p24_2 :
    checkPlaneList (6) (((cellsAtX (6)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p24_3 :
    checkPlaneList (6) (((cellsAtX (6)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p24_4 :
    checkPlaneList (6) (((cellsAtX (6)).drop 64).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p24_5 :
    checkPlaneList (6) (((cellsAtX (6)).drop 80).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p24_6 :
    checkPlaneList (6) (((cellsAtX (6)).drop 96).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p24_7 :
    checkPlaneList (6) (((cellsAtX (6)).drop 112).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p24_8 :
    checkPlaneList (6) (((cellsAtX (6)).drop 128).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p24_9 :
    checkPlaneList (6) (((cellsAtX (6)).drop 144).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p24_10 :
    checkPlaneList (6) (((cellsAtX (6)).drop 160).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p24_11 :
    checkPlaneList (6) (((cellsAtX (6)).drop 176).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p24_12 :
    checkPlaneList (6) (((cellsAtX (6)).drop 192).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p24 : checkPlaneList (6) (cellsAtX (6)) = true := by
  apply all_of_chunks _ _ 13
  · decide +kernel
  · intro i
    fin_cases i
    · exact p24_0
    · exact p24_1
    · exact p24_2
    · exact p24_3
    · exact p24_4
    · exact p24_5
    · exact p24_6
    · exact p24_7
    · exact p24_8
    · exact p24_9
    · exact p24_10
    · exact p24_11
    · exact p24_12

set_option maxHeartbeats 0 in
private def p25_0 :
    checkPlaneList (7) (((cellsAtX (7)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p25_1 :
    checkPlaneList (7) (((cellsAtX (7)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p25_2 :
    checkPlaneList (7) (((cellsAtX (7)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p25_3 :
    checkPlaneList (7) (((cellsAtX (7)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p25_4 :
    checkPlaneList (7) (((cellsAtX (7)).drop 64).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p25_5 :
    checkPlaneList (7) (((cellsAtX (7)).drop 80).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p25_6 :
    checkPlaneList (7) (((cellsAtX (7)).drop 96).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p25_7 :
    checkPlaneList (7) (((cellsAtX (7)).drop 112).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p25_8 :
    checkPlaneList (7) (((cellsAtX (7)).drop 128).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p25 : checkPlaneList (7) (cellsAtX (7)) = true := by
  apply all_of_chunks _ _ 9
  · decide +kernel
  · intro i
    fin_cases i
    · exact p25_0
    · exact p25_1
    · exact p25_2
    · exact p25_3
    · exact p25_4
    · exact p25_5
    · exact p25_6
    · exact p25_7
    · exact p25_8

set_option maxHeartbeats 0 in
private def p26_0 :
    checkPlaneList (8) (((cellsAtX (8)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p26_1 :
    checkPlaneList (8) (((cellsAtX (8)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p26_2 :
    checkPlaneList (8) (((cellsAtX (8)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p26_3 :
    checkPlaneList (8) (((cellsAtX (8)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p26_4 :
    checkPlaneList (8) (((cellsAtX (8)).drop 64).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p26_5 :
    checkPlaneList (8) (((cellsAtX (8)).drop 80).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p26_6 :
    checkPlaneList (8) (((cellsAtX (8)).drop 96).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p26 : checkPlaneList (8) (cellsAtX (8)) = true := by
  apply all_of_chunks _ _ 7
  · decide +kernel
  · intro i
    fin_cases i
    · exact p26_0
    · exact p26_1
    · exact p26_2
    · exact p26_3
    · exact p26_4
    · exact p26_5
    · exact p26_6

set_option maxHeartbeats 0 in
private def p27_0 :
    checkPlaneList (9) (((cellsAtX (9)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p27_1 :
    checkPlaneList (9) (((cellsAtX (9)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p27_2 :
    checkPlaneList (9) (((cellsAtX (9)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p27_3 :
    checkPlaneList (9) (((cellsAtX (9)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p27_4 :
    checkPlaneList (9) (((cellsAtX (9)).drop 64).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p27_5 :
    checkPlaneList (9) (((cellsAtX (9)).drop 80).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p27 : checkPlaneList (9) (cellsAtX (9)) = true := by
  apply all_of_chunks _ _ 6
  · decide +kernel
  · intro i
    fin_cases i
    · exact p27_0
    · exact p27_1
    · exact p27_2
    · exact p27_3
    · exact p27_4
    · exact p27_5

set_option maxHeartbeats 0 in
private def p28_0 :
    checkPlaneList (10) (((cellsAtX (10)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p28_1 :
    checkPlaneList (10) (((cellsAtX (10)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p28_2 :
    checkPlaneList (10) (((cellsAtX (10)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p28_3 :
    checkPlaneList (10) (((cellsAtX (10)).drop 48).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p28 : checkPlaneList (10) (cellsAtX (10)) = true := by
  apply all_of_chunks _ _ 4
  · decide +kernel
  · intro i
    fin_cases i
    · exact p28_0
    · exact p28_1
    · exact p28_2
    · exact p28_3

set_option maxHeartbeats 0 in
private def p29_0 :
    checkPlaneList (11) (((cellsAtX (11)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p29_1 :
    checkPlaneList (11) (((cellsAtX (11)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p29_2 :
    checkPlaneList (11) (((cellsAtX (11)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p29 : checkPlaneList (11) (cellsAtX (11)) = true := by
  apply all_of_chunks _ _ 3
  · decide +kernel
  · intro i
    fin_cases i
    · exact p29_0
    · exact p29_1
    · exact p29_2

set_option maxHeartbeats 0 in
private def p30_0 :
    checkPlaneList (12) (((cellsAtX (12)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p30_1 :
    checkPlaneList (12) (((cellsAtX (12)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p30_2 :
    checkPlaneList (12) (((cellsAtX (12)).drop 32).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p30 : checkPlaneList (12) (cellsAtX (12)) = true := by
  apply all_of_chunks _ _ 3
  · decide +kernel
  · intro i
    fin_cases i
    · exact p30_0
    · exact p30_1
    · exact p30_2

set_option maxHeartbeats 0 in
private def p31_0 :
    checkPlaneList (13) (((cellsAtX (13)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p31_1 :
    checkPlaneList (13) (((cellsAtX (13)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p31 : checkPlaneList (13) (cellsAtX (13)) = true := by
  apply all_of_chunks _ _ 2
  · decide +kernel
  · intro i
    fin_cases i
    · exact p31_0
    · exact p31_1

set_option maxHeartbeats 0 in
private def p32_0 :
    checkPlaneList (14) (((cellsAtX (14)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p32_1 :
    checkPlaneList (14) (((cellsAtX (14)).drop 16).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p32 : checkPlaneList (14) (cellsAtX (14)) = true := by
  apply all_of_chunks _ _ 2
  · decide +kernel
  · intro i
    fin_cases i
    · exact p32_0
    · exact p32_1

set_option maxHeartbeats 0 in
private def p33_0 :
    checkPlaneList (15) (((cellsAtX (15)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p33 : checkPlaneList (15) (cellsAtX (15)) = true := by
  apply all_of_chunks _ _ 1
  · decide +kernel
  · intro i
    fin_cases i
    · exact p33_0

set_option maxHeartbeats 0 in
private def p34_0 :
    checkPlaneList (16) (((cellsAtX (16)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p34 : checkPlaneList (16) (cellsAtX (16)) = true := by
  apply all_of_chunks _ _ 1
  · decide +kernel
  · intro i
    fin_cases i
    · exact p34_0

set_option maxHeartbeats 0 in
private def p35_0 :
    checkPlaneList (17) (((cellsAtX (17)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p35 : checkPlaneList (17) (cellsAtX (17)) = true := by
  apply all_of_chunks _ _ 1
  · decide +kernel
  · intro i
    fin_cases i
    · exact p35_0

set_option maxHeartbeats 0 in
private def p36_0 :
    checkPlaneList (18) (((cellsAtX (18)).drop 0).take 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private def p36 : checkPlaneList (18) (cellsAtX (18)) = true := by
  apply all_of_chunks _ _ 1
  · decide +kernel
  · intro i
    fin_cases i
    · exact p36_0

set_option maxHeartbeats 0 in
theorem planes_checked (x : ℤ) : checkPlaneList x (cellsAtX x) = true := by
  by_cases inside : -18 ≤ x ∧ x ≤ 18
  · obtain ⟨lo, hi⟩ := inside
    interval_cases x
    · exact p0
    · exact p1
    · exact p2
    · exact p3
    · exact p4
    · exact p5
    · exact p6
    · exact p7
    · exact p8
    · exact p9
    · exact p10
    · exact p11
    · exact p12
    · exact p13
    · exact p14
    · exact p15
    · exact p16
    · exact p17
    · exact p18
    · exact p19
    · exact p20
    · exact p21
    · exact p22
    · exact p23
    · exact p24
    · exact p25
    · exact p26
    · exact p27
    · exact p28
    · exact p29
    · exact p30
    · exact p31
    · exact p32
    · exact p33
    · exact p34
    · exact p35
    · exact p36
  · rw [cellsAtX_outside x inside]
    rfl

set_option maxHeartbeats 0 in
theorem finite_bellman (pairs : PairsChecked) :
    ∀ v, ArchivedVertex v → ConeSmall v → BellmanAt (candidateDistance baseDistance) v :=
  finite_bellman_of_planes pairs (List.all_eq_true.mp cover_all_small) planes_checked


end A299898

namespace A299898

open Coefficients OMA.S_oeis_a299898


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def chunkTotal : ℕ → Code
  | 0 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 1, 8, 13, 17, 19, 20, 21, 19, 18, 23, 13, 5, -2, -21, -35,
      -54, -68, -95, -133, -140, -141, -164, -160, -147, -127, -108, -55, 23, 77, 154, 251,
      303, 329, 386, 469, 475, 448, 462, 408, 311, 246, 168, 64, -75, -161, -251, -421,
      -469, -453, -527, -612, -615, -582, -558, -534, -434, -422, -443, -388, -329, -343, -319, -184,
      -138, -205, -142, -5, 97, 215, 336, 491, 570, 686, 931, 1009, 1077, 1252, 1303, 1267,
      1220, 1277, 1328, 1153, 939, 775, 522, 318, 129, -89, -477, -792, -998, -1289, -1572, -1720,
      -1771, -1903, -2171, -2164, -2017, -1986, -1769, -1552, -1398, -1152, -792, -338, -77, 161, 619, 861,
      902, 1115, 1425, 1571, 1575, 1600, 1568, 1446, 1552, 1670, 1616, 1431, 1426, 1467, 1255, 1124,
      1216, 1059, 786, 548, 304, 80, -208, -391, -724, -1252, -1487, -1587, -1838, -2045, -2105, -2087,
      -2163, -2147, -1914, -1668, -1394, -1079, -814, -614, -383, 73, 387, 535, 736, 935, 1079, 1159,
      1236, 1399, 1377, 1294, 1268, 1145, 1053, 1007, 923, 713, 445, 340, 292, 131, 6, -58,
      -150, -291, -354, -346, -399, -412, -369, -428, -509, -513, -433, -440, -512, -488, -469, -520,
      -483, -420, -378, -343, -267, -164, -113, 5, 190, 285, 321, 386, 459, 491, 492, 513,
      470, 379, 313, 239, 142, 55, 3, -52, -140, -180, -190, -207, -206, -191, -172, -150,
      -119, -72, -42, -16, 15, 27, 31, 35, 41, 44, 39, 29, 17, 5, 1]
  | 1 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 15, 20, 24, 28, 31,
      34, 38, 43, 37, 15, 7, -10, -53, -80, -108, -166, -221, -256, -263, -278, -277,
      -220, -189, -148, -5, 126, 222, 347, 482, 564, 595, 671, 726, 700, 629, 574, 439,
      243, 150, 54, -197, -363, -498, -639, -727, -784, -709, -708, -773, -666, -599, -585, -416,
      -312, -388, -455, -445, -390, -366, -363, -289, -240, -304, -152, 103, 193, 456, 680, 729,
      863, 1092, 1337, 1628, 1592, 1626, 1744, 1593, 1619, 1698, 1474, 1283, 989, 574, 342, 1,
      -222, -429, -1045, -1579, -1756, -2020, -2301, -2342, -2624, -2846, -2881, -2884, -2500, -2236, -2007, -1402,
      -1218, -1019, -110, 398, 807, 1160, 1265, 1426, 1594, 1723, 2011, 1955, 1681, 1817, 1692, 1476,
      1831, 2015, 1796, 1731, 1531, 1523, 1667, 1501, 1533, 1221, 573, 446, 213, -387, -565, -969,
      -1694, -2131, -2623, -2686, -2639, -2839, -2831, -2756, -2824, -2313, -1751, -1488, -1083, -737, -529, -141,
      220, 581, 1127, 1128, 1169, 1455, 1433, 1698, 1933, 1761, 1648, 1461, 1288, 1324, 1087, 918,
      833, 444, 133, 99, 17, -98, -89, -322, -465, -523, -504, -342, -386, -509, -415, -509,
      -608, -460, -473, -533, -588, -703, -744, -720, -651, -480, -446, -446, -218, -47, 121, 366,
      536, 604, 655, 690, 711, 712, 657, 600, 447, 252, 171, 98, -44, -100, -201, -296,
      -321, -342, -298, -265, -228, -167, -135, -94, -23, 33, 62, 71, 68, 53, 50, 48,
      35, 34, 7, -1, -4, -14, -1, 3, 1, 0, -7, -4, 1, 1, 6, 2]
  | 2 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 1, 3, 6, 7, 10, 16, 16, 17, 18, 12, 9,
      4, 0, -5, -21, -20, -34, -59, -54, -65, -77, -84, -92, -77, -79, -63, -33,
      -37, -4, 36, 64, 85, 93, 142, 134, 121, 136, 143, 166, 149, 159, 179, 137,
      184, 209, 152, 156, 142, 159, 81, 9, 37, -29, -138, -195, -279, -365, -417, -454,
      -553, -697, -685, -652, -676, -678, -580, -444, -423, -344, -162, -54, 69, 237, 263, 318,
      423, 611, 738, 627, 769, 924, 925, 973, 1040, 1091, 1098, 1009, 1006, 836, 745, 803,
      637, 371, 72, 59, -95, -420, -572, -768, -965, -1165, -1381, -1435, -1582, -1607, -1503, -1754,
      -1778, -1577, -1365, -1280, -1378, -1162, -915, -764, -528, -178, 40, 339, 678, 964, 1102, 1466,
      1918, 1985, 1896, 1916, 2120, 2068, 1887, 1794, 1634, 1334, 1278, 1073, 752, 593, 435, 291,
      -190, -464, -351, -513, -792, -984, -1157, -1288, -1379, -1406, -1512, -1742, -1653, -1668, -1742, -1785,
      -1506, -1192, -1221, -1033, -740, -426, -75, 183, 373, 549, 672, 1009, 1092, 1068, 1220, 1314,
      1280, 1148, 1153, 1210, 1167, 1010, 869, 718, 557, 495, 383, 157, -40, -69, -197, -364,
      -471, -459, -487, -617, -675, -635, -636, -586, -475, -534, -506, -412, -286, -251, -254, -156,
      -103, -144, -126, -68, -30, -2, 51, 91, 91, 184, 280, 308, 308, 324, 386, 343,
      304, 300, 245, 179, 125, 65, -1, -47, -64, -102, -164, -175, -175, -169, -168, -135,
      -112, -87, -52, -27, -2, 21, 37, 43, 39, 36, 37, 28, 21, 9, 2]
  | 3 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 2, 5, 9, 18, 28, 39, 49, 56, 58, 43, 27, 10, -32, -67,
      -107, -155, -205, -246, -256, -269, -267, -204, -165, -114, -19, 86, 184, 264, 387, 464,
      507, 582, 627, 612, 562, 506, 428, 257, 167, 73, -94, -214, -356, -446, -528, -595,
      -554, -584, -625, -598, -599, -609, -603, -578, -555, -611, -605, -552, -473, -401, -296, -162,
      -128, 14, 230, 401, 563, 733, 831, 978, 1030, 1202, 1442, 1458, 1508, 1548, 1467, 1459,
      1431, 1368, 1232, 897, 711, 505, 130, -123, -384, -760, -1306, -1618, -1919, -2274, -2454, -2659,
      -2832, -3008, -3016, -2609, -2388, -2158, -1524, -1290, -916, -415, 88, 614, 895, 1191, 1456, 1519,
      1739, 2095, 2203, 2156, 2200, 2272, 2221, 2315, 2371, 2294, 2181, 1829, 1769, 1635, 1337, 1258,
      964, 349, -31, -427, -781, -1070, -1595, -1849, -2265, -2702, -2749, -2740, -2827, -2738, -2671, -2590,
      -2441, -2103, -1660, -1376, -1171, -927, -441, -163, 255, 923, 1106, 1360, 1676, 1874, 2150, 2272,
      2405, 2465, 2040, 1932, 1874, 1555, 1354, 1122, 822, 410, 186, 39, -149, -351, -495, -613,
      -796, -915, -762, -773, -875, -824, -924, -935, -891, -866, -766, -823, -879, -780, -745, -660,
      -426, -292, -150, -49, 112, 321, 447, 567, 672, 691, 658, 689, 719, 652, 585, 549,
      415, 331, 248, 209, 165, 13, -35, -105, -222, -228, -234, -252, -280, -300, -262, -276,
      -266, -186, -162, -153, -123, -57, -37, -12, 57, 73, 71, 95, 115, 118, 102, 102,
      89, 39, 29, 19, -3, -9, -13, -19, -25, -26, -17, -14, -10, -2, -1, -1]
  | 4 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 1, 6, 7, 8, 14, 17, 19, 20, 16, 11, 0, -6,
      -10, -35, -44, -51, -71, -79, -81, -78, -71, -62, -31, -11, 7, 51, 75, 91,
      109, 140, 143, 115, 119, 92, 49, 19, -15, -40, -79, -85, -43, -82, -58, 31,
      42, 88, 141, 205, 216, 216, 243, 218, 112, 73, 15, -120, -237, -277, -360, -524,
      -540, -556, -576, -554, -499, -410, -366, -295, -94, -33, -19, 175, 216, 237, 296, 346,
      414, 374, 400, 462, 445, 442, 565, 568, 535, 537, 619, 523, 499, 525, 459, 436,
      243, 224, 188, 5, -8, -33, -284, -328, -399, -476, -569, -763, -761, -898, -1094, -1142,
      -1115, -1247, -1349, -1263, -1282, -1258, -1052, -772, -614, -384, -121, 346, 498, 748, 1239, 1344,
      1400, 1593, 1628, 1538, 1523, 1426, 1348, 972, 862, 866, 628, 454, 447, 368, 130, 131,
      186, 85, -3, -37, -158, -344, -532, -525, -635, -1038, -1035, -1184, -1383, -1424, -1407, -1384,
      -1379, -1306, -1089, -939, -815, -454, -252, -120, 16, 317, 459, 592, 761, 867, 932, 935,
      1022, 1115, 1064, 1023, 1070, 893, 752, 708, 596, 461, 230, 122, 5, -181, -278, -275,
      -410, -487, -465, -445, -468, -432, -296, -305, -302, -267, -181, -199, -212, -157, -187, -288,
      -260, -248, -286, -265, -213, -147, -143, -59, 85, 148, 210, 308, 370, 371, 404, 432,
      393, 316, 279, 216, 119, 49, 6, -51, -130, -152, -174, -198, -196, -162, -151, -127,
      -95, -56, -31, -10, 21, 33, 36, 40, 40, 33, 29, 20, 13, 3]
  | 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 4, 7, 14, 15, 16, 19,
      18, 23, 22, 19, 15, -3, -9, -22, -51, -60, -81, -102, -124, -151, -152, -158,
      -154, -133, -113, -70, -23, 55, 105, 156, 267, 326, 369, 415, 439, 489, 447, 419,
      410, 256, 208, 152, -7, -131, -207, -290, -416, -546, -529, -556, -617, -602, -563, -581,
      -576, -415, -421, -470, -327, -255, -263, -259, -226, -45, -63, -66, 162, 126, 203, 501,
      547, 622, 763, 948, 1085, 1067, 1166, 1394, 1306, 1220, 1218, 1156, 942, 923, 772, 334,
      165, -71, -302, -593, -1058, -1125, -1285, -1823, -1798, -1953, -2131, -1994, -2095, -2022, -1925, -1788,
      -1318, -1089, -1005, -566, -70, 64, 326, 806, 1074, 1211, 1428, 1421, 1637, 1580, 1724, 1952,
      1448, 1420, 1758, 1468, 1334, 1411, 1247, 1254, 923, 900, 885, 487, 396, 326, -261, -633,
      -600, -863, -1370, -1588, -1723, -1958, -2139, -2233, -2061, -2039, -2127, -1591, -1620, -1560, -864, -553,
      -379, -94, 147, 620, 765, 883, 1314, 1236, 1273, 1422, 1457, 1313, 1355, 1380, 1156, 925,
      811, 772, 692, 349, 240, 221, -126, -131, -148, -352, -336, -427, -404, -466, -605, -433,
      -346, -556, -519, -454, -491, -501, -450, -391, -490, -453, -365, -305, -318, -172, 1, -16,
      -7, 245, 317, 351, 469, 497, 516, 467, 498, 516, 337, 290, 282, 117, 1, -32,
      -78, -171, -242, -209, -248, -272, -208, -169, -158, -148, -60, -41, -41, 22, 59, 45,
      59, 54, 65, 43, 39, 47, 13, 5, 6, -2, -6, -7, -8, -5, -9, -1]
  | 6 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 2, 9, 18, 22, 25, 34, 46, 49, 49, 41, 26, 5, -10, -38, -80,
      -120, -146, -196, -256, -269, -263, -271, -266, -234, -188, -97, 10, 148, 222, 326, 493,
      588, 636, 720, 771, 777, 709, 629, 570, 477, 394, 241, 29, -182, -284, -398, -636,
      -780, -902, -1006, -1091, -1245, -1228, -1156, -1195, -1137, -1177, -1171, -896, -733, -620, -555, -373,
      -75, 230, 380, 681, 1026, 1201, 1374, 1540, 1656, 1971, 2196, 2100, 2086, 2030, 2221, 2432,
      2140, 1924, 1931, 1613, 1333, 1038, 480, 204, -327, -1056, -1648, -2363, -2646, -2853, -3614, -4267,
      -4334, -4489, -4460, -4388, -4298, -3973, -3386, -3083, -2378, -1652, -914, 328, 660, 966, 1970, 2663,
      3330, 3771, 3632, 4079, 4412, 4443, 4701, 4590, 4442, 4506, 4118, 3406, 3296, 3063, 2497, 1863,
      695, 196, -31, -794, -1386, -1932, -2859, -2921, -3366, -4061, -4133, -4321, -4487, -4572, -5030, -4780,
      -3983, -3918, -3555, -3229, -2941, -2069, -1262, -779, -107, 586, 1226, 2005, 2378, 2982, 4002, 4212,
      4185, 4422, 4246, 4385, 4428, 3618, 3212, 2521, 2045, 1753, 980, 386, 166, -410, -919, -1227,
      -1515, -1566, -1656, -1995, -2237, -2178, -2202, -1929, -1925, -2064, -1745, -1626, -1547, -1289, -1164, -874,
      -603, -627, -404, -104, 128, 517, 616, 637, 840, 1059, 1150, 1241, 1168, 1188, 1148, 1019,
      956, 939, 848, 737, 625, 383, 292, 219, 47, -118, -343, -490, -524, -683, -721, -707,
      -748, -674, -628, -553, -433, -309, -168, -106, -31, 59, 159, 223, 264, 296, 290, 265,
      264, 202, 170, 126, 58, 18, -34, -48, -51, -61, -60, -58, -52, -26, -15, -3]
  | 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 11, 18, 23,
      28, 38, 38, 35, 32, 11, -6, -29, -52, -86, -135, -149, -166, -202, -177, -158,
      -140, -108, -66, 6, 37, 126, 225, 247, 286, 368, 420, 420, 412, 448, 380, 318,
      289, 192, 112, -6, -53, -165, -342, -331, -353, -450, -495, -557, -571, -612, -668, -597,
      -641, -642, -563, -541, -527, -411, -190, -102, -52, 45, 241, 394, 494, 571, 703, 691,
      806, 982, 950, 1064, 1170, 1184, 1160, 1042, 1124, 1283, 1003, 869, 777, 497, 396, 158,
      -77, -441, -768, -963, -1321, -1775, -1962, -1954, -2264, -2614, -2504, -2377, -2314, -1887, -1800, -1481,
      -1212, -808, -154, -77, 279, 938, 1020, 1104, 1473, 1760, 2119, 2152, 2190, 2258, 2243, 2366,
      2457, 2227, 1797, 1887, 1722, 1288, 1088, 885, 652, 316, -256, -475, -605, -1074, -1044, -1507,
      -2034, -2001, -2045, -2207, -2273, -2401, -2153, -2115, -2346, -2000, -1748, -1574, -1353, -1098, -976, -580,
      79, 426, 708, 901, 1371, 1916, 1895, 2078, 2518, 2253, 2225, 2166, 1836, 1820, 1550, 1393,
      990, 451, 364, 340, -130, -408, -486, -659, -855, -902, -961, -1023, -954, -1014, -965, -1076,
      -1016, -694, -772, -880, -731, -667, -556, -416, -383, -156, -93, -21, 182, 196, 303, 501,
      529, 454, 480, 555, 637, 563, 522, 514, 513, 445, 435, 412, 248, 229, 162, 5,
      -75, -142, -159, -235, -393, -362, -365, -423, -367, -347, -318, -281, -200, -127, -109, -27,
      72, 108, 107, 152, 202, 182, 161, 166, 108, 82, 66, 42, 13, -22, -19, -30,
      -55, -42, -29, -31, -22, -19, -11, -7, -2, 3, 1, 1, 6, 6, 3, 1]
  | 8 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2,
      5, 11, 13, 15, 26, 34, 33, 34, 27, 19, 8, -1, -14, -48, -72, -82,
      -122, -159, -158, -168, -190, -190, -177, -157, -117, -64, 8, 37, 111, 242, 296, 352,
      456, 503, 537, 553, 559, 567, 551, 511, 434, 304, 174, 119, -36, -254, -368, -576,
      -743, -841, -1045, -1093, -1140, -1244, -1213, -1248, -1164, -932, -861, -751, -567, -413, -175, 140,
      267, 471, 745, 840, 1012, 1182, 1263, 1544, 1564, 1501, 1687, 1649, 1770, 2006, 1790, 1715,
      1801, 1572, 1498, 1319, 929, 752, 215, -376, -666, -1248, -1669, -1945, -2679, -3213, -3334, -3635,
      -3742, -3756, -3945, -3750, -3448, -3405, -2684, -2194, -1800, -877, -582, -29, 1001, 1476, 2235, 2782,
      2836, 3498, 3932, 4035, 4397, 4471, 4266, 4247, 3943, 3532, 3518, 2965, 2388, 1991, 944, 550,
      424, -436, -843, -1252, -1994, -2079, -2512, -2852, -2828, -3364, -3666, -3620, -4128, -4013, -3580, -3826,
      -3732, -3483, -3267, -2665, -2126, -1643, -892, -443, 80, 1077, 1583, 2155, 3136, 3327, 3506, 3984,
      3962, 4243, 4156, 3621, 3518, 2860, 2358, 2185, 1555, 997, 629, 12, -439, -743, -1034, -1217,
      -1439, -1868, -1974, -1946, -2143, -1918, -1873, -1974, -1747, -1691, -1490, -1180, -1119, -829, -631, -683,
      -386, -119, -15, 197, 308, 377, 498, 609, 781, 915, 863, 940, 988, 919, 944, 1060,
      981, 869, 825, 688, 583, 441, 294, 159, -141, -322, -396, -621, -692, -714, -790, -794,
      -770, -641, -536, -440, -277, -168, -83, 15, 139, 213, 247, 306, 306, 273, 269, 228,
      202, 136, 77, 46, -14, -37, -44, -60, -60, -60, -53, -36, -26, -7]
  | 9 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 1, 3, 5, 7, 14, 18, 19, 19, 17, 13, 9,
      4, -4, -19, -27, -30, -47, -58, -63, -67, -74, -82, -88, -94, -97, -93, -88,
      -81, -51, -8, 48, 81, 139, 224, 291, 333, 367, 417, 439, 431, 426, 383, 258,
      216, 138, -5, -158, -240, -335, -514, -640, -667, -728, -774, -717, -686, -673, -577, -364,
      -313, -292, -125, 0, 11, -9, 87, 173, 127, 185, 269, 206, 304, 561, 644, 653,
      727, 977, 1016, 1013, 1139, 1259, 1153, 1086, 1054, 887, 710, 667, 483, 2, -272, -447,
      -617, -1007, -1320, -1424, -1648, -1890, -1881, -1960, -2008, -1888, -1836, -1790, -1795, -1492, -992, -816,
      -641, -260, 244, 513, 899, 1348, 1645, 1764, 1992, 2052, 2016, 1950, 2107, 2018, 1389, 1289,
      1363, 1191, 949, 852, 670, 459, 285, 394, 207, -100, -46, -163, -649, -941, -838, -982,
      -1445, -1686, -1854, -2084, -2246, -2129, -2105, -2196, -2039, -1514, -1442, -1181, -479, 1, 233, 421,
      820, 1171, 1368, 1593, 1765, 1507, 1526, 1644, 1627, 1408, 1334, 1306, 1018, 724, 598, 544,
      365, 72, -88, -275, -494, -451, -453, -647, -733, -751, -637, -726, -742, -537, -476, -559,
      -508, -403, -375, -293, -175, -153, -319, -263, -148, -133, -192, -76, 21, -19, 47, 270,
      366, 427, 552, 601, 573, 567, 658, 616, 399, 315, 243, 72, -61, -112, -196, -328,
      -380, -361, -413, -416, -308, -254, -237, -188, -65, -21, 24, 103, 139, 124, 137, 140,
      124, 88, 78, 57, 3, -12, -14, -16, -19, -19, -22, -21, -16, -2]
  | 10 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 12, 16, 20, 20,
      21, 24, 30, 32, 15, 5, -11, -43, -46, -67, -89, -123, -143, -150, -166, -157,
      -112, -110, -77, -36, 14, 72, 131, 226, 242, 277, 320, 347, 361, 348, 353, 341,
      237, 206, 136, 68, 43, -44, -99, -215, -289, -245, -300, -351, -378, -389, -453, -486,
      -479, -454, -490, -482, -510, -514, -493, -377, -251, -312, -220, -83, 24, 99, 237, 343,
      537, 563, 694, 830, 832, 1054, 1197, 1116, 1099, 1137, 1192, 1125, 969, 931, 806, 531,
      360, 155, -45, -345, -407, -833, -1220, -1280, -1420, -1507, -1781, -1904, -1742, -1792, -1781, -1454,
      -1492, -1183, -940, -768, -631, -425, -34, 237, 285, 348, 679, 894, 926, 1160, 1333, 1379,
      1540, 1576, 1521, 1664, 1661, 1870, 1617, 1253, 1350, 1366, 1053, 883, 611, 290, 135, -265,
      -409, -765, -986, -1075, -1319, -1719, -1702, -1543, -1621, -1756, -1689, -1617, -1496, -1343, -1228, -920,
      -853, -569, -216, -351, 38, 475, 660, 717, 738, 911, 1128, 1099, 1193, 1156, 998, 995,
      978, 873, 674, 780, 632, 423, 246, 194, 253, 147, -54, -77, -207, -282, -212, -333,
      -409, -422, -457, -496, -631, -625, -484, -478, -571, -510, -474, -370, -253, -134, -102, -70,
      51, 120, 172, 199, 312, 335, 240, 238, 306, 280, 306, 247, 190, 141, 92, 132,
      65, -8, 4, -18, -69, -105, -75, -61, -88, -81, -83, -100, -78, -51, -28, -54,
      -35, -6, -20, -2, 20, 31, 27, 16, 13, 12, 11, 22, 11, 0, -4, -2]
  | 11 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 5, 6,
      8, 9, 12, 16, 22, 29, 23, 18, 19, 6, 0, -17, -42, -68, -97, -110,
      -125, -152, -149, -156, -159, -129, -89, -33, 13, 67, 115, 184, 263, 344, 394, 413,
      432, 452, 408, 387, 340, 243, 167, 26, -97, -189, -278, -335, -427, -561, -572, -564,
      -597, -549, -524, -526, -490, -464, -416, -315, -249, -147, -151, -234, -85, 67, 107, 150,
      229, 208, 353, 478, 584, 738, 786, 908, 1012, 924, 1111, 1332, 1160, 1118, 974, 850,
      841, 677, 469, 241, -107, -335, -496, -949, -1118, -1154, -1541, -1856, -2003, -2116, -1951, -1905,
      -2008, -1777, -1793, -1443, -924, -769, -520, 32, 164, 406, 766, 1014, 1546, 1569, 1439, 1645,
      1673, 1709, 2031, 1716, 1441, 1492, 1372, 1316, 1157, 998, 1073, 929, 392, 491, 450, 95,
      183, -252, -756, -845, -1013, -1198, -1415, -1945, -1756, -1907, -2313, -2070, -1852, -1886, -1663, -1513,
      -1522, -1007, -609, -160, 68, 52, 561, 1091, 1027, 1302, 1649, 1478, 1593, 1578, 1466, 1515,
      1402, 1257, 1093, 624, 590, 803, 277, 109, 7, -193, -289, -383, -520, -472, -583, -607,
      -539, -725, -654, -394, -438, -631, -502, -510, -408, -389, -478, -311, -365, -387, -183, -186,
      -167, 75, 98, 82, 157, 305, 496, 456, 430, 518, 555, 457, 548, 467, 310, 277,
      231, 86, -42, -88, -116, -214, -350, -284, -265, -320, -260, -206, -233, -163, -83, -45,
      -27, -8, 93, 77, 36, 93, 114, 84, 65, 75, 36, 14, 27, 25, -16, -22,
      -14, -3, -30, -9, 9, -15, -8, -4, -1, 3, 5, 4, -2, -9, 3, 1]
  | 12 => [0, 0, 0, 0, 0, 0, 1, 5, 7, 11, 17, 23, 28, 29, 32, 34,
      22, 16, -1, -36, -56, -75, -100, -140, -170, -172, -190, -194, -152, -133, -109, -49,
      29, 75, 143, 281, 356, 378, 440, 511, 541, 515, 524, 482, 321, 274, 214, 31,
      -96, -182, -283, -473, -621, -608, -664, -760, -784, -826, -893, -854, -711, -686, -699, -551,
      -425, -322, -249, -57, 229, 273, 337, 537, 618, 818, 1056, 1096, 1110, 1120, 1282, 1442,
      1337, 1316, 1432, 1298, 1070, 1003, 970, 858, 699, 422, 58, -246, -449, -523, -932, -1636,
      -1784, -2005, -2525, -2673, -2758, -2849, -2920, -3044, -2755, -2533, -2192, -1396, -1105, -1058, -411, 486,
      945, 1327, 1907, 2301, 2558, 2783, 3059, 3371, 3269, 3390, 3372, 2610, 2532, 2785, 2421, 1955,
      1373, 1025, 833, 327, 39, -206, -886, -1299, -1562, -2121, -2444, -2319, -2477, -2943, -3303, -3298,
      -2850, -2760, -2879, -2569, -2491, -2433, -1768, -1482, -1234, -639, -248, 166, 392, 825, 1870, 2263,
      2210, 2570, 2837, 2988, 3271, 3415, 3185, 2849, 2691, 2442, 2008, 1460, 1332, 998, -74, -562,
      -680, -1126, -1307, -1564, -1947, -2117, -2164, -1823, -1756, -1919, -1631, -1378, -1469, -1343, -940, -696,
      -603, -492, -424, -267, -23, 240, 455, 368, 404, 711, 733, 742, 906, 967, 968, 870,
      801, 908, 872, 811, 778, 519, 337, 345, 316, 142, -49, -141, -237, -392, -461, -450,
      -485, -616, -635, -628, -694, -586, -462, -445, -420, -333, -137, -35, 18, 185, 261, 263,
      325, 377, 367, 332, 349, 300, 178, 135, 124, 74, -3, -35, -62, -125, -130, -104,
      -119, -111, -88, -71, -60, -37, 2, 14, 12, 18, 19, 19, 23, 20, 11, 2]
  | 13 => [0, 0, 0, 0, 0, 5, 6, 10, 17, 18, 24, 23, 23, 25, 8, 10,
      6, -22, -26, -52, -73, -96, -125, -119, -153, -171, -149, -152, -132, -96, -22, 28,
      69, 182, 245, 306, 379, 421, 483, 418, 446, 479, 341, 317, 250, 147, 42, -103,
      -138, -254, -439, -429, -523, -640, -687, -623, -645, -753, -650, -606, -615, -599, -514, -379,
      -443, -387, -111, -166, -77, 241, 317, 415, 527, 793, 1017, 959, 1121, 1383, 1253, 1261,
      1504, 1408, 1286, 1264, 1317, 1043, 819, 783, 696, 280, -148, -153, -490, -1080, -1115, -1387,
      -1968, -2050, -2319, -2361, -2667, -2842, -2339, -2584, -2682, -2113, -1784, -1573, -1149, -584, -153, 125,
      770, 1345, 1587, 1756, 2216, 2705, 2236, 2620, 3015, 2725, 2687, 2595, 2598, 2513, 2086, 2223,
      2002, 1111, 1215, 1061, 383, -113, -251, -601, -1268, -1710, -1799, -2034, -2652, -2704, -2691, -3177,
      -3279, -2699, -2816, -3008, -2480, -2166, -1840, -1788, -1218, -459, -508, -207, 695, 649, 1007, 1709,
      1935, 2062, 2036, 2653, 2803, 2528, 2600, 2772, 2421, 1939, 1966, 1752, 1073, 920, 663, 63,
      -236, -557, -424, -917, -1407, -1060, -1307, -1530, -1414, -1348, -1383, -1416, -1307, -1080, -1218, -1060,
      -726, -693, -812, -600, -217, -292, -148, 102, 247, 295, 420, 664, 771, 671, 876, 993,
      698, 761, 862, 748, 571, 457, 478, 340, 142, 212, 125, -122, -110, -127, -226, -378,
      -287, -278, -442, -428, -370, -337, -386, -332, -200, -257, -219, -44, -67, -19, 46, 123,
      151, 98, 202, 214, 159, 165, 154, 117, 69, 66, 58, -11, -19, -20, -46, -52,
      -58, -27, -44, -41, -14, -19, -10, 0, 0, 4, 2, 8, 10, 1, 4, 1]
  | 14 => [0, 0, 0, 0, 0, 0, 1, 2, 2, 4, 6, 13, 17, 21, 27, 26,
      23, 17, 11, 10, -16, -42, -58, -97, -112, -123, -137, -163, -183, -145, -117, -125,
      -51, 27, 52, 116, 224, 305, 347, 447, 529, 488, 447, 531, 522, 359, 294, 253,
      37, -140, -184, -342, -545, -650, -726, -915, -1089, -958, -858, -1037, -988, -785, -769, -548,
      -278, -97, 6, 157, 469, 595, 631, 976, 1183, 1016, 992, 1138, 1161, 1176, 1268, 1075,
      922, 863, 888, 960, 696, 696, 803, 384, 211, 238, 61, 41, -322, -923, -1207, -1558,
      -1698, -1842, -2377, -2799, -2858, -3057, -3007, -2831, -2633, -2182, -2016, -1951, -1207, -343, 195, 1048,
      1364, 1560, 2396, 3053, 3511, 3815, 3696, 4044, 3904, 3306, 3642, 3463, 2893, 2617, 1726, 906,
      722, 577, 69, -741, -1571, -1816, -2112, -2596, -2530, -2529, -3177, -3073, -3138, -3463, -2697, -2349,
      -2434, -2599, -2835, -2251, -1616, -1670, -1176, -1080, -1171, -400, 116, 426, 1298, 1920, 2104, 2363,
      2672, 3415, 4106, 4085, 4028, 3793, 3403, 3527, 3430, 2514, 2134, 1466, 395, -156, -827, -1215,
      -1422, -2227, -2760, -3042, -3229, -2606, -2513, -2695, -2558, -2381, -2092, -1592, -1252, -985, -592, -481,
      -430, -28, 320, 680, 898, 674, 737, 861, 958, 1313, 1106, 928, 1067, 928, 826, 959,
      993, 973, 812, 608, 552, 452, 535, 576, 264, -83, -70, -163, -355, -410, -502, -761,
      -933, -994, -1013, -1021, -976, -807, -857, -860, -478, -226, -95, 133, 300, 398, 482, 631,
      733, 641, 632, 624, 447, 301, 271, 227, 55, -39, -102, -203, -243, -217, -211, -224,
      -220, -146, -123, -97, -14, 17, 25, 30, 35, 42, 43, 43, 35, 8]
  | 15 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3,
      6, 9, 14, 19, 23, 28, 31, 28, 29, 18, 9, -5, -18, -36, -68, -89,
      -107, -137, -153, -169, -184, -186, -179, -140, -143, -84, -14, 36, 111, 175, 277, 365,
      415, 505, 527, 553, 623, 582, 582, 527, 461, 387, 233, 111, -59, -168, -355, -610,
      -777, -900, -1010, -1114, -1246, -1230, -1301, -1265, -1055, -1091, -923, -678, -514, -415, -231, 87,
      393, 470, 649, 892, 946, 1151, 1402, 1447, 1401, 1639, 1756, 1657, 1695, 1888, 2046, 1860,
      1655, 1664, 1543, 1203, 1289, 739, 41, -169, -629, -1115, -1740, -2158, -2390, -3040, -3653, -3596,
      -3823, -3875, -3808, -3793, -3874, -3453, -2688, -2333, -1787, -1364, -508, 299, 532, 1413, 2353, 2676,
      3276, 3542, 3664, 4278, 4410, 4765, 4540, 3950, 3966, 4017, 3330, 2780, 2644, 1936, 1193, 507,
      120, -261, -676, -1218, -1583, -2515, -2757, -2252, -2899, -3573, -3539, -3754, -4034, -4078, -4092, -3656,
      -3808, -3691, -3043, -3176, -2538, -1328, -802, -726, 33, 1002, 1688, 2230, 2921, 3542, 3744, 3803,
      4194, 4255, 3781, 4248, 3746, 2759, 2367, 2072, 1833, 1233, 448, 154, -361, -924, -932, -1246,
      -1622, -1763, -1850, -2155, -2265, -2036, -1821, -1728, -2004, -1793, -1377, -1304, -1096, -749, -749, -619,
      -369, -232, -23, 40, 399, 558, 326, 427, 867, 888, 908, 993, 994, 936, 956, 1133,
      1052, 888, 869, 835, 542, 321, 402, 217, -169, -321, -462, -641, -721, -741, -726, -878,
      -808, -583, -592, -497, -268, -110, -95, -4, 151, 212, 237, 333, 327, 265, 236, 260,
      203, 109, 108, 54, -20, -45, -48, -51, -55, -55, -46, -53, -31, -4]
  | 16 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 7, 20, 25, 29, 33, 33, 31, 31, 35, 12, -25,
      -39, -70, -116, -128, -136, -160, -192, -174, -145, -151, -90, -7, 12, 41, 134, 218,
      247, 298, 385, 365, 332, 361, 356, 295, 237, 237, 121, -27, -36, -42, -101, -151,
      -195, -232, -313, -304, -228, -326, -379, -395, -458, -536, -549, -477, -481, -566, -578, -510,
      -441, -304, -167, -89, -89, 67, 250, 370, 527, 656, 826, 847, 800, 964, 1152, 1169,
      1229, 1131, 1012, 991, 978, 1057, 821, 550, 469, 246, -136, -266, -339, -646, -1085, -1375,
      -1573, -1729, -1668, -1676, -1789, -2074, -1840, -1451, -1476, -1219, -856, -759, -637, -485, -215, 164,
      294, 589, 598, 478, 840, 1264, 1395, 1373, 1526, 1595, 1684, 1731, 1849, 1989, 1902, 1648,
      1480, 1162, 1040, 1200, 759, 243, -219, -501, -540, -795, -1140, -1202, -1474, -1733, -1693, -1779,
      -1647, -1536, -1543, -1657, -1715, -1470, -1019, -856, -980, -741, -449, -319, -6, 380, 509, 779,
      866, 942, 1044, 1103, 1547, 1504, 1090, 1034, 1083, 994, 973, 825, 647, 437, 303, 266,
      139, 74, 68, 6, -338, -430, -291, -311, -367, -528, -691, -684, -680, -673, -599, -681,
      -600, -510, -537, -439, -257, -71, 24, 1, 21, 182, 261, 326, 342, 306, 264, 282,
      294, 251, 257, 248, 220, 125, 61, 145, 175, 88, 63, 10, -38, -21, -25, -33,
      -111, -123, -97, -152, -171, -117, -85, -105, -101, -64, -50, -25, 27, 30, 26, 30,
      57, 57, 37, 54, 47, 20, 8, 0, 0, 3, 0, -4, -17, -16, -6, -2]
  | 17 => [0, 0, 0, 0, 0, 1, 7, 11, 15, 17, 17, 20, 24, 30, 30, 19,
      9, -5, -30, -42, -58, -83, -122, -150, -173, -190, -184, -168, -161, -157, -97, -15,
      44, 136, 253, 315, 382, 456, 535, 575, 585, 622, 544, 415, 360, 301, 154, 1,
      -119, -291, -489, -607, -674, -779, -882, -939, -968, -1081, -997, -827, -805, -782, -722, -586,
      -426, -267, -47, 138, 173, 363, 585, 731, 938, 1195, 1326, 1315, 1358, 1499, 1681, 1653,
      1615, 1595, 1415, 1285, 1309, 1184, 945, 788, 480, 170, -258, -490, -566, -1052, -1677, -2017,
      -2441, -2772, -2847, -3059, -3294, -3590, -3509, -3267, -3117, -2758, -2080, -1680, -1494, -757, 111, 790,
      1515, 2108, 2471, 2868, 3283, 3946, 4113, 3894, 4166, 3997, 3570, 3429, 3379, 3125, 2664, 2034,
      1547, 1020, 576, 422, -113, -993, -1562, -1814, -2380, -2700, -2909, -3176, -3509, -3961, -3967, -3714,
      -3683, -3467, -3244, -3478, -3149, -2452, -1892, -1440, -1160, -596, -15, 342, 1010, 1872, 2231, 2622,
      3030, 3256, 3462, 3906, 4226, 4055, 3682, 3405, 3391, 2880, 2326, 2064, 1336, 467, -19, -588,
      -1049, -1399, -1722, -2028, -2638, -2721, -2374, -2332, -2382, -2244, -2117, -2054, -1755, -1392, -1142, -987,
      -784, -570, -426, -279, 178, 419, 345, 478, 634, 820, 989, 1087, 1176, 1165, 1086, 1190,
      1175, 1069, 1097, 1025, 802, 560, 463, 436, 305, 108, -39, -206, -381, -432, -449, -586,
      -709, -710, -780, -814, -770, -652, -568, -595, -489, -316, -214, -49, 114, 182, 234, 309,
      417, 422, 406, 441, 405, 309, 237, 207, 140, 60, 24, -42, -113, -130, -128, -129,
      -141, -125, -95, -93, -62, -23, -3, 12, 15, 16, 17, 20, 27, 22, 10, 4]
  | 18 => [1, 4, 9, 16, 23, 27, 29, 28, 31, 36, 29, 16, -8, -41, -68, -93,
      -112, -136, -170, -189, -214, -231, -205, -167, -129, -90, -31, 43, 140, 269, 392, 486,
      553, 635, 705, 710, 734, 731, 608, 478, 308, 145, 5, -175, -339, -583, -855, -987,
      -1085, -1210, -1262, -1301, -1357, -1373, -1297, -1151, -938, -755, -597, -407, -285, 37, 437, 626,
      817, 993, 1123, 1389, 1596, 1793, 2039, 2014, 2020, 2066, 1994, 2066, 2157, 1921, 1604, 1286,
      1013, 920, 618, 207, -143, -680, -1248, -1519, -1963, -2402, -2693, -3337, -3884, -4231, -4423, -4179,
      -4189, -4451, -4141, -3903, -3443, -2471, -1779, -1043, -228, 490, 1355, 2331, 3248, 4352, 4952, 4998,
      5451, 5905, 6014, 6261, 5980, 5239, 4864, 4152, 3666, 3198, 2245, 1678, 839, -463, -1040, -1438,
      -2096, -2562, -3505, -4384, -4743, -5060, -5141, -5145, -5590, -5691, -5407, -5499, -4998, -4236, -3819, -3311,
      -2969, -2572, -1407, -470, 315, 1273, 1501, 2172, 3301, 3931, 4623, 5232, 5382, 5645, 5564, 5476,
      5807, 5586, 5046, 4478, 3564, 2717, 2372, 1620, 574, -362, -1456, -2161, -2810, -3505, -3629, -3938,
      -4497, -4439, -4492, -4253, -3549, -3205, -2953, -2724, -2377, -1689, -1087, -767, -282, 33, 174, 553,
      929, 1189, 1547, 1676, 1610, 1696, 1725, 1972, 2135, 1908, 1801, 1735, 1555, 1527, 1419, 1183,
      1008, 646, 349, 129, -122, -231, -377, -715, -975, -1069, -1119, -1123, -1156, -1200, -1220, -1200,
      -1129, -944, -812, -672, -453, -356, -202, 56, 280, 469, 552, 600, 683, 691, 717, 724,
      623, 518, 414, 300, 170, 84, 23, -68, -161, -228, -253, -259, -250, -214, -200, -184,
      -125, -82, -36, 6, 32, 47, 41, 40, 46, 43, 39, 27, 8, -2, -5, -2]
  | 19 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 4, 7, 8, 9,
      8, 8, 10, 10, 14, 18, 12, 8, 5, -2, -11, -24, -34, -68, -92, -111,
      -134, -139, -139, -135, -129, -112, -56, -12, 29, 115, 154, 195, 247, 299, 344, 368,
      397, 392, 341, 322, 315, 251, 168, 93, 13, -131, -204, -250, -333, -385, -475, -527,
      -576, -616, -547, -557, -651, -619, -621, -596, -519, -461, -324, -274, -204, -67, 90, 231,
      424, 540, 553, 629, 795, 907, 1004, 1057, 1067, 1169, 1087, 1141, 1267, 1181, 1142, 1028,
      751, 635, 524, 375, 191, -295, -557, -735, -1094, -1315, -1472, -1758, -2071, -2215, -2350, -2337,
      -2223, -2048, -1934, -1877, -1697, -1040, -699, -485, 49, 201, 474, 835, 1079, 1465, 1676, 1771,
      2022, 1891, 1989, 2402, 2433, 2262, 2086, 1963, 1804, 1734, 1514, 1281, 1011, 521, 325, 55,
      -334, -365, -587, -1225, -1474, -1767, -1767, -1769, -2114, -2180, -2238, -2392, -2165, -1962, -1974, -1676,
      -1531, -1425, -1257, -925, -403, -1, 108, 324, 819, 1083, 1454, 1879, 1881, 1918, 2048, 1950,
      1952, 1825, 1715, 1692, 1060, 795, 767, 544, 379, 181, -157, -383, -509, -531, -601, -774,
      -818, -823, -918, -1046, -816, -743, -798, -762, -841, -759, -609, -534, -393, -392, -389, -157,
      -80, -5, 196, 297, 365, 342, 359, 455, 535, 519, 530, 449, 391, 429, 464, 393,
      322, 297, 204, 130, 39, 16, -17, -156, -229, -261, -338, -298, -272, -294, -296, -293,
      -204, -171, -150, -56, -6, 14, 36, 89, 114, 123, 151, 140, 96, 87, 76, 68,
      24, 4, 0, -36, -36, -28, -25, -18, -17, -16, -13, -11, 5, 7, 4, 2]
  | 20 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 2, 5, 9, 11, 12, 15, 17, 16, 21, 14, 14, 9, -2, -14, -33,
      -41, -54, -84, -97, -113, -126, -115, -127, -115, -114, -56, -10, 19, 77, 124, 177,
      230, 259, 306, 308, 331, 352, 271, 288, 270, 220, 148, 49, 14, -63, -107, -169,
      -295, -360, -375, -407, -481, -519, -440, -485, -550, -508, -557, -462, -410, -355, -381, -364,
      -195, -20, -15, 99, 299, 336, 411, 522, 668, 769, 897, 900, 839, 835, 1048, 1211,
      1085, 938, 936, 914, 727, 747, 538, 312, 187, -188, -411, -702, -806, -854, -1269, -1702,
      -1718, -1831, -1760, -1865, -1897, -1880, -1782, -1551, -1419, -997, -746, -336, -118, -193, 203, 782,
      1048, 1249, 1120, 1234, 1571, 1594, 1918, 1957, 1808, 1844, 1850, 1641, 1553, 1761, 1581, 1167,
      613, 533, 534, 353, 12, -204, -780, -1030, -919, -1258, -1513, -1503, -1617, -1938, -2156, -2125,
      -1609, -1661, -1695, -1524, -1680, -1348, -811, -550, -513, -303, 42, 249, 446, 874, 1341, 1481,
      1340, 1420, 1591, 1551, 1974, 1712, 1309, 1109, 956, 994, 781, 493, 450, 193, -148, -222,
      -295, -282, -382, -505, -759, -842, -756, -628, -563, -797, -790, -667, -725, -667, -481, -420,
      -405, -427, -409, -239, -143, 117, 217, 77, 93, 334, 387, 426, 453, 464, 393, 318,
      406, 399, 366, 343, 317, 170, 73, 181, 161, 5, -44, -116, -177, -216, -217, -169,
      -257, -248, -192, -244, -211, -129, -57, -76, -69, -11, 12, 37, 94, 100, 89, 70,
      93, 83, 54, 70, 42, 8, -11, -16, -11, -11, -14, -13, -24, -16, -6, -2]
  | 21 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 4, 7, 9,
      10, 10, 16, 18, 16, 15, 14, 4, -11, -16, -21, -46, -65, -65, -86, -93,
      -86, -76, -97, -94, -51, -33, -40, 4, 65, 74, 80, 149, 189, 185, 256, 294,
      271, 235, 286, 324, 210, 165, 221, 130, 3, -13, -26, -141, -227, -243, -381, -555,
      -515, -438, -597, -761, -609, -574, -687, -569, -406, -380, -336, -178, -71, -80, 82, 446,
      399, 254, 529, 788, 732, 800, 958, 1015, 965, 988, 1109, 1012, 965, 1181, 1058, 574,
      547, 775, 547, 204, -23, -222, -468, -826, -942, -1106, -1586, -1605, -1650, -2160, -2192, -1857,
      -1702, -1925, -2060, -1709, -1273, -1198, -917, -470, -398, -139, 527, 675, 812, 1440, 1899, 1937,
      1669, 1946, 2625, 2472, 2212, 2402, 2103, 1802, 2001, 1834, 1314, 1076, 1013, 684, -117, -352,
      40, -367, -1201, -1292, -1457, -1754, -1599, -1594, -2060, -2282, -2141, -1961, -2214, -2383, -1701, -1496,
      -1948, -1649, -1144, -860, -378, -54, 109, 256, 695, 1356, 1508, 1387, 1834, 2179, 1858, 1767,
      2085, 2097, 1986, 1685, 1309, 1096, 889, 907, 733, 47, -196, -115, -406, -702, -736, -712,
      -834, -1113, -1189, -1057, -1064, -976, -838, -1053, -1121, -729, -517, -572, -527, -291, -164, -223,
      -155, 130, 187, 193, 357, 289, 188, 445, 642, 553, 438, 504, 598, 481, 444, 533,
      447, 299, 281, 215, 68, 69, 102, -66, -246, -275, -231, -288, -359, -318, -323, -370,
      -292, -230, -211, -139, -38, -13, -30, 27, 102, 114, 106, 124, 113, 91, 99, 100,
      64, 52, 42, 13, -11, -12, -5, -12, -22, -26, -28, -22, -8, -3, -3, -2]
  | 22 => [0, 0, 0, 0, 0, 3, 8, 11, 16, 22, 24, 24, 29, 29, 25, 11,
      9, -11, -45, -59, -77, -119, -147, -161, -178, -206, -203, -151, -163, -125, -44, 30,
      72, 172, 317, 381, 422, 549, 599, 589, 617, 636, 594, 410, 385, 299, 61, -70,
      -189, -361, -587, -731, -787, -957, -1105, -1077, -1152, -1221, -1208, -1041, -969, -980, -708, -534,
      -345, -192, 107, 389, 527, 730, 1103, 1165, 1291, 1591, 1705, 1737, 1688, 1881, 1893, 1719,
      1631, 1700, 1425, 1165, 1141, 961, 604, 336, 273, -205, -660, -911, -1094, -1653, -2370, -2483,
      -2841, -3468, -3600, -3602, -4055, -4000, -3851, -3361, -3326, -2912, -1872, -1461, -1027, -81, 1021, 1521,
      2222, 3117, 3700, 3939, 4634, 5024, 5126, 4896, 4999, 5130, 4183, 3955, 3830, 3147, 2398, 1732,
      1181, 504, -257, -711, -1246, -2435, -2819, -3083, -3574, -4284, -4228, -4352, -4729, -4831, -4561, -4112,
      -4160, -3848, -3371, -3131, -3028, -1873, -1406, -1266, -622, 150, 859, 1217, 1946, 2993, 3312, 3477,
      4345, 4565, 4632, 5033, 5267, 4879, 4191, 4282, 3852, 3128, 2250, 1842, 984, -303, -852, -1258,
      -2228, -2672, -2897, -3494, -3725, -3805, -3184, -3252, -3339, -2908, -2507, -2363, -1954, -1370, -1117, -932,
      -561, -166, 13, 339, 738, 1031, 916, 986, 1432, 1433, 1462, 1541, 1590, 1442, 1386, 1391,
      1436, 1196, 1102, 1116, 716, 499, 482, 453, 129, -106, -235, -376, -627, -621, -671, -870,
      -1046, -1026, -1020, -1175, -1016, -858, -864, -804, -607, -313, -171, 8, 290, 377, 423, 619,
      695, 683, 637, 663, 566, 382, 338, 263, 154, 26, -33, -126, -217, -231, -204, -244,
      -221, -193, -156, -122, -77, -11, 9, 23, 35, 39, 40, 47, 38, 27, 8, 3]
  | 23 => [0, 0, 0, 0, 3, 4, 5, 11, 15, 18, 24, 30, 29, 22, 22, 22,
      -3, -25, -39, -68, -103, -113, -128, -170, -179, -152, -147, -153, -112, -41, -16, 19,
      140, 211, 246, 352, 426, 433, 463, 545, 553, 431, 363, 358, 244, 74, 5, -100,
      -290, -382, -435, -593, -684, -694, -697, -818, -942, -799, -708, -778, -699, -571, -517, -373,
      -209, -77, 41, 185, 398, 481, 435, 686, 1041, 1014, 982, 1116, 1220, 1365, 1396, 1375,
      1352, 1201, 1170, 1232, 869, 716, 862, 543, 59, -163, -251, -361, -834, -1340, -1547, -2010,
      -2269, -2219, -2643, -3053, -2785, -2664, -2870, -2708, -2207, -1571, -1353, -1287, -545, 26, 438, 1350,
      1658, 1621, 2328, 2866, 3041, 3061, 3210, 3548, 3338, 2672, 2705, 2825, 2377, 2181, 1702, 889,
      778, 815, 408, -158, -894, -1008, -1119, -2012, -2267, -2115, -2547, -2840, -3013, -3291, -3013, -2691,
      -2622, -2618, -2917, -2456, -1602, -1630, -1585, -806, -421, -150, 274, 736, 1444, 1970, 2221, 2499,
      2406, 2607, 3530, 3408, 2791, 2854, 2809, 2546, 2202, 1813, 1591, 1025, 328, -9, -595, -1063,
      -930, -1256, -2083, -2241, -1942, -1838, -1812, -1936, -1729, -1543, -1555, -1230, -1014, -1021, -626, -414,
      -576, -440, -59, 310, 384, 247, 368, 642, 664, 773, 912, 817, 851, 931, 850, 812,
      880, 954, 848, 504, 359, 483, 371, 170, 47, -140, -281, -295, -346, -414, -531, -538,
      -520, -669, -693, -527, -463, -525, -482, -358, -254, -122, 28, 115, 151, 222, 345, 347,
      307, 381, 380, 280, 214, 187, 159, 101, 63, 11, -69, -104, -92, -108, -134, -124,
      -102, -104, -82, -41, -12, 6, 11, 16, 17, 23, 32, 26, 11, 4]
  | 24 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 4, 10, 16, 18, 19,
      24, 32, 31, 19, 8, -13, -39, -42, -63, -100, -126, -127, -130, -131, -106, -65,
      -54, -36, 22, 59, 91, 159, 201, 164, 199, 243, 271, 266, 232, 243, 202, 132,
      140, 79, 6, 13, -67, -147, -198, -186, -155, -197, -292, -332, -314, -399, -369, -362,
      -463, -419, -431, -466, -325, -260, -119, -22, -187, -32, 144, 207, 299, 307, 231, 372,
      456, 513, 701, 671, 740, 879, 715, 729, 1014, 891, 793, 650, 387, 468, 367, 136,
      108, -265, -598, -468, -924, -1144, -941, -1260, -1393, -1558, -1665, -1277, -1075, -1153, -866, -983,
      -883, -308, -191, -277, 109, 82, 37, 427, 321, 858, 1160, 776, 1082, 1132, 1069, 1702,
      1514, 1152, 1302, 1012, 1075, 1140, 771, 816, 850, 236, 138, 215, -208, 49, -263, -893,
      -865, -1008, -1085, -749, -1289, -1358, -1054, -1523, -1344, -1027, -1206, -950, -945, -1246, -693, -508,
      -202, 339, 32, 164, 753, 797, 917, 1203, 965, 949, 986, 696, 894, 901, 632, 783,
      430, 91, 621, 338, 242, 271, -129, -69, -61, -256, -105, -173, -371, -280, -444, -534,
      -302, -286, -491, -447, -600, -528, -246, -378, -240, -156, -290, -67, 26, -10, 188, 159,
      63, 139, 55, 194, 307, 199, 201, 255, 178, 284, 298, 220, 203, 122, 58, 22,
      -28, -66, -26, -134, -194, -123, -158, -122, -60, -118, -83, -84, -68, 16, -18, 31,
      63, 14, 42, 51, 58, 43, 35, 5, -26, -21, -18, -20, -16, -30, -6, -11,
      -1, 29, 10, 20, 16, 3, 7, 3, 2, 3, -8, -4, -6, -5]
  | 25 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      2, 4, 7, 12, 17, 22, 25, 25, 25, 27, 22, 10, -10, -33, -56, -75,
      -91, -109, -136, -147, -143, -150, -129, -81, -56, -29, 13, 66, 126, 185, 257, 298,
      284, 339, 386, 360, 356, 353, 296, 205, 143, 93, 34, -51, -99, -200, -347, -401,
      -358, -448, -518, -527, -604, -639, -651, -592, -507, -532, -489, -396, -424, -274, -12, 34,
      52, 124, 234, 381, 502, 619, 761, 729, 745, 943, 944, 1042, 1233, 1196, 1036, 1017,
      969, 1076, 970, 711, 622, 309, -27, -67, -331, -681, -850, -1268, -1589, -1836, -1983, -1819,
      -1949, -2265, -2178, -2019, -1948, -1475, -1178, -1104, -823, -587, -226, 184, 429, 915, 1220, 950,
      1352, 1736, 1845, 2117, 2156, 1961, 1982, 1937, 2016, 2058, 1646, 1577, 1453, 864, 705, 813,
      473, 200, -177, -682, -803, -1025, -1084, -1146, -1693, -1942, -1809, -2110, -2127, -1819, -1980, -1969,
      -2025, -1960, -1537, -1249, -1046, -627, -662, -409, 285, 608, 886, 1234, 1389, 1535, 1683, 1703,
      2018, 2016, 1732, 1726, 1411, 1115, 1221, 1066, 719, 477, 144, 52, -103, -333, -274, -423,
      -723, -755, -755, -876, -703, -701, -821, -891, -908, -732, -593, -661, -553, -465, -546, -374,
      -207, -138, -12, 71, 95, 147, 193, 348, 477, 385, 415, 475, 431, 468, 519, 478,
      427, 371, 307, 263, 176, 157, 111, -39, -152, -167, -229, -249, -257, -302, -308, -319,
      -281, -220, -192, -141, -74, -52, -22, 33, 79, 100, 108, 110, 106, 98, 86, 87,
      57, 29, 24, 0, -14, -14, -15, -14, -19, -21, -16, -15, -5, 1]
  | 26 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 1, 4, 8, 13, 16, 20, 18, 18, 17,
      13, 9, -3, -18, -31, -48, -55, -61, -73, -71, -77, -65, -62, -56, -39, -26,
      -13, -2, 15, 32, 46, 80, 88, 90, 127, 133, 160, 157, 158, 197, 182, 203,
      199, 172, 190, 180, 136, 104, 46, -2, -76, -167, -260, -339, -363, -456, -503, -571,
      -557, -511, -523, -492, -424, -412, -313, -252, -243, -107, -27, 53, 96, 102, 251, 411,
      442, 512, 582, 610, 748, 821, 860, 886, 962, 959, 890, 838, 803, 873, 649, 421,
      284, 63, -60, -118, -499, -636, -816, -959, -1012, -1261, -1250, -1215, -1364, -1485, -1494, -1444,
      -1287, -1163, -1172, -1140, -907, -659, -365, -103, -11, 412, 602, 673, 995, 1194, 1478, 1584,
      1442, 1453, 1585, 1564, 1737, 1478, 1189, 1130, 1075, 875, 727, 605, 484, 295, -23, -152,
      -193, -287, -434, -639, -1076, -1178, -1077, -1303, -1398, -1538, -1575, -1504, -1616, -1446, -1143, -1064,
      -831, -700, -708, -339, 26, 334, 312, 411, 571, 783, 893, 967, 1086, 1055, 974, 1012,
      901, 881, 1000, 823, 661, 443, 370, 453, 305, 131, 19, -124, -223, -280, -363, -385,
      -413, -457, -509, -580, -512, -378, -295, -402, -395, -347, -296, -249, -186, -199, -177, -182,
      -128, -69, -46, 103, 140, 91, 127, 211, 294, 319, 303, 308, 259, 247, 260, 213,
      156, 110, 84, -7, -86, -66, -89, -115, -143, -144, -144, -134, -90, -55, -71, -37,
      -15, -11, -1, 21, 41, 26, 18, 15, 13, 15, 22, 13, 3, -4, 1]
  | 27 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      1, 4, 8, 13, 18, 24, 30, 32, 34, 31, 23, 7, -5, -24, -43, -72,
      -95, -121, -143, -159, -161, -169, -161, -137, -118, -78, -54, 15, 79, 135, 187, 259,
      316, 373, 399, 450, 462, 450, 477, 462, 418, 354, 357, 262, 92, 11, -69, -228,
      -418, -545, -684, -880, -997, -995, -1181, -1247, -1143, -1089, -1109, -1023, -726, -589, -476, -246,
      81, 192, 442, 737, 866, 876, 1142, 1362, 1279, 1316, 1510, 1647, 1493, 1525, 1694, 1685,
      1584, 1697, 1581, 1233, 1222, 1097, 756, 165, -111, -372, -980, -1559, -1826, -2212, -2755, -3010,
      -3274, -3487, -3665, -3372, -3388, -3364, -3193, -2555, -2070, -1930, -1298, -557, -65, 397, 1072, 1621,
      2159, 2595, 3249, 3450, 3478, 4069, 4415, 4207, 3877, 4077, 3835, 3307, 2868, 2587, 1966, 1205,
      837, 263, -509, -945, -853, -1639, -2276, -2376, -2312, -2769, -3130, -3143, -3242, -3572, -3573, -3289,
      -3653, -3530, -3041, -2851, -2944, -2465, -1570, -1153, -836, -156, 700, 1132, 1799, 2565, 3012, 3164,
      3733, 3992, 3717, 3689, 3679, 3587, 2824, 2360, 2113, 1711, 1095, 769, 291, -231, -562, -737,
      -1026, -1491, -1572, -1617, -1817, -2129, -1962, -1761, -1856, -1820, -1625, -1456, -1367, -1060, -817, -726,
      -645, -253, -59, -125, 94, 405, 463, 377, 559, 672, 705, 713, 889, 807, 719, 863,
      972, 854, 775, 893, 802, 583, 492, 452, 233, 4, -132, -302, -551, -630, -617, -768,
      -825, -740, -637, -615, -514, -323, -223, -138, -5, 111, 154, 238, 311, 319, 270, 281,
      253, 197, 139, 99, 53, -7, -33, -50, -62, -62, -51, -50, -40, -28, -8, -2]
  | 28 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 7, 9,
      11, 11, 8, 8, 6, 7, 4, -9, -15, -17, -24, -23, -30, -30, -39, -39,
      -30, -41, -42, -35, -38, -46, -40, -16, -8, -11, 25, 24, 43, 77, 105, 119,
      124, 175, 196, 187, 228, 249, 250, 257, 232, 205, 150, 125, 72, -52, -142, -250,
      -341, -428, -521, -586, -670, -722, -749, -752, -698, -636, -582, -486, -411, -227, -34, 147,
      300, 444, 628, 786, 913, 1035, 1121, 1135, 1155, 1126, 1077, 1006, 958, 883, 695, 503,
      383, 258, 61, -97, -245, -466, -700, -798, -911, -1073, -1127, -1213, -1322, -1492, -1420, -1298,
      -1362, -1373, -1269, -1256, -1135, -903, -669, -522, -377, -31, 205, 436, 774, 1141, 1327, 1458,
      1722, 1890, 2009, 2169, 2196, 2134, 2005, 1843, 1742, 1450, 1126, 881, 453, -1, -412, -685,
      -965, -1266, -1569, -1753, -1959, -2066, -1915, -1843, -1905, -1790, -1578, -1451, -1216, -923, -606, -465,
      -334, -30, 220, 324, 561, 790, 727, 771, 953, 1049, 1040, 1036, 1148, 1113, 929, 984,
      1055, 855, 790, 771, 572, 321, 286, 247, 59, -150, -258, -354, -586, -642, -599, -755,
      -889, -863, -897, -900, -828, -706, -625, -614, -490, -278, -146, -39, 151, 258, 308, 414,
      508, 578, 567, 566, 595, 504, 385, 387, 333, 193, 97, 48, -61, -165, -169, -168,
      -219, -272, -215, -195, -231, -154, -72, -87, -90, -43, 8, 3, 12, 73, 55, 14,
      41, 72, 33, 11, 48, 33, -10, 0, 22, 4, -13, 9, 13, -20, -7, 12,
      -4, -10, 1, 0, -13, -10, 2, 1, -2, 2, 0, -3, 0, 4, 2]
  | 29 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 7, 13, 18, 25,
      33, 41, 48, 48, 36, 18, -3, -22, -60, -114, -145, -182, -209, -203, -202, -199,
      -178, -136, -70, -40, 41, 149, 164, 215, 304, 378, 431, 481, 514, 492, 468, 491,
      444, 321, 209, 166, 36, -151, -170, -259, -341, -408, -548, -600, -698, -752, -700, -864,
      -971, -879, -910, -888, -779, -619, -454, -376, -291, -76, 151, 280, 513, 519, 484, 773,
      1032, 1111, 1276, 1313, 1471, 1635, 1507, 1730, 1835, 1594, 1581, 1399, 1032, 1085, 908, 603,
      233, -356, -484, -764, -1428, -1748, -1958, -2550, -2878, -2994, -3273, -3123, -2901, -2866, -2700, -2655,
      -2181, -1206, -1269, -914, -233, -212, 348, 913, 1234, 1851, 2137, 2319, 2769, 2759, 3163, 3723,
      3364, 2912, 3053, 2894, 2735, 2682, 2061, 1875, 1521, 897, 865, 332, -299, -243, -998, -1918,
      -1928, -2313, -2379, -2584, -3175, -3099, -3078, -3366, -2939, -2893, -3099, -2629, -2544, -2491, -1953, -1299,
      -740, -258, -201, 475, 1439, 1612, 2200, 2602, 2294, 2652, 2898, 2696, 2859, 2606, 2513, 2373,
      1645, 1677, 1698, 1143, 732, 461, -87, -269, -362, -672, -887, -1114, -1244, -1165, -1420, -1492,
      -1109, -1342, -1466, -1378, -1443, -1202, -990, -968, -777, -735, -591, -158, -96, 5, 285, 307,
      311, 409, 531, 682, 729, 652, 721, 734, 762, 874, 837, 608, 576, 508, 344, 266,
      113, 66, -51, -254, -253, -287, -387, -343, -382, -445, -446, -392, -319, -317, -258, -156,
      -100, -76, 6, 106, 104, 124, 142, 103, 95, 112, 108, 91, 42, 51, 48, 22,
      32, 29, 9, -5, -12, -15, -16, -19, -15, -21, -20, -11, -2, -1]
  | 30 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 1, 3, 8, 15, 20, 24, 33, 39, 40, 39, 34, 14, -8, -25,
      -53, -98, -128, -148, -179, -196, -185, -178, -182, -144, -93, -66, -20, 68, 131, 177,
      250, 344, 398, 436, 504, 536, 523, 522, 516, 438, 324, 253, 177, 27, -145, -238,
      -340, -499, -624, -685, -832, -943, -934, -948, -1025, -1008, -856, -786, -757, -586, -324, -234,
      -109, 111, 251, 314, 483, 626, 627, 665, 877, 1057, 1006, 1067, 1339, 1463, 1442, 1554,
      1651, 1556, 1549, 1557, 1398, 1055, 884, 766, 317, -214, -415, -719, -1348, -1787, -2096, -2434,
      -2802, -2920, -3053, -3223, -3195, -2794, -2598, -2596, -2146, -1508, -1183, -903, -373, 151, 598, 1023,
      1530, 1887, 2107, 2641, 3074, 3051, 3031, 3349, 3320, 2974, 2726, 2700, 2475, 1934, 1620, 1350,
      887, 583, 562, -2, -588, -712, -744, -1248, -1738, -1868, -1968, -2367, -2663, -2627, -2850, -3022,
      -2848, -2855, -3086, -2894, -2353, -2088, -1975, -1496, -685, -268, 125, 870, 1505, 1831, 2323, 2714,
      2668, 2754, 3013, 3053, 2561, 2242, 2210, 2020, 1510, 1248, 1010, 574, 245, 57, -246, -587,
      -698, -778, -1037, -1328, -1241, -1093, -1239, -1324, -1212, -1115, -1124, -1031, -913, -854, -787, -575,
      -442, -487, -342, -30, 72, -25, 102, 261, 319, 343, 482, 523, 496, 596, 739, 714,
      700, 834, 827, 650, 555, 559, 433, 216, 69, -59, -249, -373, -397, -502, -615, -582,
      -504, -525, -502, -351, -245, -200, -112, 12, 61, 119, 209, 242, 205, 215, 218, 165,
      110, 93, 64, 7, -22, -33, -43, -45, -34, -34, -34, -23, -5]
  | 31 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3,
      5, 11, 18, 24, 28, 28, 28, 21, 16, 10, -1, -24, -42, -59, -72, -87,
      -90, -99, -113, -120, -112, -100, -107, -85, -73, -70, -53, 8, 66, 111, 159, 228,
      265, 305, 387, 437, 445, 452, 479, 432, 389, 390, 350, 252, 118, 23, -121, -277,
      -386, -522, -750, -888, -993, -1091, -1148, -1121, -1057, -1097, -1036, -910, -727, -563, -336, -160,
      -51, 144, 459, 677, 870, 1119, 1284, 1421, 1477, 1666, 1788, 1773, 1757, 1647, 1489, 1374,
      1347, 1193, 938, 629, 436, 134, -149, -417, -641, -951, -1391, -1669, -1956, -2099, -2192, -2274,
      -2477, -2600, -2598, -2359, -2252, -2166, -1894, -1708, -1468, -1162, -634, -140, 298, 747, 1149, 1483,
      1992, 2588, 2876, 2949, 3008, 3240, 3116, 3075, 3045, 2821, 2476, 2087, 1740, 1254, 828, 570,
      118, -674, -1086, -1374, -1625, -1986, -2174, -2291, -2582, -2587, -2498, -2420, -2335, -2128, -1959, -1958,
      -1846, -1324, -950, -768, -506, -282, 90, 334, 719, 982, 1097, 1250, 1430, 1489, 1527, 1663,
      1788, 1713, 1492, 1481, 1426, 1373, 1181, 986, 751, 440, 267, 96, -178, -383, -492, -699,
      -916, -1070, -993, -993, -1105, -1085, -1078, -1027, -909, -704, -597, -532, -352, -125, -57, 83,
      276, 399, 398, 381, 491, 469, 462, 494, 424, 323, 282, 284, 237, 120, 108, 95,
      -9, -54, -76, -77, -108, -112, -100, -135, -116, -77, -60, -66, -65, -43, -34, -45,
      -16, -10, -2, 1, -3, 7, 10, 21, 25, 16, 10, 11, 9, 9, 2, 1]
  | 32 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 2, 8, 16, 25, 30, 35, 39, 35, 35, 21, 0, -22,
      -51, -78, -113, -149, -156, -180, -183, -159, -145, -102, -65, -2, 50, 98, 178, 242,
      267, 314, 351, 365, 324, 318, 295, 205, 187, 120, 46, -26, -71, -65, -144, -174,
      -111, -151, -168, -133, -171, -203, -261, -282, -363, -458, -479, -534, -608, -692, -629, -632,
      -648, -579, -479, -435, -268, -160, -28, 138, 266, 559, 726, 856, 1123, 1331, 1413, 1611,
      1675, 1767, 1810, 1709, 1698, 1527, 1329, 1104, 840, 427, 51, -255, -725, -1151, -1560, -1919,
      -2159, -2454, -2723, -2572, -2761, -2589, -2340, -2283, -1991, -1729, -1399, -1098, -901, -586, -201, -113,
      176, 532, 795, 977, 1381, 1638, 1797, 2239, 2414, 2651, 2742, 2833, 3089, 3011, 2860, 2917,
      2658, 2267, 2113, 1532, 1132, 623, 99, -436, -1026, -1634, -1969, -2436, -2913, -3083, -3333, -3480,
      -3582, -3517, -3505, -3232, -3060, -2774, -2296, -1988, -1342, -722, -315, 308, 874, 1315, 1903, 2129,
      2461, 2738, 2664, 2768, 2663, 2559, 2332, 2200, 1898, 1619, 1372, 1133, 875, 593, 317, 197,
      -39, -323, -333, -610, -724, -828, -1020, -1138, -1257, -1335, -1385, -1509, -1568, -1490, -1506, -1398,
      -1232, -1073, -867, -630, -384, -171, 107, 308, 524, 658, 802, 912, 1023, 1020, 1057, 1032,
      982, 969, 827, 749, 628, 459, 318, 152, -19, -141, -287, -370, -471, -549, -554, -575,
      -555, -533, -451, -376, -324, -216, -133, -49, 24, 96, 155, 180, 205, 241, 203, 185,
      158, 121, 79, 37, 20, -11, -32, -36, -40, -44, -34, -27, -17, -14, -4]
  | 33 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 2, 4, 7, 19, 30, 37, 45, 54, 55, 39, 30, 15, -31, -67, -93,
      -149, -210, -239, -235, -267, -272, -195, -161, -134, -20, 108, 171, 240, 390, 480, 466,
      562, 663, 595, 499, 501, 444, 230, 146, 123, -94, -304, -346, -380, -558, -640, -490,
      -545, -716, -579, -500, -594, -611, -480, -472, -670, -601, -377, -441, -489, -224, -108, -204,
      -37, 347, 424, 454, 694, 865, 852, 912, 1322, 1461, 1229, 1381, 1588, 1390, 1359, 1465,
      1384, 1083, 748, 787, 524, -4, -80, -245, -930, -1398, -1468, -1732, -2226, -2468, -2472, -2756,
      -3050, -2826, -2296, -2388, -2161, -1330, -1210, -1046, -274, 392, 686, 711, 1132, 1633, 1369, 1666,
      2312, 2027, 1771, 2123, 2309, 2019, 2097, 2399, 2250, 1708, 1611, 1951, 1579, 1070, 1306, 922,
      5, 1, -147, -693, -1219, -1493, -1615, -2322, -2798, -2350, -2480, -2975, -2627, -2480, -2618, -2341,
      -1761, -1439, -1473, -1240, -634, -325, -276, 450, 1068, 916, 1158, 1761, 1875, 2067, 2259, 2343,
      2236, 1729, 1940, 1984, 1306, 1127, 1127, 644, 252, 152, 119, -174, -493, -463, -569, -881,
      -853, -520, -765, -1014, -737, -760, -904, -833, -700, -667, -878, -867, -599, -736, -671, -275,
      -272, -315, -67, 238, 339, 378, 556, 705, 590, 613, 781, 699, 535, 579, 553, 318,
      276, 313, 216, 64, -28, -19, -125, -264, -190, -217, -325, -273, -258, -269, -274, -216,
      -132, -165, -153, -73, -35, -29, 11, 64, 59, 63, 114, 114, 106, 98, 93, 76,
      24, 26, 21, -13, -17, -20, -25, -22, -22, -13, -13, -10, 2, 2]
  | 34 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3,
      7, 12, 21, 28, 28, 29, 26, 20, 18, 7, -4, -27, -48, -60, -88, -98,
      -99, -119, -128, -129, -121, -112, -101, -67, -62, -30, 32, 85, 127, 177, 265, 295,
      313, 375, 386, 387, 403, 372, 326, 231, 195, 146, -1, -76, -145, -263, -388, -446,
      -495, -542, -569, -558, -553, -519, -415, -300, -284, -275, -163, -138, -151, -148, -172, -198,
      -219, -264, -264, -244, -218, -51, -9, 92, 316, 479, 685, 859, 1031, 1278, 1438, 1492,
      1589, 1595, 1614, 1503, 1356, 1049, 816, 598, 262, -53, -494, -745, -943, -1319, -1513, -1643,
      -1872, -1902, -2011, -2095, -2062, -2027, -1824, -1761, -1632, -1319, -972, -797, -543, -163, 94, 395,
      605, 726, 842, 1069, 1174, 1284, 1190, 1302, 1500, 1519, 1572, 1701, 1732, 1825, 1906, 1815,
      1904, 1867, 1816, 1672, 1335, 1132, 853, 437, -48, -543, -1048, -1495, -1963, -2438, -2785, -2881,
      -2985, -3025, -2923, -2795, -2313, -2009, -1603, -1227, -895, -432, -19, 239, 583, 841, 1047, 1207,
      1273, 1416, 1492, 1551, 1464, 1371, 1308, 1266, 1220, 1045, 931, 846, 742, 643, 530, 376,
      315, 226, 58, -69, -202, -237, -319, -419, -523, -586, -676, -671, -754, -815, -843, -887,
      -931, -973, -898, -808, -718, -596, -448, -258, -33, 199, 406, 521, 671, 812, 843, 862,
      834, 787, 678, 531, 423, 264, 128, 13, -106, -231, -312, -351, -366, -385, -339, -292,
      -239, -179, -114, -43, 4, 50, 72, 73, 72, 74, 63, 49, 27, 15, 4]
  | 35 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 12, 17, 23, 31, 36, 37,
      40, 49, 37, 14, 6, -21, -62, -92, -121, -179, -240, -243, -240, -276, -243, -177,
      -145, -97, 41, 176, 232, 348, 490, 525, 535, 631, 678, 570, 478, 490, 339, 139,
      69, -26, -241, -415, -435, -528, -687, -624, -493, -588, -650, -475, -387, -449, -375, -237,
      -340, -457, -374, -288, -405, -372, -182, -250, -358, -120, 166, 163, 242, 433, 588, 628,
      839, 1154, 1187, 1143, 1372, 1445, 1295, 1352, 1496, 1401, 1035, 854, 820, 560, 230, 85,
      -152, -746, -1036, -1147, -1521, -1905, -1967, -2055, -2411, -2663, -2291, -1931, -2029, -1736, -1301, -1131,
      -858, -138, 267, 279, 440, 857, 923, 728, 1065, 1433, 1123, 885, 1202, 1268, 1189, 1441,
      1635, 1438, 1282, 1645, 1821, 1521, 1451, 1778, 1399, 850, 832, 714, 263, -150, -438, -990,
      -1553, -1674, -1569, -1996, -2294, -2120, -2052, -2235, -2012, -1576, -1452, -1418, -1260, -933, -736, -454,
      50, 209, 126, 457, 946, 1037, 1080, 1247, 1404, 1243, 1127, 1231, 1222, 978, 927, 878,
      510, 367, 484, 459, 149, 43, 113, 42, -145, -56, 60, -103, -190, -122, -234, -382,
      -289, -295, -551, -770, -717, -662, -801, -766, -630, -621, -589, -337, -154, -78, 90, 295,
      322, 307, 446, 550, 483, 405, 441, 379, 284, 263, 228, 114, 46, 29, -31, -108,
      -115, -72, -92, -125, -100, -71, -63, -47, -27, -36, -51, -47, -33, -44, -41, -24,
      -13, -19, -7, 18, 23, 23, 21, 18, 14, 14, 12, 6, -3, -1]
  | 36 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
      4, 10, 17, 24, 31, 34, 31, 27, 22, 9, -5, -20, -41, -71, -99, -115,
      -140, -162, -153, -148, -147, -117, -78, -40, -4, 70, 147, 182, 251, 334, 358, 366,
      394, 394, 337, 293, 280, 192, 90, 36, -30, -145, -236, -236, -294, -382, -365, -363,
      -420, -432, -406, -394, -440, -414, -328, -379, -395, -310, -286, -309, -253, -151, -111, -79,
      51, 166, 202, 314, 489, 600, 639, 805, 953, 954, 1011, 1081, 1088, 1054, 994, 987,
      892, 680, 617, 444, 157, -37, -234, -445, -747, -1001, -1143, -1365, -1595, -1649, -1672, -1753,
      -1738, -1545, -1455, -1384, -1106, -861, -662, -502, -177, 156, 216, 425, 734, 757, 842, 1056,
      1143, 1161, 1180, 1345, 1342, 1200, 1302, 1414, 1296, 1227, 1308, 1214, 1005, 941, 857, 559,
      314, 153, -56, -418, -701, -766, -1087, -1403, -1436, -1548, -1684, -1670, -1632, -1574, -1581, -1428,
      -1157, -1080, -881, -561, -329, -177, 46, 319, 489, 628, 801, 926, 986, 1006, 1086, 1116,
      969, 965, 946, 801, 702, 608, 547, 401, 221, 186, 101, -47, -47, -72, -175, -245,
      -231, -239, -336, -350, -319, -370, -450, -439, -423, -489, -498, -420, -433, -434, -326, -247,
      -203, -153, -33, 61, 80, 184, 295, 303, 331, 375, 366, 328, 312, 319, 248, 172,
      145, 88, 11, -36, -52, -93, -130, -118, -120, -133, -113, -96, -85, -79, -56, -27,
      -23, -6, 10, 9, 13, 17, 19, 21, 20, 21, 15, 7, 4, 1]
  | 37 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 5, 7, 11, 12, 12, 7,
      6, 4, -7, -10, -17, -34, -39, -45, -49, -56, -57, -33, -35, -31, 0, 18,
      31, 55, 83, 95, 96, 128, 136, 107, 103, 104, 80, 21, 12, 8, -53, -72,
      -77, -114, -128, -119, -94, -109, -133, -63, -58, -101, -66, -42, -55, -71, -59, -55,
      -82, -72, -27, -57, -77, -19, 37, 10, 22, 118, 121, 135, 175, 202, 240, 243,
      277, 308, 213, 245, 303, 207, 178, 146, 135, 89, -19, -33, -64, -166, -211, -241,
      -337, -407, -379, -390, -502, -484, -432, -371, -369, -355, -165, -144, -132, 40, 67, 77,
      214, 252, 257, 200, 250, 358, 242, 202, 294, 276, 204, 256, 284, 230, 246, 314,
      276, 212, 231, 290, 241, 57, 98, 82, -104, -122, -174, -295, -339, -391, -407, -468,
      -530, -378, -384, -445, -351, -255, -218, -190, -103, -47, -11, 51, 114, 150, 155, 205,
      299, 227, 218, 308, 278, 267, 221, 206, 216, 135, 122, 130, 36, 22, 42, -15,
      -61, -65, -24, -56, -95, -69, -41, -65, -74, -38, -59, -97, -60, -61, -121, -111,
      -98, -103, -135, -132, -69, -76, -71, -6, 7, 17, 65, 96, 104, 99, 131, 140,
      99, 93, 93, 69, 32, 22, 11, -25, -33, -31, -52, -58, -52, -43, -42, -42,
      -17, -12, -11, 2, 5, 7, 11, 12, 12, 7, 6, 6, 1]
  | _ => []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed0 : chunkCode 0 = chunkTotal 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed1 : chunkCode 1 = chunkTotal 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed2 : chunkCode 2 = chunkTotal 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed3 : chunkCode 3 = chunkTotal 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed4 : chunkCode 4 = chunkTotal 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed5 : chunkCode 5 = chunkTotal 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed6 : chunkCode 6 = chunkTotal 6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed7 : chunkCode 7 = chunkTotal 7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed8 : chunkCode 8 = chunkTotal 8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed9 : chunkCode 9 = chunkTotal 9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed10 : chunkCode 10 = chunkTotal 10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed11 : chunkCode 11 = chunkTotal 11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed12 : chunkCode 12 = chunkTotal 12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed13 : chunkCode 13 = chunkTotal 13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed14 : chunkCode 14 = chunkTotal 14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed15 : chunkCode 15 = chunkTotal 15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed16 : chunkCode 16 = chunkTotal 16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed17 : chunkCode 17 = chunkTotal 17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed18 : chunkCode 18 = chunkTotal 18 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed19 : chunkCode 19 = chunkTotal 19 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed20 : chunkCode 20 = chunkTotal 20 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed21 : chunkCode 21 = chunkTotal 21 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed22 : chunkCode 22 = chunkTotal 22 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed23 : chunkCode 23 = chunkTotal 23 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed24 : chunkCode 24 = chunkTotal 24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed25 : chunkCode 25 = chunkTotal 25 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed26 : chunkCode 26 = chunkTotal 26 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed27 : chunkCode 27 = chunkTotal 27 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed28 : chunkCode 28 = chunkTotal 28 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed29 : chunkCode 29 = chunkTotal 29 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed30 : chunkCode 30 = chunkTotal 30 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed31 : chunkCode 31 = chunkTotal 31 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed32 : chunkCode 32 = chunkTotal 32 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed33 : chunkCode 33 = chunkTotal 33 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed34 : chunkCode 34 = chunkTotal 34 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed35 : chunkCode 35 = chunkTotal 35 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed36 : chunkCode 36 = chunkTotal 36 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def computed37 : chunkCode 37 = chunkTotal 37 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem chunks_checked : ∀ i < 38, chunkCode i = chunkTotal i := by
  intro i hi
  interval_cases i
  · exact computed0
  · exact computed1
  · exact computed2
  · exact computed3
  · exact computed4
  · exact computed5
  · exact computed6
  · exact computed7
  · exact computed8
  · exact computed9
  · exact computed10
  · exact computed11
  · exact computed12
  · exact computed13
  · exact computed14
  · exact computed15
  · exact computed16
  · exact computed17
  · exact computed18
  · exact computed19
  · exact computed20
  · exact computed21
  · exact computed22
  · exact computed23
  · exact computed24
  · exact computed25
  · exact computed26
  · exact computed27
  · exact computed28
  · exact computed29
  · exact computed30
  · exact computed31
  · exact computed32
  · exact computed33
  · exact computed34
  · exact computed35
  · exact computed36
  · exact computed37

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def totalCode : Code := sumCodes ((List.range 38).map chunkTotal)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def assembled : denote compactCode = denote totalCode :=
  checked_chunks 38 chunkTotal (by decide +kernel) chunks_checked

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cross_checked :
    truncateZeros (multiply denominatorCode totalCode) =
      truncateZeros (multiply numeratorCode (factors commonPeriods)) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rational_faceSum (pairs : PairsChecked) : denominator * faceSum = numerator := by
  apply rational_of_cleared_polynomial (denote totalCode)
  · rw [← assembled, evaluated_compactCode pairs]
    exact clear_faceSum
  · have equal := congrArg denote cross_checked
    simpa only [denote_truncateZeros, denote_multiply, denote_denominatorCode,
      denote_numeratorCode, denote_factors] using equal


end A299898
open OMA.S_oeis_a299898 in
theorem OMA.solution : type_of% @OMA.S_oeis_a299898.main := by
  have pairs : A299898.PairsChecked := A299898.all_grouped_pairs
  have rational : denominator * generatingFunction = numerator := by
    rw [A299898.generatingFunction_eq_faceSum pairs (A299898.finite_bellman pairs)]
    exact A299898.rational_faceSum pairs
  exact ⟨rational, A299898.closed_form_of_rational rational, A299898.recurrence_of_rational rational⟩

