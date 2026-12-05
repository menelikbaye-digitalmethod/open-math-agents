import OMAReductions.R_oeis_a386703_R1_H3_R1
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Order
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.Push
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
import Mathlib.Data.Finsupp.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Ring.Associated
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.NumberTheory.Divisors

/-!
Known theorem: Mircea Merca, Ramanujan-type congruences modulo4 for partitions
into distinct parts (2022), Theorem7; DOI10.2478/auom-2022-0040 (refereed).
Credits: @connoranderson PR20671, @maaaakks PR13242 (imported parent lemmas),
and @ignacio-rocco PR37179 (finite-product functional-equation idea).
All new proof code was written independently. Transparent proof helpers
keep their elaboration sequential to reduce peak memory.
-/

namespace PartitionModFourResearch

open Finset

def PositiveQuadraticReps (n : ℕ) :=
  {uv : ℕ × ℕ // 0 < uv.1 ∧ 0 < uv.2 ∧
    24 * n + 1 = uv.1 ^ 2 + 72 * uv.2 ^ 2}

noncomputable def quadraticIndices (n : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter fun j =>
    3 * j ^ 2 ≤ n ∧ IsSquare (24 * (n - 3 * j ^ 2) + 1)

noncomputable def quadraticIndicesEquiv (n : ℕ) :
    PositiveQuadraticReps n ≃ ↥(quadraticIndices n) := by
  classical
  let f : PositiveQuadraticReps n → ↥(quadraticIndices n) := fun uv =>
    ⟨uv.val.2, by
      have hu := uv.property.1
      have hv := uv.property.2.1
      have he := uv.property.2.2
      have hu2 : 0 < uv.val.1 ^ 2 := pow_pos hu 2
      have hs : 3 * uv.val.2 ^ 2 ≤ n := by nlinarith
      have hj : uv.val.2 ≤ n :=
        (Nat.le_self_pow (by decide : 2 ≠ 0) uv.val.2).trans (by omega)
      have hsub := Nat.sub_add_cancel hs
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨hv, hj⟩, hs, uv.val.1, ?_⟩
      nlinarith [hsub]⟩
  apply Equiv.ofBijective f
  constructor
  · intro uv xy he
    have hv : uv.val.2 = xy.val.2 := congrArg Subtype.val he
    apply Subtype.ext
    apply Prod.ext
    · apply Nat.pow_left_injective (by decide : 2 ≠ 0)
      change uv.val.1 ^ 2 = xy.val.1 ^ 2
      have h1 := uv.property.2.2
      have h2 := xy.property.2.2
      rw [hv] at h1
      omega
    · exact hv
  · intro j
    obtain ⟨hj, hs, hsq⟩ := mem_filter.mp j.property
    obtain ⟨u, hu⟩ := hsq
    obtain ⟨hjp, hjn⟩ := mem_Icc.mp hj
    have hup : 0 < u := by nlinarith
    have hsub := Nat.sub_add_cancel hs
    refine ⟨⟨(u, j.val), hup, hjp, ?_⟩, ?_⟩
    · nlinarith [hu, hsub]
    · rfl

def card_quadratic_reps (n : ℕ) :
    Nat.card (PositiveQuadraticReps n) = (quadraticIndices n).card := by
  rw [Nat.card_congr (quadraticIndicesEquiv n), Nat.card_eq_fintype_card]
  exact Fintype.card_coe _

end PartitionModFourResearch

/- A private, independent finite-product route to the one Jacobi specialization
needed here. The coefficient recurrence is the usual finite q-binomial proof. -/
namespace PartitionModFourResearch.FiniteQBinomial

open Polynomial Finset
open scoped BigOperators

variable {C : Type*} [CommRing C] (q : C)

noncomputable def P (N : ℕ) : C[X] :=
  ∏ i ∈ range N, (1 + Polynomial.C (q ^ i) * X)

def E (N : ℕ) : C := ∏ i ∈ range N, (1 - q ^ (i + 1))

def P_succ (N : ℕ) :
    P q (N + 1) = P q N * (1 + Polynomial.C (q ^ N) * X) := by
  simp only [P, prod_range_succ]

def P_zero_coefficient (N : ℕ) : (P q N).coeff 0 = 1 := by
  change Polynomial.constantCoeff (P q N) = 1
  simp [P]

def functional (N : ℕ) :
    (1 + X) * (P q N).comp (Polynomial.C q * X) =
      (1 + Polynomial.C (q ^ N) * X) * P q N := by
  induction N with
  | zero => simp [P]
  | succ N ih =>
    have hs : (1 + Polynomial.C (q ^ N) * X).comp (Polynomial.C q * X) =
        1 + Polynomial.C (q ^ (N + 1)) * X := by
      simp only [add_comp, one_comp, mul_comp, C_comp, X_comp, pow_succ,
        map_mul]
      ring
    calc
      _ = ((1 + X) * (P q N).comp (Polynomial.C q * X)) *
          (1 + Polynomial.C (q ^ (N + 1)) * X) := by
        rw [P_succ, mul_comp, hs]
        ring
      _ = ((1 + Polynomial.C (q ^ N) * X) * P q N) *
          (1 + Polynomial.C (q ^ (N + 1)) * X) := by rw [ih]
      _ = _ := by rw [P_succ]; ring

def coefficient_recurrence (N r : ℕ) :
    (P q N).coeff (r + 1) * (1 - q ^ (r + 1)) =
      (P q N).coeff r * (q ^ r - q ^ N) := by
  have he := congrArg (fun p : C[X] => p.coeff (r + 1)) (functional q N)
  simp only [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul,
    Nat.add_sub_cancel, Polynomial.coeff_C_mul, mul_assoc,
    comp_C_mul_X_coeff] at he
  linear_combination -he

def coefficient_product (N r : ℕ) (hr : r ≤ N) :
    (P q N).coeff r * E q r =
      q ^ (r.choose 2) * ∏ i ∈ range r, (1 - q ^ (N - i)) := by
  induction r with
  | zero => simp [P_zero_coefficient, E]
  | succ r ih =>
    have hrN : r ≤ N := by omega
    have hpow : q ^ r * (1 - q ^ (N - r)) = q ^ r - q ^ N := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hrN]
    have htri : (r + 1).choose 2 = r.choose 2 + r := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      change r + r.choose 2 = r.choose 2 + r
      omega
    calc
      _ = ((P q N).coeff (r + 1) * (1 - q ^ (r + 1))) * E q r := by
        rw [show E q (r + 1) = E q r * (1 - q ^ (r + 1)) by
          simp only [E, prod_range_succ]]
        ring
      _ = ((P q N).coeff r * (q ^ r - q ^ N)) * E q r := by
        rw [coefficient_recurrence]
      _ = ((P q N).coeff r * E q r) * q ^ r * (1 - q ^ (N - r)) := by
        rw [← hpow]
        ring
      _ = _ := by
        rw [ih hrN, htri, pow_add, prod_range_succ]
        ring

def coefficient_common_product (N r : ℕ) (hr : r ≤ N) :
    (P q N).coeff r * E q N =
      q ^ (r.choose 2) *
        (∏ i ∈ range r, (1 - q ^ (N - i))) *
        ∏ i ∈ Ico r N, (1 - q ^ (i + 1)) := by
  rw [show E q N = E q r * ∏ i ∈ Ico r N, (1 - q ^ (i + 1)) from
    (prod_range_mul_prod_Ico (fun i => 1 - q ^ (i + 1)) hr).symm]
  rw [← mul_assoc, coefficient_product q N r hr]

def degree_bound (N : ℕ) : (P q N).natDegree ≤ N := by
  induction N with
  | zero => simp [P]
  | succ N ih =>
    rw [P_succ]
    apply (Polynomial.natDegree_mul_le).trans
    have hfactor : (1 + Polynomial.C (q ^ N) * X).natDegree ≤ 1 := by
      apply Polynomial.natDegree_add_le_of_degree_le (by simp)
      simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le (q ^ N) 1
    omega

end PartitionModFourResearch.FiniteQBinomial

namespace PartitionModFourResearch.UnsignedPentagonal

open Polynomial Finset
open scoped BigOperators

abbrev L := LaurentPolynomial ℤ

private def twice_choose (n : ℕ) :
    (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    nlinarith

private def pentagonal_exponent (N r : ℕ) :
    (3 : ℤ) * (r.choose 2 : ℤ) +
        (3 * (N.choose 2 : ℤ) + 2 * N) + r * (1 - 3 * N) =
      (pentagonal ((r : ℤ) - N) : ℤ) := by
  have hp := two_mul_natCast_pentagonal ((r : ℤ) - N)
  nlinarith [twice_choose r, twice_choose N]

noncomputable def correction (N r : ℕ) : L :=
  (∏ i ∈ range r, (1 - LaurentPolynomial.T (3 * ((2 * N - i : ℕ) : ℤ)))) *
    ∏ i ∈ Ico r (2 * N), (1 - LaurentPolynomial.T (3 * (i + 1 : ℕ)))

def finite_specialization (N : ℕ) :
    LaurentPolynomial.T (3 * (N.choose 2 : ℤ) + 2 * N) *
      FiniteQBinomial.E (LaurentPolynomial.T 3 : L) (2 * N) *
      (FiniteQBinomial.P (LaurentPolynomial.T 3 : L) (2 * N)).eval
        (LaurentPolynomial.T (1 - 3 * (N : ℤ))) =
    ∑ r ∈ range (2 * N + 1),
      LaurentPolynomial.T (pentagonal ((r : ℤ) - N)) * correction N r := by
  rw [Polynomial.eval_eq_sum_range' (n := 2 * N + 1) (by
    have := FiniteQBinomial.degree_bound (LaurentPolynomial.T 3 : L) (2 * N)
    omega)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrN : r ≤ 2 * N := by simpa using mem_range.mp hr
  calc
    _ = ((FiniteQBinomial.P (LaurentPolynomial.T 3 : L) (2 * N)).coeff r *
          FiniteQBinomial.E (LaurentPolynomial.T 3 : L) (2 * N)) *
        LaurentPolynomial.T (3 * (N.choose 2 : ℤ) + 2 * N) *
        LaurentPolynomial.T (1 - 3 * (N : ℤ)) ^ r := by ring
    _ = _ := by
      rw [FiniteQBinomial.coefficient_common_product
        (LaurentPolynomial.T 3 : L) (2 * N) r hrN]
      simp only [LaurentPolynomial.T_pow]
      simp_rw [show ∀ i : ℕ, ((i : ℤ) * 3) = 3 * (i : ℤ) from fun i => by ring]
      calc
        _ = LaurentPolynomial.T (3 * (r.choose 2 : ℤ)) * correction N r *
            LaurentPolynomial.T (3 * (N.choose 2 : ℤ) + 2 * N) *
            LaurentPolynomial.T (r * (1 - 3 * (N : ℤ))) := by
          dsimp [correction]
          ring
        _ = LaurentPolynomial.T
            (3 * (r.choose 2 : ℤ) + (3 * (N.choose 2 : ℤ) + 2 * N) +
              r * (1 - 3 * (N : ℤ))) * correction N r := by
          simp only [LaurentPolynomial.T_add]
          ring
        _ = _ := by rw [pentagonal_exponent]

noncomputable def A (N : ℕ) : ℤ[X] :=
  (∏ i ∈ range N, (1 + X ^ (3 * i + 2))) *
    ∏ i ∈ range N, (1 + X ^ (3 * i + 1))

private def t_sum (s : Finset ℕ) (f : ℕ → ℤ) :
    (LaurentPolynomial.T (∑ i ∈ s, f i) : L) =
      ∏ i ∈ s, LaurentPolynomial.T (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, LaurentPolynomial.T_add, ih]

private def sum_choose (N : ℕ) : ∑ i ∈ range N, i = N.choose 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    change N.choose 2 + N = N + N.choose 2
    omega

private def negative_shift (N : ℕ) :
    (LaurentPolynomial.T (3 * (N.choose 2 : ℤ) + 2 * N) : L) =
      ∏ i ∈ range N, LaurentPolynomial.T (3 * ((N : ℤ) - i) - 1) := by
  rw [← t_sum]
  congr 1
  have href :
      (∑ i ∈ range N, ((3 : ℤ) * ((N : ℤ) - i) - 1)) =
        ∑ i ∈ range N, ((3 : ℤ) * i + 2) := by
    calc
      _ = ∑ i ∈ range N, ((3 : ℤ) * (N - 1 - i : ℕ) + 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hiN : i < N := mem_range.mp hi
        have he : ((N - 1 - i : ℕ) : ℤ) = (N : ℤ) - 1 - i := by omega
        rw [he]
        ring
      _ = _ := Finset.sum_range_reflect (fun i : ℕ => (3 : ℤ) * i + 2) N
  have hc : (∑ i ∈ range N, (i : ℤ)) = (N.choose 2 : ℤ) := by
    have he := congrArg (fun k : ℕ => (k : ℤ)) (sum_choose N)
    simpa only [Nat.cast_sum] using he
  calc
    _ = ∑ i ∈ range N, ((3 : ℤ) * i + 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        card_range, nsmul_eq_mul, hc]
      ring
    _ = _ := href.symm

def normalized_product (N : ℕ) :
    (LaurentPolynomial.T (3 * (N.choose 2 : ℤ) + 2 * N) : L) *
      (FiniteQBinomial.P (LaurentPolynomial.T 3 : L) (2 * N)).eval
        (LaurentPolynomial.T (1 - 3 * (N : ℤ))) =
      (A N).toLaurent := by
  let K : ℕ → ℤ := fun i => 3 * ((N : ℤ) - i) - 1
  have heval :
      (FiniteQBinomial.P (LaurentPolynomial.T 3 : L) (2 * N)).eval
          (LaurentPolynomial.T (1 - 3 * (N : ℤ))) =
        (∏ i ∈ range N, (1 + LaurentPolynomial.T (-K i))) *
          ∏ i ∈ range N, (1 + LaurentPolynomial.T (3 * (i : ℤ) + 1)) := by
    simp only [FiniteQBinomial.P, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      LaurentPolynomial.T_pow]
    rw [show 2 * N = N + N by omega, Finset.prod_range_add]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      rw [← LaurentPolynomial.T_add]
      congr 2
      dsimp [K]
      ring
    · apply Finset.prod_congr rfl
      intro i hi
      rw [← LaurentPolynomial.T_add]
      push_cast
      congr 2
      ring
  have hterm (i : ℕ) :
      (LaurentPolynomial.T (K i) : L) * (1 + LaurentPolynomial.T (-K i)) =
        1 + LaurentPolynomial.T (K i) := by
    rw [mul_add, mul_one, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero]
    ring
  have href :
      (∏ i ∈ range N, (1 + LaurentPolynomial.T (K i) : L)) =
        ∏ i ∈ range N, (1 + LaurentPolynomial.T (3 * (i : ℤ) + 2)) := by
    rw [← Finset.prod_range_reflect
      (fun i : ℕ => (1 + LaurentPolynomial.T (3 * (i : ℤ) + 2) : L)) N]
    apply Finset.prod_congr rfl
    intro i hi
    have hiN : i < N := mem_range.mp hi
    have he : ((N - 1 - i : ℕ) : ℤ) = (N : ℤ) - 1 - i := by omega
    rw [he]
    congr 2
    dsimp [K]
    ring
  rw [heval, negative_shift]
  change (∏ i ∈ range N, LaurentPolynomial.T (K i)) *
    ((∏ i ∈ range N, (1 + LaurentPolynomial.T (-K i))) *
      ∏ i ∈ range N, (1 + LaurentPolynomial.T (3 * (i : ℤ) + 1))) = _
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [href]
  simp only [A, map_mul, map_prod, map_add, map_one, map_pow,
    Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

noncomputable def correctionPolynomial (N r : ℕ) : ℤ[X] :=
  (∏ i ∈ range r, (1 - X ^ (3 * (2 * N - i)))) *
    ∏ i ∈ Ico r (2 * N), (1 - X ^ (3 * (i + 1)))

def finite_polynomial_identity (N : ℕ) :
    FiniteQBinomial.E (X ^ 3 : ℤ[X]) (2 * N) * A N =
      ∑ r ∈ range (2 * N + 1),
        X ^ pentagonal ((r : ℤ) - N) * correctionPolynomial N r := by
  apply Polynomial.toLaurent_injective
  have he := finite_specialization N
  have hn := normalized_product N
  rw [mul_right_comm, hn] at he
  rw [mul_comm (A N).toLaurent (FiniteQBinomial.E (LaurentPolynomial.T 3 : L) (2 * N))] at he
  have hE : (FiniteQBinomial.E (X ^ 3 : ℤ[X]) (2 * N)).toLaurent =
      FiniteQBinomial.E (LaurentPolynomial.T 3 : L) (2 * N) := by
    simp only [FiniteQBinomial.E, map_prod, map_sub, map_one, map_pow,
      Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one, Nat.cast_ofNat]
  have hB (r : ℕ) : (correctionPolynomial N r).toLaurent = correction N r := by
    simp only [correctionPolynomial, correction, map_prod, map_mul, map_sub,
      map_one, map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow,
      mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  simpa only [map_mul, hE, map_sum, map_pow, Polynomial.toLaurent_X,
    LaurentPolynomial.T_pow, mul_one, hB] using he

end PartitionModFourResearch.UnsignedPentagonal

namespace PartitionModFourResearch.UnsignedPentagonal

open Finset Polynomial
open scoped BigOperators Classical

def product_high_coeff {ι : Type*} (s : Finset ι) (e : ι → ℕ) (d : ℕ)
    (he : ∀ i ∈ s, d < e i) :
    (∏ i ∈ s, (1 - X ^ e i : ℤ[X])).coeff d = if d = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one, eq_comm]
  | @insert a s ha ih =>
    rw [prod_insert ha, sub_mul, one_mul, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow_mul', if_neg (not_le.mpr (he a (mem_insert_self a s))),
      sub_zero]
    exact ih (fun i hi => he i (mem_insert_of_mem hi))

def pentagonal_bound {k : ℤ} {d : ℕ} (hk : pentagonal k ≤ d) :
    -(d : ℤ) - 1 ≤ k ∧ k ≤ (d : ℤ) + 1 := by
  have h : (pentagonal k : ℤ) ≤ d := by exact_mod_cast hk
  have hp := two_mul_natCast_pentagonal k
  constructor
  · by_contra hl
    have hk' : k ≤ -(d : ℤ) - 2 := by omega
    nlinarith [sq_nonneg (k + 1)]
  · by_contra hr
    have hk' : (d : ℤ) + 2 ≤ k := by omega
    nlinarith [sq_nonneg (k - 1)]

def correction_as_product (N r : ℕ) (hr : r ≤ 2 * N) :
    correctionPolynomial N r =
      ∏ i ∈ range (2 * N),
        (1 - X ^ (if i < r then 3 * (2 * N - i) else 3 * (i + 1)) : ℤ[X]) := by
  rw [← prod_range_mul_prod_Ico
    (fun i => (1 - X ^ (if i < r then 3 * (2 * N - i) else 3 * (i + 1)) : ℤ[X])) hr]
  dsimp [correctionPolynomial]
  congr 1
  · apply prod_congr rfl
    intro i hi
    rw [if_pos (mem_range.mp hi)]
  · apply prod_congr rfl
    intro i hi
    rw [if_neg (not_lt.mpr (mem_Ico.mp hi).1)]

def correction_low_coeff {N r d : ℕ} (hN : 2 * d + 3 ≤ N)
    (hr : r ≤ 2 * N) (hp : pentagonal ((r : ℤ) - N) ≤ d)
    {a : ℕ} (ha : a ≤ d) :
    (correctionPolynomial N r).coeff a = if a = 0 then 1 else 0 := by
  have hb := pentagonal_bound hp
  rw [correction_as_product N r hr]
  apply product_high_coeff
  intro i hi
  have hiN : i < 2 * N := mem_range.mp hi
  split_ifs with hir <;> omega

def summand_coeff {N r d : ℕ} (hN : 2 * d + 3 ≤ N) (hr : r ≤ 2 * N) :
    (X ^ pentagonal ((r : ℤ) - N) * correctionPolynomial N r).coeff d =
      if pentagonal ((r : ℤ) - N) = d then 1 else 0 := by
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with hp he
  · rw [he, Nat.sub_self, correction_low_coeff hN hr hp (Nat.zero_le d), if_pos rfl]
  · rw [correction_low_coeff hN hr hp (Nat.sub_le _ _)]
    have hn : d - pentagonal ((r : ℤ) - N) ≠ 0 := by omega
    rw [if_neg hn]
  all_goals omega

def finite_unsigned_coeff {N d : ℕ} (hN : 2 * d + 3 ≤ N) :
    (FiniteQBinomial.E (X ^ 3 : ℤ[X]) (2 * N) * A N).coeff d =
      if d ∈ Set.range pentagonal then 1 else 0 := by
  classical
  rw [finite_polynomial_identity, Polynomial.finsetSum_coeff]
  have hs : (∑ r ∈ range (2 * N + 1),
      (X ^ pentagonal ((r : ℤ) - N) * correctionPolynomial N r).coeff d) =
      ∑ r ∈ range (2 * N + 1),
        if pentagonal ((r : ℤ) - N) = d then (1 : ℤ) else 0 := by
    apply sum_congr rfl
    intro r hr
    apply summand_coeff hN
    exact Nat.le_of_lt_succ (mem_range.mp hr)
  rw [hs]
  split_ifs with hd
  · obtain ⟨k, hk⟩ := hd
    have hb := pentagonal_bound (le_of_eq hk)
    have hr0 : 0 ≤ k + N := by omega
    have hrN : (k + N).toNat ≤ 2 * N := by omega
    have he : ((k + N).toNat : ℤ) - N = k := by omega
    rw [sum_eq_single (k + N).toNat]
    · rw [he, hk, if_pos rfl]
    · intro r hr hne
      have hn : pentagonal ((r : ℤ) - N) ≠ d := by
        intro hp
        have := pentagonal_injective (hp.trans hk.symm)
        omega
      rw [if_neg hn]
    · intro hn
      exact False.elim (hn (mem_range.mpr (by omega)))
  · apply sum_eq_zero
    intro r hr
    rw [if_neg (fun he => hd ⟨(r : ℤ) - N, he⟩)]

end PartitionModFourResearch.UnsignedPentagonal

namespace PartitionModFourResearch.UnsignedPentagonal

open PowerSeries PowerSeries.WithPiTopology Finset Filter
open scoped BigOperators Topology Polynomial PowerSeries.WithPiTopology Classical

variable (C : Type*) [CommRing C] [TopologicalSpace C] [T2Space C]
    [IsTopologicalRing C] [Nontrivial C]

noncomputable def liftPolynomial : ℤ[X] →+* C⟦X⟧ :=
  (PowerSeries.map (Int.castRingHom C)).comp Polynomial.coeToPowerSeries.ringHom

@[simp] lemma liftPolynomial_X : liftPolynomial C Polynomial.X = X := by
  simp [liftPolynomial, PowerSeries.map_X]

@[simp] lemma coeff_liftPolynomial (p : ℤ[X]) (n : ℕ) :
    (liftPolynomial C p).coeff n = (p.coeff n : C) := by
  simp [liftPolynomial, PowerSeries.coeff_map, Polynomial.coeff_coe]

noncomputable def side (b : ℕ) : C⟦X⟧ :=
  ∏' i : ℕ, (1 + (X : C⟦X⟧) ^ (3 * i + b))

noncomputable def eulerThree : C⟦X⟧ :=
  ∏' i : ℕ, (1 - (X : C⟦X⟧) ^ (3 * (i + 1)))

noncomputable def unsignedProduct : C⟦X⟧ :=
  eulerThree C * (side C 2 * side C 1)

def multipliable_side (b : ℕ) :
    Multipliable (fun i : ℕ => (1 + (X : C⟦X⟧) ^ (3 * i + b))) := by
  apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n =>
    Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
  intro i hi
  rw [PowerSeries.order_X_pow]
  norm_cast
  omega

def multipliable_eulerThree :
    Multipliable (fun i : ℕ => (1 - (X : C⟦X⟧) ^ (3 * (i + 1)))) := by
  simp only [sub_eq_add_neg]
  apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n =>
    Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
  intro i hi
  rw [PowerSeries.order_neg, PowerSeries.order_X_pow]
  norm_cast
  omega

def unsigned_product_coeff (d : ℕ) :
    (unsignedProduct C).coeff d = if d ∈ Set.range pentagonal then 1 else 0 := by
  classical
  have hdouble : Tendsto (fun N : ℕ => 2 * N) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.mpr ⟨b, by intro N hN; omega⟩
  have hE := (multipliable_eulerThree C).tendsto_prod_tprod_nat.comp hdouble
  have hA := (multipliable_side C 2).tendsto_prod_tprod_nat.mul
    (multipliable_side C 1).tendsto_prod_tprod_nat
  have hlimit := hE.mul hA
  have heq (N : ℕ) :
      liftPolynomial C (FiniteQBinomial.E (Polynomial.X ^ 3 : ℤ[X]) (2 * N) * A N) =
        (∏ i ∈ range (2 * N), (1 - (X : C⟦X⟧) ^ (3 * (i + 1)))) *
          ((∏ i ∈ range N, (1 + (X : C⟦X⟧) ^ (3 * i + 2))) *
            ∏ i ∈ range N, (1 + (X : C⟦X⟧) ^ (3 * i + 1))) := by
    simp only [FiniteQBinomial.E, A, map_mul, map_prod, map_sub, map_one,
      map_add, map_pow, liftPolynomial_X, ← pow_mul]
  have hlimit' := hlimit.congr fun N => (heq N).symm
  have hc := ((continuous_coeff C d).tendsto _).comp hlimit'
  have hevent :
      (fun N : ℕ => (liftPolynomial C
        (FiniteQBinomial.E (Polynomial.X ^ 3 : ℤ[X]) (2 * N) * A N)).coeff d)
        =ᶠ[atTop] fun _ => if d ∈ Set.range pentagonal then (1 : C) else 0 := by
    apply eventually_atTop.mpr
    refine ⟨2 * d + 3, ?_⟩
    intro N hN
    dsimp only
    rw [coeff_liftPolynomial, finite_unsigned_coeff hN]
    split_ifs <;> simp
  have hconst := (tendsto_const_nhds : Tendsto
    (fun _ : ℕ => if d ∈ Set.range pentagonal then (1 : C) else 0) atTop
      (nhds (if d ∈ Set.range pentagonal then (1 : C) else 0))).congr' hevent.symm
  exact tendsto_nhds_unique hc hconst

def three_block_product (N : ℕ) :
    (∏ i ∈ range (3 * N), (1 + (X : C⟦X⟧) ^ (i + 1))) =
      ((∏ i ∈ range N, (1 + (X : C⟦X⟧) ^ (3 * i + 1))) *
        ∏ i ∈ range N, (1 + (X : C⟦X⟧) ^ (3 * i + 2))) *
          ∏ i ∈ range N, (1 + (X : C⟦X⟧) ^ (3 * i + 3)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 3 * (N + 1) = (3 * N + 1 + 1) + 1 by omega,
      prod_range_succ, prod_range_succ, prod_range_succ, ih,
      prod_range_succ, prod_range_succ, prod_range_succ]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    ring

def strict_factorization (Q : C⟦X⟧)
    (hQ : HasProd (fun i : ℕ => (1 + (X : C⟦X⟧) ^ (i + 1))) Q) :
    Q = side C 1 * side C 2 * side C 3 := by
  have htriple : Tendsto (fun N : ℕ => 3 * N) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.mpr ⟨b, by intro N hN; omega⟩
  have hleft := hQ.tendsto_prod_nat.comp htriple
  have hright := ((multipliable_side C 1).tendsto_prod_tprod_nat.mul
    (multipliable_side C 2).tendsto_prod_tprod_nat).mul
      (multipliable_side C 3).tendsto_prod_tprod_nat
  exact tendsto_nhds_unique hleft (hright.congr fun N => (three_block_product C N).symm)

def continuous_expand_three :
    Continuous (PowerSeries.expand (R := C) 3 (by decide)) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply (tendsto_iff_coeff_tendsto C _ _ _).mpr
  intro d
  change Tendsto (fun z : C⟦X⟧ => (z.expand 3 (by decide)).coeff d) _
    (nhds ((x.expand 3 (by decide)).coeff d))
  simp only [PowerSeries.coeff_expand]
  split
  · exact (continuous_coeff C _).continuousAt
  · exact tendsto_const_nhds

def side_three_eq_expand (Q : C⟦X⟧)
    (hQ : HasProd (fun i : ℕ => (1 + (X : C⟦X⟧) ^ (i + 1))) Q) :
    side C 3 = Q.expand 3 (by decide) := by
  have he := hQ.map (PowerSeries.expand (R := C) 3 (by decide)).toMonoidHom
    (continuous_expand_three C)
  change HasProd (fun i : ℕ =>
    (PowerSeries.expand (R := C) 3 (by decide)) (1 + (X : C⟦X⟧) ^ (i + 1)))
      ((PowerSeries.expand (R := C) 3 (by decide)) Q) at he
  simp_rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
    Nat.mul_add, Nat.mul_one] at he
  exact he.tprod_eq

def euler_three_eq_expand (E : C⟦X⟧)
    (hE : HasProd (fun i : ℕ => (1 - (X : C⟦X⟧) ^ (i + 1))) E) :
    eulerThree C = E.expand 3 (by decide) := by
  have he := hE.map (PowerSeries.expand (R := C) 3 (by decide)).toMonoidHom
    (continuous_expand_three C)
  change HasProd (fun i : ℕ =>
    (PowerSeries.expand (R := C) 3 (by decide)) (1 - (X : C⟦X⟧) ^ (i + 1)))
      ((PowerSeries.expand (R := C) 3 (by decide)) E) at he
  simp_rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul] at he
  exact he.tprod_eq

def unsigned_times_strict_expand (Q : C⟦X⟧)
    (hQ : HasProd (fun i : ℕ => (1 + (X : C⟦X⟧) ^ (i + 1))) Q) :
    unsignedProduct C * Q.expand 3 (by decide) = Q * eulerThree C := by
  rw [← side_three_eq_expand C Q hQ, strict_factorization C Q hQ, unsignedProduct]
  ring

def euler_three_isUnit : IsUnit (eulerThree C) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  have he : PowerSeries.constantCoeff (eulerThree C) = 1 := by
    rw [eulerThree, (multipliable_eulerThree C).map_tprod _ (continuous_constantCoeff C)]
    simp
  rw [he]
  exact isUnit_one

end PartitionModFourResearch.UnsignedPentagonal

namespace PartitionModFourResearch.UnsignedPentagonal

open PowerSeries PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology

variable [TopologicalSpace (ZMod 4)] [T2Space (ZMod 4)]
    [IsTopologicalRing (ZMod 4)]

def unsigned_mod_four (Q E D : (ZMod 4)⟦X⟧)
    (hQ : HasProd (fun i : ℕ => (1 + (X : (ZMod 4)⟦X⟧) ^ (i + 1))) Q)
    (hE : HasProd (fun i : ℕ => (1 - (X : (ZMod 4)⟦X⟧) ^ (i + 1))) E)
    (hEq : Q = E * (1 + 2 * D)) :
    unsignedProduct (ZMod 4) = Q * (1 + 2 * D.expand 3 (by decide)) := by
  haveI : Fact (1 < (4 : ℕ)) := ⟨by decide⟩
  let F : (ZMod 4)⟦X⟧ := 1 + 2 * D.expand 3 (by decide)
  have h3 : side (ZMod 4) 3 = eulerThree (ZMod 4) * F := by
    rw [side_three_eq_expand (ZMod 4) Q hQ, hEq,
      euler_three_eq_expand (ZMod 4) E hE]
    simp only [F, map_mul, map_add, map_one, map_ofNat]
  have he := unsigned_times_strict_expand (ZMod 4) Q hQ
  rw [← side_three_eq_expand (ZMod 4) Q hQ, h3] at he
  have hcancel : unsignedProduct (ZMod 4) * F = Q := by
    apply (euler_three_isUnit (ZMod 4)).mul_left_cancel
    calc
      _ = unsignedProduct (ZMod 4) * (eulerThree (ZMod 4) * F) := by ring
      _ = Q * eulerThree (ZMod 4) := he
      _ = _ := by ring
  have hfour : (4 : (ZMod 4)⟦X⟧) = 0 := by
    have he' := congrArg (PowerSeries.C (R := ZMod 4)) (show (4 : ZMod 4) = 0 by decide)
    simpa only [map_ofNat, map_zero] using he'
  have hF : F * F = 1 := by
    change (1 + 2 * D.expand 3 (by decide)) * (1 + 2 * D.expand 3 (by decide)) = 1
    calc
      _ = 1 + 4 * (D.expand 3 (by decide) + D.expand 3 (by decide) ^ 2) := by ring
      _ = 1 := by rw [hfour]; simp
  change unsignedProduct (ZMod 4) = Q * F
  calc
    _ = unsignedProduct (ZMod 4) * (F * F) := by rw [hF, mul_one]
    _ = (unsignedProduct (ZMod 4) * F) * F := by ring
    _ = _ := by rw [hcancel]

end PartitionModFourResearch.UnsignedPentagonal

namespace PartitionModFourResearch

open Finset PowerSeries
open scoped BigOperators Classical

def quadratic_convolution (Q D U : (ZMod 4)⟦X⟧) (n : ℕ)
    (hU : U = Q * (1 + 2 * D.expand 3 (by decide))) (hUn : U.coeff n = 0)
    (hQ : ∀ k : ℕ, 2 * Q.coeff k =
      if IsSquare (24 * k + 1) then 2 else 0)
    (hD : ∀ k : ℕ, 2 * D.coeff k =
      if k ≠ 0 ∧ IsSquare k then 2 else 0) :
    Q.coeff n + 2 * ((quadraticIndices n).card : ZMod 4) = 0 := by
  classical
  let K : Finset ℕ := (range (n + 1)).filter fun k =>
    k ≠ 0 ∧ 3 ∣ k ∧ IsSquare (k / 3) ∧ IsSquare (24 * (n - k) + 1)
  have hterm (k : ℕ) :
      2 * ((D.expand 3 (by decide)).coeff k * Q.coeff (n - k)) =
        if k ≠ 0 ∧ 3 ∣ k ∧ IsSquare (k / 3) ∧ IsSquare (24 * (n - k) + 1)
        then (2 : ZMod 4) else 0 := by
    rw [PowerSeries.coeff_expand]
    by_cases h3 : 3 ∣ k
    · rw [if_pos h3]
      have hmod : k % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
      have hkiff : k / 3 ≠ 0 ↔ k ≠ 0 := by omega
      have hd := hD (k / 3)
      rw [show 2 * (D.coeff (k / 3) * Q.coeff (n - k)) =
        Q.coeff (n - k) * (2 * D.coeff (k / 3)) by ring, hd]
      by_cases hs : k / 3 ≠ 0 ∧ IsSquare (k / 3)
      · rw [if_pos hs, mul_comm, hQ]
        simp [hkiff.mp hs.1, h3, hs.2]
      · rw [if_neg hs, mul_zero]
        have hn : ¬ (k ≠ 0 ∧ 3 ∣ k ∧ IsSquare (k / 3) ∧
            IsSquare (24 * (n - k) + 1)) := by
          rintro ⟨hk, _, hsq, _⟩
          exact hs ⟨hkiff.mpr hk, hsq⟩
        rw [if_neg hn]
    · rw [if_neg h3]
      simp [h3]
  have hsum :
      (∑ k ∈ range (n + 1),
        2 * ((D.expand 3 (by decide)).coeff k * Q.coeff (n - k))) =
      2 * (K.card : ZMod 4) := by
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    change (∑ k ∈ K, (2 : ZMod 4)) = _
    simp [nsmul_eq_mul, mul_comm]
  have himage : K = (quadraticIndices n).image (fun j => 3 * j ^ 2) := by
    ext k
    constructor
    · intro hk
      obtain ⟨hkn, hk0, h3, hsq, hdisc⟩ := mem_filter.mp hk
      obtain ⟨j, hj⟩ := hsq
      have hmod := Nat.mod_eq_zero_of_dvd h3
      have hdiv := Nat.mod_add_div k 3
      have he : k = 3 * j ^ 2 := by nlinarith [hdiv]
      have hjp : 0 < j := by
        by_contra hp
        have hz : j = 0 := by omega
        simp [hz] at he
        exact hk0 he
      have hs : 3 * j ^ 2 ≤ n := by
        have := mem_range.mp hkn
        omega
      have hjn : j ≤ n :=
        (Nat.le_self_pow (by decide : 2 ≠ 0) j).trans (by omega)
      apply mem_image.mpr
      refine ⟨j, ?_, he.symm⟩
      change j ∈ (Icc 1 n).filter _
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨hjp, hjn⟩, hs, ?_⟩
      simpa only [he] using hdisc
    · intro hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      change j ∈ (Icc 1 n).filter _ at hj
      obtain ⟨hj, hs, hdisc⟩ := mem_filter.mp hj
      have hjp := (mem_Icc.mp hj).1
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by omega), ?_, dvd_mul_right 3 (j ^ 2), ?_, hdisc⟩
      · exact mul_ne_zero (by decide) (pow_ne_zero _ (by omega))
      · rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
        exact ⟨j, pow_two j⟩
  have hcard : K.card = (quadraticIndices n).card := by
    rw [himage, Finset.card_image_of_injective]
    intro i j hij
    change 3 * i ^ 2 = 3 * j ^ 2 at hij
    apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    change i ^ 2 = j ^ 2
    omega
  have htwo (F : (ZMod 4)⟦X⟧) : (2 * F).coeff n = 2 * F.coeff n := by
    rw [two_mul, map_add, two_mul]
  have he := congrArg (fun F : (ZMod 4)⟦X⟧ => F.coeff n) hU
  rw [hUn, show Q * (1 + 2 * D.expand 3 (by decide)) =
    Q + 2 * (D.expand 3 (by decide) * Q) by ring, map_add, htwo,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum, hsum, hcard] at he
  exact he.symm

def quadratic_count_odd (Q D U : (ZMod 4)⟦X⟧) (n : ℕ)
    (hU : U = Q * (1 + 2 * D.expand 3 (by decide))) (hUn : U.coeff n = 0)
    (hQ : ∀ k : ℕ, 2 * Q.coeff k =
      if IsSquare (24 * k + 1) then 2 else 0)
    (hD : ∀ k : ℕ, 2 * D.coeff k =
      if k ≠ 0 ∧ IsSquare k then 2 else 0)
    (hQn : Q.coeff n = 2) : Odd (Nat.card (PositiveQuadraticReps n)) := by
  have he := quadratic_convolution Q D U n hU hUn hQ hD
  rw [hQn] at he
  have he' : ((2 + 2 * (quadraticIndices n).card : ℕ) : ZMod 4) = (0 : ℕ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero] using he
  have hmod := (ZMod.natCast_eq_natCast_iff' (2 + 2 * (quadraticIndices n).card) 0 4).mp he'
  rw [card_quadratic_reps]
  refine ⟨(quadraticIndices n).card / 2, ?_⟩
  omega

end PartitionModFourResearch

namespace PartitionModFourResearch

open scoped Classical

def twice_partition_coefficient (q : ℕ → ℕ)
    (hparity : ∀ n : ℕ, Even (q n) ↔ ¬ IsSquare (24 * n + 1)) (n : ℕ) :
    (2 : ZMod 4) * (q n : ZMod 4) =
      if IsSquare (24 * n + 1) then 2 else 0 := by
  by_cases hs : IsSquare (24 * n + 1)
  · rw [if_pos hs]
    have ho : Odd (q n) := Nat.not_even_iff_odd.mp (fun he => (hparity n).mp he hs)
    have hp := Nat.odd_iff.mp ho
    have hmod : (2 * q n) % 4 = 2 % 4 := by omega
    have he := (ZMod.natCast_eq_natCast_iff' (2 * q n) 2 4).mpr hmod
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using he
  · rw [if_neg hs]
    have heven : Even (q n) := (hparity n).mpr hs
    have hp := Nat.even_iff.mp heven
    have hmod : (2 * q n) % 4 = 0 % 4 := by omega
    have he := (ZMod.natCast_eq_natCast_iff' (2 * q n) 0 4).mpr hmod
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero] using he

end PartitionModFourResearch

open scoped BigOperators

namespace PartitionModFourResearch

open scoped Classical

def fixed_card_two {X : Type*} [Fintype X] (s t : X → X)
    (hs : Function.Involutive s) (ht : Function.Involutive t)
    (hc : Function.Commute s t) (hfree : ∀ x, t x ≠ x)
    (hX : Fintype.card X % 4 = 0)
    (hB : Nat.card {x : X // s (t x) = x} % 4 = 2) :
    Nat.card {x : X // s x = x} % 4 = 2 := by
  classical
  haveI : Fact (1 < (2 : ℕ)) := ⟨by decide⟩
  have h11 : (1 : Fin 2) + 1 = 0 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := Ne.symm h10
  have hsx (x : X) : s (s x) = x := hs x
  have htx (x : X) : t (t x) = x := ht x
  have hcx (x : X) : s (t x) = t (s x) := hc x
  let G := Fin 2 × Fin 2
  let act : G → X → X := fun g x =>
    if g.1 = 0 then (if g.2 = 0 then x else t x)
    else (if g.2 = 0 then s x else s (t x))
  letI : AddAction G X := {
    vadd := act
    zero_vadd x := by
      change act 0 x = x
      simp [act, G, h10]
    add_vadd g h x := by
      change act (g + h) x = act g (act h x)
      rcases g with ⟨g₁, g₂⟩
      rcases h with ⟨h₁, h₂⟩
      fin_cases g₁ <;> fin_cases g₂ <;> fin_cases h₁ <;> fin_cases h₂ <;>
        (dsimp [act, G] <;> simp [h10, h11, hsx, htx, hcx]) }
  letI (g : G) : Fintype (AddAction.fixedBy X g) := Fintype.ofFinite _
  letI : Fintype (Quotient (AddAction.orbitRel G X)) := Fintype.ofFinite _
  have hzero : Fintype.card (AddAction.fixedBy X (0 : G)) = Fintype.card X := by
    apply Fintype.card_congr
    refine ⟨Subtype.val, fun x => ⟨x, ?_⟩, fun x => rfl, fun x => rfl⟩
    change act 0 x = x
    simp [act, G, h10]
  have hleft : Fintype.card (AddAction.fixedBy X ((1, 0) : G)) =
      Nat.card {x : X // s x = x} := by
    rw [Nat.card_eq_fintype_card]
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    change act (1, 0) x = x ↔ s x = x
    simp [act, h10]
  have hright : Fintype.card (AddAction.fixedBy X ((0, 1) : G)) = 0 := by
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun x => ?_⟩
    have hx : act (0, 1) x.val = x.val := x.property
    exact hfree x.val (by simpa [act] using hx)
  have hboth : Fintype.card (AddAction.fixedBy X ((1, 1) : G)) =
      Nat.card {x : X // s (t x) = x} := by
    rw [Nat.card_eq_fintype_card]
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    change act (1, 1) x = x ↔ s (t x) = x
    simp [act, h10]
  have henum : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hsum := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup G X
  rw [Fintype.sum_prod_type] at hsum
  simp only [henum, Finset.sum_insert, Finset.mem_singleton, h01, not_false_eq_true,
    Finset.sum_singleton] at hsum
  rw [show ((0, 0) : G) = 0 from rfl, hzero, hleft, hright, hboth] at hsum
  have hcard : Fintype.card G = 4 := by simp [G]
  rw [hcard] at hsum
  omega

end PartitionModFourResearch

namespace PartitionModFourResearch

abbrev R := Zsqrtd (-2)

def norm_formula (z : R) : z.norm = z.re ^ 2 + 2 * z.im ^ 2 := by
  simp [Zsqrtd.norm, pow_two]
  ring

instance : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have hn : a.norm * b.norm = 0 := by rw [← Zsqrtd.norm_mul, h, Zsqrtd.norm_zero]
    rcases mul_eq_zero.mp hn with ha | hb
    · exact Or.inl ((Zsqrtd.norm_eq_zero_iff (by decide : (-2 : ℤ) < 0) a).mp ha)
    · exact Or.inr ((Zsqrtd.norm_eq_zero_iff (by decide : (-2 : ℤ) < 0) b).mp hb)

instance : IsDomain R := NoZeroDivisors.to_isDomain R

def roundQuot (a n : ℤ) : ℤ := (2 * a + n) / (2 * n)

def roundQuot_bounds (a : ℤ) {n : ℤ} (hn : 0 < n) :
    -n ≤ 2 * (a - n * roundQuot a n) ∧ 2 * (a - n * roundQuot a n) ≤ n := by
  have hmod := Int.emod_nonneg (2 * a + n) (by omega : 2 * n ≠ 0)
  have hlt := Int.emod_lt_of_pos (2 * a + n) (by omega : 0 < 2 * n)
  have heq := Int.mul_ediv_add_emod (2 * a + n) (2 * n)
  dsimp [roundQuot]
  constructor <;> nlinarith

def quotient (x y : R) : R :=
  ⟨roundQuot (x * star y).re y.norm, roundQuot (x * star y).im y.norm⟩

def remainder (x y : R) : R := x - y * quotient x y

def norm_remainder_lt (x : R) {y : R} (hy : y ≠ 0) :
    (remainder x y).norm < y.norm := by
  have hn0 : y.norm ≠ 0 := by
    exact fun hz => hy ((Zsqrtd.norm_eq_zero_iff (by decide : (-2 : ℤ) < 0) y).mp hz)
  have hn : 0 < y.norm := lt_of_le_of_ne
    (Zsqrtd.norm_nonneg (by decide : (-2 : ℤ) ≤ 0) y) (Ne.symm hn0)
  let a := (x * star y).re - y.norm * (quotient x y).re
  let b := (x * star y).im - y.norm * (quotient x y).im
  have ha : -y.norm ≤ 2 * a ∧ 2 * a ≤ y.norm := by
    exact roundQuot_bounds (x * star y).re hn
  have hb : -y.norm ≤ 2 * b ∧ 2 * b ≤ y.norm := by
    exact roundQuot_bounds (x * star y).im hn
  have hax : 4 * a ^ 2 ≤ y.norm ^ 2 := by
    nlinarith [mul_nonneg (by omega : 0 ≤ y.norm - 2 * a)
      (by omega : 0 ≤ y.norm + 2 * a)]
  have hbx : 4 * b ^ 2 ≤ y.norm ^ 2 := by
    nlinarith [mul_nonneg (by omega : 0 ≤ y.norm - 2 * b)
      (by omega : 0 ≤ y.norm + 2 * b)]
  have hmul : remainder x y * star y = (⟨a, b⟩ : R) := by
    calc
      remainder x y * star y = x * star y - (y * star y) * quotient x y := by
        dsimp [remainder]
        ring
      _ = x * star y - (y.norm : R) * quotient x y := by
        rw [Zsqrtd.norm_eq_mul_conj]
      _ = _ := by ext <;> simp [a, b]
  have heq : (remainder x y).norm * y.norm = a ^ 2 + 2 * b ^ 2 := by
    rw [← Zsqrtd.norm_conj y, ← Zsqrtd.norm_mul, hmul, norm_formula]
  nlinarith

def natAbs_norm_remainder_lt (x : R) {y : R} (hy : y ≠ 0) :
    (remainder x y).norm.natAbs < y.norm.natAbs := by
  exact Int.natAbs_lt_natAbs_of_nonneg_of_lt
    (Zsqrtd.norm_nonneg (by decide : (-2 : ℤ) ≤ 0) _) (norm_remainder_lt x hy)

instance : EuclideanDomain R where
  toCommRing := inferInstance
  toNontrivial := inferInstance
  quotient := quotient
  remainder := remainder
  quotient_zero x := by ext <;> simp [quotient, roundQuot]
  quotient_mul_add_remainder_eq x y := by dsimp [remainder]; ring
  r := fun x y => x.norm.natAbs < y.norm.natAbs
  r_wellFounded := (measure fun x : R => x.norm.natAbs).wf
  remainder_lt := natAbs_norm_remainder_lt
  mul_left_not_lt x y hy := by
    apply not_lt_of_ge
    rw [Zsqrtd.norm_mul, Int.natAbs_mul]
    apply Nat.le_mul_of_pos_right
    exact Int.natAbs_pos.mpr (fun hz => hy
      ((Zsqrtd.norm_eq_zero_iff (by decide : (-2 : ℤ) < 0) y).mp hz))

def unit_values (u : Rˣ) : (u : R) = 1 ∨ (u : R) = -1 := by
  have hn : (u : R).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by decide : (-2 : ℤ) ≤ 0) _).mpr u.isUnit
  rw [norm_formula] at hn
  have hi : (u : R).im = 0 := by nlinarith [sq_nonneg (u : R).re]
  rw [hi] at hn
  have hr : (u : R).re = 1 ∨ (u : R).re = -1 := by
    have h : (u : R).re * (u : R).re = 1 := by nlinarith
    exact mul_self_eq_one_iff.mp h
  rcases hr with h | h
  · left; ext <;> simp [h, hi]
  · right; ext <;> simp [h, hi]

end PartitionModFourResearch

namespace PartitionModFourResearch

open scoped Classical

open UniqueFactorizationMonoid
open scoped BigOperators

section Divisors

variable {M : Type*} [CommMonoidWithZero M] [UniqueFactorizationMonoid M]
    [StrongNormalizationMonoid M] [Subsingleton Mˣ]

noncomputable def divisorFactorizationEquiv (n : M) (hn : n ≠ 0) :
    {d : M // d ∣ n} ≃ {f : M →₀ ℕ // f ≤ factorization n} := by
  classical
  refine
    { toFun := fun d => ⟨factorization d.val, ?_⟩
      invFun := fun f => ⟨f.val.toMultiset.prod, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hd : d.val ≠ 0 := ne_zero_of_dvd_ne_zero hn d.property
    change Multiset.toFinsupp (normalizedFactors d.val) ≤
      Multiset.toFinsupp (normalizedFactors n)
    exact Finsupp.orderIsoMultiset.symm.monotone
      ((dvd_iff_normalizedFactors_le_normalizedFactors hd hn).mp d.property)
  · have hm : f.val.toMultiset ≤ normalizedFactors n := by
      have h := Finsupp.orderIsoMultiset.monotone f.property
      simpa only [Finsupp.coe_orderIsoMultiset, factorization,
        Multiset.toFinsupp_toMultiset] using h
    exact (Multiset.prod_dvd_prod_of_le hm).trans (prod_normalizedFactors hn).dvd
  · intro d
    apply Subtype.ext
    change (Finsupp.toMultiset (factorization d.val)).prod = d.val
    rw [factorization, Multiset.toFinsupp_toMultiset]
    exact associated_iff_eq.mp
      (prod_normalizedFactors (ne_zero_of_dvd_ne_zero hn d.property))
  · intro f
    apply Subtype.ext
    change Multiset.toFinsupp (normalizedFactors f.val.toMultiset.prod) = f.val
    have hm : f.val.toMultiset ≤ normalizedFactors n := by
      have h := Finsupp.orderIsoMultiset.monotone f.property
      simpa only [Finsupp.coe_orderIsoMultiset, factorization,
        Multiset.toFinsupp_toMultiset] using h
    have hp : normalizedFactors f.val.toMultiset.prod = f.val.toMultiset :=
      normalizedFactors_prod_of_prime (fun p hp =>
        prime_of_normalized_factor p ((Multiset.subset_of_le hm) hp))
    rw [hp]
    exact Finsupp.toMultiset_toFinsupp f.val

def card_divisors_product (n : M) (hn : n ≠ 0) :
    Nat.card {d : M // d ∣ n} =
      ∏ p ∈ (factorization n).support, (factorization n p + 1) := by
  classical
  calc
    Nat.card {d : M // d ∣ n} = Nat.card {f : M →₀ ℕ // f ≤ factorization n} :=
      Nat.card_congr (divisorFactorizationEquiv n hn)
    _ = Nat.card ↥(Finset.Iic (factorization n)) := by
      apply Nat.card_congr
      exact Equiv.subtypeEquivRight fun f => by simp
    _ = (Finset.Iic (factorization n)).card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_coe _
    _ = _ := by simp [Finsupp.card_Iic]

end Divisors

end PartitionModFourResearch

namespace PartitionModFourResearch

open UniqueFactorizationMonoid

abbrev A := Associates R

noncomputable instance : StrongNormalizationMonoid A :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

def associated_cases {x y : R} (h : Associated x y) : x = y ∨ x = -y := by
  obtain ⟨u, hu⟩ := h
  rcases unit_values u with h | h
  · left; simpa [h] using hu
  · right
    have hy : -x = y := by simpa [h] using hu
    simpa using congrArg Neg.neg hy

def aNat : ℕ →* A :=
  Associates.mkMonoidHom.comp (Nat.castRingHom R).toMonoidHom

@[simp] lemma aNat_apply (n : ℕ) : aNat n = Associates.mk (n : R) := rfl

noncomputable def aNorm : A →* ℕ where
  toFun := Quotient.lift (fun z : R => z.norm.natAbs) (by
    intro x y h
    exact congrArg Int.natAbs (Zsqrtd.norm_eq_of_associated (by decide : (-2 : ℤ) ≤ 0) h))
  map_one' := by change (1 : R).norm.natAbs = 1; simp
  map_mul' x y := by
    induction x, y using Quotient.inductionOn₂ with
    | _ x y => exact (congrArg Int.natAbs (Zsqrtd.norm_mul x y)).trans (Int.natAbs_mul _ _)

@[simp] lemma aNorm_mk (z : R) : aNorm (Associates.mk z) = z.norm.natAbs := rfl

@[simp] lemma aNorm_nat (n : ℕ) : aNorm (aNat n) = n ^ 2 := by
  simp [Zsqrtd.norm_natCast, Int.natAbs_mul, pow_two]

def aNat_injective : Function.Injective aNat := by
  intro m n h
  have he := congrArg aNorm h
  rw [aNorm_nat, aNorm_nat] at he
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) he

def aConjFun : A → A := Quotient.map star (by
  intro x y h
  rcases associated_cases h with h | h
  · rw [h]
  · rw [h, star_neg]
    exact (Associated.refl (star y)).neg_left)

def aConjFun_involutive : Function.Involutive aConjFun := by
  intro x
  induction x using Quotient.inductionOn with
  | _ z => change Associates.mk (star (star z)) = Associates.mk z; rw [star_star]

def aConj : A ≃* A where
  toFun := aConjFun
  invFun := aConjFun
  left_inv := aConjFun_involutive
  right_inv := aConjFun_involutive
  map_mul' x y := by
    induction x, y using Quotient.inductionOn₂ with
    | _ z w =>
      change Associates.mk (star (z * w)) = Associates.mk (star z * star w)
      simp [mul_comm]

@[simp] lemma aConj_mk (z : R) : aConj (Associates.mk z) = Associates.mk (star z) := rfl
@[simp] lemma aConj_nat (n : ℕ) : aConj (aNat n) = aNat n := by simp [aNat_apply]
@[simp] lemma aConj_zero : aConj 0 = 0 := by
  change Associates.mk (star (0 : R)) = Associates.mk (0 : R)
  simp
@[simp] lemma aConj_aConj (x : A) : aConj (aConj x) = x := aConjFun_involutive x
@[simp] lemma aNorm_conj (x : A) : aNorm (aConj x) = aNorm x := by
  induction x using Quotient.inductionOn with
  | _ z => simp [Zsqrtd.norm_conj]

def mul_conj (x : A) : x * aConj x = aNat (aNorm x) := by
  induction x using Quotient.inductionOn with
  | _ z =>
    change Associates.mk (z * star z) = Associates.mk ((z.norm.natAbs : ℕ) : R)
    rw [← Zsqrtd.norm_eq_mul_conj]
    have hz : ((z.norm.natAbs : ℕ) : ℤ) = z.norm := by
      rw [Int.natCast_natAbs, abs_of_nonneg (Zsqrtd.norm_nonneg (by decide : (-2 : ℤ) ≤ 0) z)]
    congr 1
    simpa only [Int.cast_natCast] using congrArg (fun t : ℤ => (t : R)) hz.symm

def mk_int_natAbs (m : ℤ) : Associates.mk (m : R) = aNat m.natAbs := by
  apply Associates.mk_eq_mk_iff_associated.mpr
  have hm : ((m.natAbs : ℕ) : ℤ) = |m| := Int.natCast_natAbs m
  change Associated (m : R) ((m.natAbs : ℕ) : R)
  rcases le_total 0 m with h | h
  · have he : ((m.natAbs : ℕ) : ℤ) = m := hm.trans (abs_of_nonneg h)
    have he' : ((m.natAbs : ℕ) : R) = (m : R) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun t : ℤ => (t : R)) he
    simpa only [he'] using (Associated.refl (m : R))
  · have he : ((m.natAbs : ℕ) : ℤ) = -m := hm.trans (abs_of_nonpos h)
    have he' : ((m.natAbs : ℕ) : R) = -(m : R) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun t : ℤ => (t : R)) he
    rw [he']
    exact (Associated.refl (m : R)).neg_right

def fixed_conj_iff_nat (x : A) (hodd : Odd (aNorm x)) :
    aConj x = x ↔ ∃ n : ℕ, x = aNat n := by
  constructor
  · induction x using Quotient.inductionOn with
    | _ z =>
      intro hz
      have ho : Odd z.norm := by
        have he : ((z.norm.natAbs : ℕ) : ℤ) = z.norm := by
          rw [Int.natCast_natAbs,
            abs_of_nonneg (Zsqrtd.norm_nonneg (by decide : (-2 : ℤ) ≤ 0) z)]
        rw [aNorm_mk] at hodd
        have ho' : Odd (((z.norm.natAbs : ℕ) : ℤ)) := by exact_mod_cast hodd
        rwa [he] at ho'
      have ha : Associated (star z) z := Associates.mk_eq_mk_iff_associated.mp hz
      rcases associated_cases ha with h | h
      · have hi : z.im = 0 := by
          have := congrArg Zsqrtd.im h
          simp at this
          omega
        refine ⟨z.re.natAbs, ?_⟩
        have hz' : z = (z.re : R) := by ext <;> simp [hi]
        exact (congrArg Associates.mk hz').trans (mk_int_natAbs z.re)
      · have hr : z.re = 0 := by
          have := congrArg Zsqrtd.re h
          simp at this
          omega
        obtain ⟨k, hk⟩ := ho
        rw [norm_formula, hr] at hk
        omega
  · rintro ⟨n, rfl⟩
    exact aConj_nat n

def aNat_dvd_aNat (m n : ℕ) : aNat m ∣ aNat n ↔ m ∣ n := by
  rw [aNat_apply, aNat_apply, Associates.mk_dvd_mk]
  constructor
  · rintro ⟨z, hz⟩
    have he : (n : ℤ) = (m : ℤ) * z.re := by
      simpa using congrArg Zsqrtd.re hz
    exact_mod_cast (show (m : ℤ) ∣ (n : ℤ) from ⟨z.re, he⟩)
  · rintro ⟨k, rfl⟩
    exact ⟨(k : R), by simp⟩

def odd_norm_of_dvd_nat {x : A} {N : ℕ} (hN : Odd N) (hx : x ∣ aNat N) :
    Odd (aNorm x) := by
  have hn2 : Odd (N ^ 2) := hN.pow
  apply hn2.of_dvd_nat
  have hd : aNorm x ∣ aNorm (aNat N) := map_dvd aNorm hx
  rw [aNorm_nat] at hd
  exact hd

end PartitionModFourResearch

namespace PartitionModFourResearch.GenericDivisors

variable {C : Type*} [CommMonoidWithZero C] [IsCancelMulZero C]

abbrev Divisors (n : C) := {d : C // d ∣ n}

noncomputable def complement (n : C) (d : Divisors n) : Divisors n :=
  ⟨Classical.choose d.property, ⟨d.val, by
    rw [mul_comm]
    exact Classical.choose_spec d.property⟩⟩

def complement_spec (n : C) (d : Divisors n) :
    d.val * (complement n d).val = n := (Classical.choose_spec d.property).symm

def divisor_ne_zero {n : C} (hn : n ≠ 0) (d : Divisors n) : d.val ≠ 0 :=
  ne_zero_of_dvd_ne_zero hn d.property

def complement_unique {n : C} (hn : n ≠ 0) (d u : Divisors n)
    (h : d.val * u.val = n) : u = complement n d := by
  apply Subtype.ext
  exact mul_left_cancel₀ (divisor_ne_zero hn d) (h.trans (complement_spec n d).symm)

def complement_involutive {n : C} (hn : n ≠ 0) :
    Function.Involutive (complement n) := by
  intro d
  symm
  apply complement_unique hn (complement n d) d
  rw [mul_comm, complement_spec]

def complement_fixedpoint_free {n : C} (hn : ¬IsSquare n) :
    ∀ d : Divisors n, complement n d ≠ d := by
  intro d h
  apply hn
  refine ⟨d.val, ?_⟩
  have he := complement_spec n d
  rw [h] at he
  exact he.symm

def conjugate (c : C ≃* C) (n : C) (hc : c n = n) (d : Divisors n) : Divisors n :=
  ⟨c d.val, by
    obtain ⟨z, hz⟩ := d.property
    refine ⟨c z, ?_⟩
    rw [← map_mul, ← hz, hc]⟩

def conjugate_involutive (c : C ≃* C) (hc : Function.Involutive c)
    (n : C) (hn : c n = n) : Function.Involutive (conjugate c n hn) := by
  intro d
  apply Subtype.ext
  exact hc d.val

def conjugate_complement_commute (c : C ≃* C) {n : C}
    (hn : n ≠ 0) (hc : c n = n) :
    Function.Commute (conjugate c n hc) (complement n) := by
  intro d
  apply complement_unique hn (conjugate c n hc d)
  change c d.val * c (complement n d).val = n
  rw [← map_mul, complement_spec, hc]

def fixed_card_mod_four [UniqueFactorizationMonoid C] [Subsingleton Cˣ]
    (c : C ≃* C) (hc : Function.Involutive c) (n : C) (hn : n ≠ 0)
    (hreal : c n = n) (hns : ¬IsSquare n)
    (hdiv : Nat.card (Divisors n) % 4 = 0)
    (hnorm : Nat.card {d : Divisors n //
      conjugate c n hreal (complement n d) = d} % 4 = 2) :
    Nat.card {d : Divisors n // conjugate c n hreal d = d} % 4 = 2 := by
  classical
  letI : Fintype Cˣ := Fintype.ofFinite _
  letI : Fintype (Divisors n) :=
    UniqueFactorizationMonoid.fintypeSubtypeDvd n hn
  rw [Nat.card_eq_fintype_card] at hdiv
  exact PartitionModFourResearch.fixed_card_two
    (conjugate c n hreal) (complement n)
    (conjugate_involutive c hc n hreal) (complement_involutive hn)
    (conjugate_complement_commute c hn hreal)
    (complement_fixedpoint_free hns) hdiv hnorm

end PartitionModFourResearch.GenericDivisors

namespace PartitionModFourResearch

open scoped Classical

open UniqueFactorizationMonoid
open scoped BigOperators

section ConjugateCount

variable {C : Type*} [CommMonoidWithZero C] [UniqueFactorizationMonoid C]
    [StrongNormalizationMonoid C] [Subsingleton Cˣ]

def exists_odd_factorization (n : C) (hn : n ≠ 0) (hns : ¬IsSquare n) :
    ∃ p : C, Odd (factorization n p) := by
  classical
  by_contra hex
  have hall (p : C) : Even (factorization n p) :=
    Nat.not_odd_iff_even.mp (fun hp => hex ⟨p, hp⟩)
  let f : C →₀ ℕ := (factorization n).mapRange (fun k => k / 2) (by decide)
  have htwice : f + f = factorization n := by
    ext p
    change factorization n p / 2 + factorization n p / 2 = factorization n p
    obtain ⟨k, hk⟩ := hall p
    omega
  have hm : f.toMultiset + f.toMultiset = normalizedFactors n := by
    rw [← Finsupp.toMultiset_add, htwice, factorization,
      Multiset.toFinsupp_toMultiset]
  apply hns
  refine ⟨f.toMultiset.prod, ?_⟩
  have hprod : (normalizedFactors n).prod = n :=
    associated_iff_eq.mp (prod_normalizedFactors hn)
  calc
    n = (normalizedFactors n).prod := hprod.symm
    _ = (f.toMultiset + f.toMultiset).prod := congrArg Multiset.prod hm.symm
    _ = f.toMultiset.prod * f.toMultiset.prod := Multiset.prod_add _ _

def factorization_map_equiv (c : C ≃* C) (hc0 : c 0 = 0)
    {a p : C} (ha : a ≠ 0) (hp : Irreducible p) :
    factorization (c a) (c p) = factorization a p := by
  classical
  have hca : c a ≠ 0 := by
    intro h
    exact ha (c.injective (h.trans hc0.symm))
  have hpc : Irreducible (c p) := (MulEquiv.irreducible_iff c).mpr hp
  have hleft := multiplicity_eq_count_normalizedFactors hpc hca
  have hright := multiplicity_eq_count_normalizedFactors hp ha
  have hn (x : C) : normalize x = x :=
    (associated_iff_eq.mp (associated_normalize x)).symm
  simpa only [hn, factorization_eq_count] using
    (hleft.symm.trans ((multiplicity_map_eq c).trans hright))

def four_dvd_card_divisors_of_norm (c : C ≃* C)
    (hc : Function.Involutive c) (hc0 : c 0 = 0)
    (n z : C) (hn : n ≠ 0) (hnc : c n = n)
    (hns : ¬IsSquare n) (hz : n = z * c z) :
    4 ∣ Nat.card {d : C // d ∣ n} := by
  classical
  have hz0 : z ≠ 0 := by
    intro h
    exact hn (by simp [hz, h])
  have hcz0 : c z ≠ 0 := by
    intro h
    exact hz0 (c.injective (h.trans hc0.symm))
  obtain ⟨p, hpodd⟩ := exists_odd_factorization n hn hns
  have hp0 : factorization n p ≠ 0 := by obtain ⟨k, hk⟩ := hpodd; omega
  have hpmem : p ∈ (factorization n).support := Finsupp.mem_support_iff.mpr hp0
  have hpf : p ∈ normalizedFactors n := by
    simpa only [support_factorization, Multiset.mem_toFinset] using hpmem
  have hp : Irreducible p := irreducible_of_normalized_factor p hpf
  have hneq : p ≠ c p := by
    intro h
    have he := factorization_map_equiv c hc0 hz0 hp
    rw [← h] at he
    have hfac : factorization n p = factorization z p + factorization (c z) p := by
      rw [hz, factorization_mul hz0 hcz0, Finsupp.add_apply]
    obtain ⟨k, hk⟩ := hpodd
    omega
  have hsame : factorization n (c p) = factorization n p := by
    simpa only [hnc] using factorization_map_equiv c hc0 hn hp
  have hcpmem : c p ∈ (factorization n).support :=
    Finsupp.mem_support_iff.mpr (by rw [hsame]; exact hp0)
  have hp2 : 2 ∣ factorization n p + 1 := by
    obtain ⟨k, hk⟩ := hpodd
    omega
  have hcp2 : 2 ∣ factorization n (c p) + 1 := by simpa [hsame] using hp2
  have hsub : ({p, c p} : Finset C) ⊆ (factorization n).support := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hpmem
    · exact hcpmem
  have hprod := Finset.prod_dvd_prod_of_subset {p, c p}
    (factorization n).support (fun q => factorization n q + 1) hsub
  rw [Finset.prod_pair hneq] at hprod
  rw [card_divisors_product n hn]
  exact (show 4 ∣ (factorization n p + 1) * (factorization n (c p) + 1) by
    simpa using Nat.mul_dvd_mul hp2 hcp2).trans hprod

end ConjugateCount

end PartitionModFourResearch

namespace PartitionModFourResearch

open GenericDivisors UniqueFactorizationMonoid

@[simp] lemma aNorm_zero : aNorm 0 = 0 := by
  change (0 : R).norm.natAbs = 0
  simp

def aNat_ne_zero {N : ℕ} (hN : N ≠ 0) : aNat N ≠ 0 := by
  simpa only [aNat_apply, ne_eq, Associates.mk_eq_zero, Nat.cast_eq_zero] using hN

def square_injective_associates {a b : A} (h : a * a = b * b) : a = b := by
  apply le_antisymm
  · change a ∣ b
    apply (pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    simp only [pow_two]
    rw [h]
  · change b ∣ a
    apply (pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    simp only [pow_two]
    rw [h]

def square_nat_of_square_associates (N : ℕ) (hN : Odd N)
    (hs : IsSquare (aNat N)) : IsSquare N := by
  obtain ⟨a, ha⟩ := hs
  have hnorm : aNorm a = N := by
    have he := congrArg aNorm ha
    rw [aNorm_nat, map_mul] at he
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) (by simpa [pow_two] using he.symm)
  have hconj : aConj a = a := by
    apply square_injective_associates
    rw [← map_mul, ← ha, aConj_nat, ha]
  obtain ⟨k, hk⟩ := (fixed_conj_iff_nat a (hnorm ▸ hN)).mp hconj
  refine ⟨k, ?_⟩
  apply aNat_injective
  simpa only [hk, map_mul] using ha

noncomputable def rationalFixedEquiv (N : ℕ) (hN : Odd N) :
    {k : ℕ // k ∣ N} ≃
      {d : Divisors (aNat N) // conjugate aConj (aNat N) (aConj_nat N) d = d} := by
  classical
  let f : {k : ℕ // k ∣ N} →
      {d : Divisors (aNat N) // conjugate aConj (aNat N) (aConj_nat N) d = d} :=
    fun k => ⟨⟨aNat k.val, (aNat_dvd_aNat _ _).mpr k.property⟩, by
      apply Subtype.ext
      exact aConj_nat k.val⟩
  apply Equiv.ofBijective f
  constructor
  · intro k l h
    apply Subtype.ext
    apply aNat_injective
    exact congrArg (fun x => x.val.val) h
  · intro y
    have hy : aConj y.val.val = y.val.val := congrArg Subtype.val y.property
    obtain ⟨k, hk⟩ := (fixed_conj_iff_nat y.val.val
      (odd_norm_of_dvd_nat hN y.val.property)).mp hy
    have hkd : k ∣ N := (aNat_dvd_aNat k N).mp (by
      rw [← hk]
      exact y.val.property)
    refine ⟨⟨k, hkd⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hk.symm

def card_rational_fixed (N : ℕ) (hN : Odd N) :
    Nat.card {d : Divisors (aNat N) //
      conjugate aConj (aNat N) (aConj_nat N) d = d} = N.divisors.card := by
  classical
  calc
    _ = Nat.card {k : ℕ // k ∣ N} := Nat.card_congr (rationalFixedEquiv N hN).symm
    _ = Nat.card ↥N.divisors := by
      have hN0 : N ≠ 0 := by obtain ⟨k, hk⟩ := hN; omega
      apply Nat.card_congr
      exact Equiv.subtypeEquivRight fun k => by
        simp [Nat.mem_divisors, hN0]
    _ = _ := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_coe _

def norm_fixed_iff (N : ℕ) (hN : N ≠ 0) (d : Divisors (aNat N)) :
    conjugate aConj (aNat N) (aConj_nat N) (complement (aNat N) d) = d ↔
      aNorm d.val = N := by
  constructor
  · intro h
    have he : aConj (complement (aNat N) d).val = d.val := congrArg Subtype.val h
    have he' : (complement (aNat N) d).val = aConj d.val := by
      have := congrArg aConj he
      simpa only [aConj_aConj] using this
    apply aNat_injective
    rw [← mul_conj, ← he', complement_spec]
  · intro h
    have he : d.val * aConj d.val = aNat N := by rw [mul_conj, h]
    have hz := divisor_ne_zero (aNat_ne_zero hN) d
    have hcomp : (complement (aNat N) d).val = aConj d.val :=
      mul_left_cancel₀ hz ((complement_spec _ d).trans he.symm)
    apply Subtype.ext
    change aConj (complement (aNat N) d).val = d.val
    rw [hcomp, aConj_aConj]

noncomputable def normFixedEquiv (N : ℕ) (hN : N ≠ 0) :
    {d : Divisors (aNat N) //
      conjugate aConj (aNat N) (aConj_nat N) (complement (aNat N) d) = d} ≃
      {a : A // aNorm a = N} := by
  classical
  refine (Equiv.subtypeEquivRight (norm_fixed_iff N hN)).trans ?_
  refine
    { toFun := fun d => ⟨d.val.val, d.property⟩
      invFun := fun a => ⟨⟨a.val, ⟨aConj a.val, ?_⟩⟩, a.property⟩
      left_inv := fun d => rfl
      right_inv := fun a => rfl }
  rw [mul_conj, a.property]

end PartitionModFourResearch

namespace PartitionModFourResearch

open GenericDivisors

def divisor_mod_four_of_norm_fiber (N : ℕ) (hN : Odd N)
    (hns : ¬ IsSquare N)
    (hfiber : Nat.card {a : A // aNorm a = N} % 4 = 2) :
    N.divisors.card % 4 = 2 := by
  classical
  have hN0 : N ≠ 0 := by obtain ⟨k, hk⟩ := hN; omega
  have hn0 : aNat N ≠ 0 := aNat_ne_zero hN0
  have hnsA : ¬ IsSquare (aNat N) :=
    fun hs => hns (square_nat_of_square_associates N hN hs)
  have hex : ∃ a : A, aNorm a = N := by
    by_contra h
    haveI : IsEmpty {a : A // aNorm a = N} :=
      ⟨fun a => h ⟨a.val, a.property⟩⟩
    simp at hfiber
  obtain ⟨z, hz⟩ := hex
  have hfour : 4 ∣ Nat.card (Divisors (aNat N)) :=
    four_dvd_card_divisors_of_norm aConj aConj_aConj aConj_zero
      (aNat N) z hn0 (aConj_nat N) hnsA (by rw [mul_conj, hz])
  have hnorm : Nat.card {d : Divisors (aNat N) //
      conjugate aConj (aNat N) (aConj_nat N)
        (complement (aNat N) d) = d} % 4 = 2 := by
    rw [Nat.card_congr (normFixedEquiv N hN0)]
    exact hfiber
  have hfix := fixed_card_mod_four aConj aConj_aConj (aNat N) hn0
    (aConj_nat N) hnsA (Nat.mod_eq_zero_of_dvd hfour) hnorm
  rwa [card_rational_fixed N hN] at hfix

def PosNorm (N : ℕ) := {z : R // z.norm = (N : ℤ) ∧ 0 < z.re}

def norm_eq_nat_of_abs {z : R} {N : ℕ} (h : z.norm.natAbs = N) :
    z.norm = (N : ℤ) := by
  have he := congrArg (fun n : ℕ => (n : ℤ)) h
  rwa [Int.natCast_natAbs,
    abs_of_nonneg (Zsqrtd.norm_nonneg (by decide : (-2 : ℤ) ≤ 0) z)] at he

def norm_re_ne_zero {z : R} {N : ℕ} (hN : Odd N)
    (h : z.norm = (N : ℤ)) : z.re ≠ 0 := by
  intro hr
  obtain ⟨k, hk⟩ := hN
  rw [norm_formula, hr] at h
  have hk' : (N : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
  omega

noncomputable def positiveNormEquiv (N : ℕ) (hN : Odd N) :
    PosNorm N ≃ {a : A // aNorm a = N} := by
  classical
  let f : PosNorm N → {a : A // aNorm a = N} := fun z =>
    ⟨Associates.mk z.val, by simp [z.property.1]⟩
  apply Equiv.ofBijective f
  constructor
  · intro z w h
    have he : Associates.mk z.val = Associates.mk w.val := congrArg Subtype.val h
    rcases associated_cases (Associates.mk_eq_mk_iff_associated.mp he) with he | he
    · exact Subtype.ext he
    · have hr := congrArg Zsqrtd.re he
      simp only [Zsqrtd.re_neg] at hr
      have hz := z.property.2
      have hw := w.property.2
      omega
  · intro a
    obtain ⟨z, hz⟩ := Associates.mk_surjective a.val
    have hn : z.norm = (N : ℤ) := norm_eq_nat_of_abs (by
      change aNorm (Associates.mk z) = N
      rw [hz, a.property])
    have hr : z.re ≠ 0 := norm_re_ne_zero hN hn
    by_cases hp : 0 < z.re
    · refine ⟨⟨z, hn, hp⟩, ?_⟩
      exact Subtype.ext hz
    · refine ⟨⟨-z, ?_, ?_⟩, ?_⟩
      · simpa only [Zsqrtd.norm_neg] using hn
      · simp only [Zsqrtd.re_neg]
        omega
      · apply Subtype.ext
        change Associates.mk (-z) = a.val
        rw [← hz]
        apply Associates.mk_eq_mk_iff_associated.mpr
        exact (Associated.refl z).neg_left

def PosBothNorm (N : ℕ) :=
  {z : R // z.norm = (N : ℤ) ∧ 0 < z.re ∧ 0 < z.im}

def norm_im_ne_zero {z : R} {N : ℕ} (hN : ¬ IsSquare N)
    (h : z.norm = (N : ℤ)) : z.im ≠ 0 := by
  intro hi
  apply hN
  apply Int.isSquare_natCast_iff.mp
  refine ⟨z.re, ?_⟩
  rw [norm_formula, hi] at h
  nlinarith

noncomputable def bothSignsEquiv (N : ℕ) (hN : ¬ IsSquare N) :
    PosBothNorm N × Bool ≃ PosNorm N := by
  classical
  let f : PosBothNorm N × Bool → PosNorm N := fun z =>
    if z.2 then ⟨z.1.val, z.1.property.1, z.1.property.2.1⟩
    else ⟨star z.1.val, by simpa only [Zsqrtd.norm_conj] using z.1.property.1,
      by simpa only [Zsqrtd.re_star] using z.1.property.2.1⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨z, b⟩ ⟨w, c⟩ he
    have he' := congrArg Subtype.val he
    have hz := z.property.2.2
    have hw := w.property.2.2
    cases b <;> cases c
    · have he'' : star z.val = star w.val := he'
      exact Prod.ext (Subtype.ext (star_injective he'')) rfl
    · have he'' : star z.val = w.val := he'
      have him := congrArg Zsqrtd.im he''
      simp only [Zsqrtd.im_star] at him
      omega
    · have he'' : z.val = star w.val := he'
      have him := congrArg Zsqrtd.im he''
      simp only [Zsqrtd.im_star] at him
      omega
    · have he'' : z.val = w.val := he'
      exact Prod.ext (Subtype.ext he'') rfl
  · intro z
    have hi : z.val.im ≠ 0 := norm_im_ne_zero hN z.property.1
    by_cases hp : 0 < z.val.im
    · refine ⟨(⟨z.val, z.property.1, z.property.2, hp⟩, true), ?_⟩
      rfl
    · refine ⟨(⟨star z.val, ?_, ?_, ?_⟩, false), ?_⟩
      · simpa only [Zsqrtd.norm_conj] using z.property.1
      · simpa only [Zsqrtd.re_star] using z.property.2
      · simp only [Zsqrtd.im_star]
        omega
      · apply Subtype.ext
        exact star_star z.val

def norm_fiber_card (N : ℕ) (hN : Odd N) (hns : ¬ IsSquare N) :
    Nat.card {a : A // aNorm a = N} = 2 * Nat.card (PosBothNorm N) := by
  calc
    _ = Nat.card (PosNorm N) := Nat.card_congr (positiveNormEquiv N hN).symm
    _ = Nat.card (PosBothNorm N × Bool) := Nat.card_congr (bothSignsEquiv N hns).symm
    _ = 2 * Nat.card (PosBothNorm N) := by simp [Nat.card_prod, mul_comm]

end PartitionModFourResearch

namespace PartitionModFourResearch

private def norm_eight_imaginary :
    ∀ x y : ZMod 8, x ^ 2 + 2 * y ^ 2 = 1 → y.val % 2 = 0 := by decide

private def norm_three_imaginary :
    ∀ x y : ZMod 3, x ^ 2 + 2 * y ^ 2 = 1 → y = 0 := by decide

def six_dvd_imaginary {z : R} {n : ℕ} (hz : z.norm = (24 * n + 1 : ℕ)) :
    (6 : ℤ) ∣ z.im := by
  have h : z.re ^ 2 + 2 * z.im ^ 2 = (24 : ℤ) * n + 1 := by
    simpa only [norm_formula, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hz
  have h8 : (z.re : ZMod 8) ^ 2 + 2 * (z.im : ZMod 8) ^ 2 = 1 := by
    have he : (z.re ^ 2 + 2 * z.im ^ 2) % 8 = (1 : ℤ) % 8 := by rw [h]; omega
    have hc := (ZMod.intCast_eq_intCast_iff' (z.re ^ 2 + 2 * z.im ^ 2) 1 8).mpr he
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using hc
  have h3 : (z.re : ZMod 3) ^ 2 + 2 * (z.im : ZMod 3) ^ 2 = 1 := by
    have he : (z.re ^ 2 + 2 * z.im ^ 2) % 3 = (1 : ℤ) % 3 := by rw [h]; omega
    have hc := (ZMod.intCast_eq_intCast_iff' (z.re ^ 2 + 2 * z.im ^ 2) 1 3).mpr he
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using hc
  have hb2 := norm_eight_imaginary (z.re : ZMod 8) (z.im : ZMod 8) h8
  have hb2' : (((z.im : ZMod 8).val : ℤ) % 2) = 0 := by exact_mod_cast hb2
  rw [ZMod.val_intCast] at hb2'
  have hb3 : (3 : ℤ) ∣ z.im :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (norm_three_imaginary _ _ h3)
  omega

noncomputable def quadraticNormEquiv (n : ℕ) :
    PositiveQuadraticReps n ≃ PosBothNorm (24 * n + 1) := by
  classical
  let f : PositiveQuadraticReps n → PosBothNorm (24 * n + 1) := fun uv =>
    ⟨⟨(uv.val.1 : ℤ), 6 * (uv.val.2 : ℤ)⟩, by
      constructor
      · rw [norm_formula]
        have he : (24 * n + 1 : ℕ) = uv.val.1 ^ 2 + 72 * uv.val.2 ^ 2 :=
          uv.property.2.2
        have he' : ((24 * n + 1 : ℕ) : ℤ) =
            (uv.val.1 : ℤ) ^ 2 + 72 * (uv.val.2 : ℤ) ^ 2 := by exact_mod_cast he
        change (uv.val.1 : ℤ) ^ 2 + 2 * (6 * (uv.val.2 : ℤ)) ^ 2 = _
        nlinarith
      · constructor
        · change (0 : ℤ) < (uv.val.1 : ℤ)
          exact_mod_cast uv.property.1
        · change 0 < 6 * (uv.val.2 : ℤ)
          have hp : (0 : ℤ) < uv.val.2 := by exact_mod_cast uv.property.2.1
          omega⟩
  apply Equiv.ofBijective f
  constructor
  · intro uv xy he
    have hv := congrArg Subtype.val he
    have hr := congrArg Zsqrtd.re hv
    have hi := congrArg Zsqrtd.im hv
    apply Subtype.ext
    apply Prod.ext
    · change (uv.val.1 : ℤ) = (xy.val.1 : ℤ) at hr
      exact_mod_cast hr
    · change 6 * (uv.val.2 : ℤ) = 6 * (xy.val.2 : ℤ) at hi
      exact_mod_cast (show (uv.val.2 : ℤ) = xy.val.2 by omega)
  · intro z
    obtain ⟨v, hv⟩ := six_dvd_imaginary z.property.1
    have hr : 0 < z.val.re := z.property.2.1
    have hvp : 0 < v := by
      have hi := z.property.2.2
      rw [hv] at hi
      omega
    have hu : ((z.val.re.toNat : ℕ) : ℤ) = z.val.re :=
      Int.toNat_of_nonneg (le_of_lt hr)
    have hvn : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg (le_of_lt hvp)
    have hrep : 24 * n + 1 = z.val.re.toNat ^ 2 + 72 * v.toNat ^ 2 := by
      have he := z.property.1
      rw [norm_formula, hv] at he
      have he' : ((24 * n + 1 : ℕ) : ℤ) =
          (z.val.re.toNat : ℤ) ^ 2 + 72 * (v.toNat : ℤ) ^ 2 := by
        rw [hu, hvn]
        nlinarith
      exact_mod_cast he'
    refine ⟨⟨(z.val.re.toNat, v.toNat), ?_, ?_, hrep⟩, ?_⟩
    · omega
    · omega
    · apply Subtype.ext
      change (⟨(z.val.re.toNat : ℤ), 6 * (v.toNat : ℤ)⟩ : R) = z.val
      ext <;> simp only [hu, hvn, hv]

def divisor_mod_four_of_quadratic_reps (n : ℕ)
    (hns : ¬ IsSquare (24 * n + 1))
    (hcount : Odd (Nat.card (PositiveQuadraticReps n))) :
    (24 * n + 1).divisors.card % 4 = 2 := by
  apply divisor_mod_four_of_norm_fiber _ (by exact ⟨12 * n, by omega⟩) hns
  rw [norm_fiber_card _ (by exact ⟨12 * n, by omega⟩) hns,
    Nat.card_congr (quadraticNormEquiv n).symm]
  obtain ⟨k, hk⟩ := hcount
  omega

end PartitionModFourResearch

/- This file is the final target instantiation. Its helpers are assembled from
our private Mathlib-only files; it is never compiled locally as a scratch file. -/

open PowerSeries
open scoped BigOperators Topology PowerSeries.WithPiTopology

theorem OMA.solution : OMA.R_oeis_a386703_R1_H3_R1.H1 := by
  classical
  intro n _ hns _ hq
  haveI : Fact (1 < (4 : ℕ)) := ⟨by decide⟩
  letI : TopologicalSpace (ZMod 4) := ⊥
  letI : DiscreteTopology (ZMod 4) := ⟨rfl⟩
  let Q : (ZMod 4)⟦X⟧ := PowerSeries.mk fun k => (OMA.S_oeis_a386703.q k : ZMod 4)
  let E : (ZMod 4)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 4)
  let D : (ZMod 4)⟦X⟧ := PowerSeries.mk fun k => (k.divisors.card : ZMod 4)
  let U := PartitionModFourResearch.UnsignedPentagonal.unsignedProduct (ZMod 4)
  have hQ : HasProd (fun i : ℕ =>
      1 + (PowerSeries.X : (ZMod 4)⟦X⟧) ^ (i + 1)) Q := by
    have hp := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted
      (ZMod 4) (m := 2) (by decide)
    simp_rw [Nat.Partition.countRestricted_two] at hp
    have hfactor (i : ℕ) :
        (∑ j ∈ Finset.range 2, (PowerSeries.X : (ZMod 4)⟦X⟧) ^ ((i + 1) * j)) =
          1 + PowerSeries.X ^ (i + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp
    simp_rw [hfactor] at hp
    exact hp
  have hE : HasProd (fun i : ℕ =>
      1 - (PowerSeries.X : (ZMod 4)⟦X⟧) ^ (i + 1)) E :=
    PowerSeries.WithPiTopology.hasProd_one_sub_X_pow (ZMod 4)
  have hEq : Q = E * (1 + 2 * D) := PartitionModFour.strict_series_mod_four
  have hU : U = Q * (1 + 2 * D.expand 3 (by decide)) :=
    PartitionModFourResearch.UnsignedPentagonal.unsigned_mod_four Q E D hQ hE hEq
  have hUn : U.coeff n = 0 := by
    have hn : n ∉ Set.range pentagonal := fun h =>
      hns ((OMA.R_oeis_a386703_R1.pentagonal_iff_square n).mp h)
    simpa only [U, if_neg hn] using
      PartitionModFourResearch.UnsignedPentagonal.unsigned_product_coeff (ZMod 4) n
  have hD (k : ℕ) : 2 * D.coeff k =
      if k ≠ 0 ∧ IsSquare k then 2 else 0 := by
    simpa only [D, PowerSeries.coeff_mk] using PartitionModFour.twice_divisor_card k
  have hQtwo (k : ℕ) : 2 * Q.coeff k =
      if IsSquare (24 * k + 1) then 2 else 0 := by
    simpa only [Q, PowerSeries.coeff_mk] using
      PartitionModFourResearch.twice_partition_coefficient OMA.S_oeis_a386703.q
        OMA.R_oeis_a386703_R1.even_q_iff_nonsquare k
  have hQn : Q.coeff n = 2 := by
    simpa only [Q, PowerSeries.coeff_mk, Nat.cast_ofNat] using
      (ZMod.natCast_eq_natCast_iff' (OMA.S_oeis_a386703.q n) 2 4).mpr (by simpa using hq)
  have hcount := PartitionModFourResearch.quadratic_count_odd Q D U n hU hUn hQtwo hD hQn
  exact PartitionModFourResearch.divisor_mod_four_of_quadratic_reps n hns hcount
