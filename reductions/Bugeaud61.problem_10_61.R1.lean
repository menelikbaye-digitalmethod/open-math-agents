import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_61
import Mathlib

-- Reduction Bugeaud61.problem_10_61.R1 of Bugeaud Collection of Conjectures and Open Questions: Pisot orbits on the Cantor set
-- Credit: @alexbesp18
/-!
The remaining cubic trinomial coefficients form a finite range. Other noninteger
Pisot bases are split by the degree of their rational minimal polynomial.

For the completed cubic cases, an integer power trace splits a Cantor orbit into
a finite conjugate correction and a shifted digit tail. Exact finite digit
calculations give the closed gap [0.38742, 0.38754] at coefficient 6 and
[0.499, 0.501] at coefficient 7. For coefficients ≥ 100 a geometric bound on
the trace error gives the common closed gap [2/5, 3/5]. The integer-base case
uses the two pieces of the Cantor set at its first digit.

Stephan's *Criteria for Problem 10.61* already uses trace splitting (Lemma 2.2)
and proves the all-times existence of an omitted arc for this cubic family at
coefficients ≥ 8 (Theorems 5.2 and 5.4). His numerical census also gives a
confinement certificate for coefficient 6 with a different omitted interval.
The coefficient-seven instance is below his covering threshold and outside the
census. See https://aixiv.online/abs/2609.01723 and the linked paper and data.
-/

open Bugeaud61 Finset Filter Polynomial
open scoped BigOperators Topology

namespace OMA.R_Bugeaud61_problem_10_61_R1

private def digit (ε : ℕ → Bool) (j : ℕ) : ℝ := if ε j then 1 else 0

private theorem digit_nonneg (ε : ℕ → Bool) (j : ℕ) : 0 ≤ digit ε j := by
  unfold digit
  split <;> norm_num

private theorem digit_le_one (ε : ℕ → Bool) (j : ℕ) : digit ε j ≤ 1 := by
  unfold digit
  split <;> norm_num

private theorem digit_mul_le (ε : ℕ → Bool) (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    digit ε j * x ≤ x := by
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (digit_le_one ε j) hx

private theorem digit_series_summable {α : ℝ} (hα : 1 < α) (ε : ℕ → Bool) :
    Summable (fun k => digit ε k * α⁻¹ ^ (k + 1)) := by
  have ha : 0 < α := by linarith
  have summable : Summable (fun k : ℕ => α⁻¹ ^ (k + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hα))
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (digit_nonneg ε n) (by positivity))
    (fun n => digit_mul_le ε n (by positivity)) summable

private theorem cantor_bounds {α : ℝ} (hα : 1 < α) (ε : ℕ → Bool) :
    0 ≤ cantorPoint α ε ∧ cantorPoint α ε ≤ 1 := by
  have ha : 0 < α := by linarith
  have hr : 0 ≤ α⁻¹ := by positivity
  have hr' : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have summable : Summable (fun k : ℕ => α⁻¹ ^ (k + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hr hr')
  have htail : (∑' k : ℕ, α⁻¹ ^ (k + 1)) = (α - 1)⁻¹ := by
    simp only [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one hr hr']
    field_simp [ha.ne', show α - 1 ≠ 0 by linarith, show 1 - α⁻¹ ≠ 0 by linarith]
  have hsum := (digit_series_summable hα ε).tsum_le_tsum
    (fun n => digit_mul_le ε n (by positivity)) summable
  change 0 ≤ (α - 1) * (∑' k, digit ε k * α⁻¹ ^ (k + 1)) ∧
    (α - 1) * (∑' k, digit ε k * α⁻¹ ^ (k + 1)) ≤ 1
  refine ⟨mul_nonneg (sub_nonneg.mpr hα.le) (tsum_nonneg fun n =>
    mul_nonneg (digit_nonneg ε n) (by positivity)), ?_⟩
  rw [htail] at hsum
  simpa [mul_inv_cancel₀ (show α - 1 ≠ 0 by linarith)] using
    mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hα.le)

private theorem cantor_shift {α : ℝ} (hα : 1 < α) (ε : ℕ → Bool) :
    cantorPoint α ε * α = digit ε 0 * (α - 1) + cantorPoint α (fun j => ε (j + 1)) := by
  have ha : α ≠ 0 := by linarith
  let f (j : ℕ) := digit ε j * α⁻¹ ^ (j + 1)
  have hf : Summable f := digit_series_summable hα ε
  have hsplit : (∑' j, f j) = f 0 + (∑' j, f (j + 1)) := by
    simpa only [sum_range_one] using (hf.sum_add_tsum_nat_add 1).symm
  change (α - 1) * (∑' j, f j) * α = _
  rw [hsplit, mul_assoc, add_mul, mul_add, ← tsum_mul_right]
  have hterm (k : ℕ) : f (k + 1) * α = digit (fun j => ε (j + 1)) k * α⁻¹ ^ (k + 1) := by
    unfold f digit
    rw [show k + 1 + 1 = (k + 1) + 1 by rfl, pow_succ]
    calc
      _ = ((if ε (k + 1) then (1 : ℝ) else 0) * α⁻¹ ^ (k + 1)) * (α⁻¹ * α) := by ring
      _ = _ := by rw [inv_mul_cancel₀ ha, mul_one]
  simp_rw [hterm]
  change (α - 1) * (f 0 * α) + cantorPoint α (fun j => ε (j + 1)) = _
  simp only [f, Nat.zero_add, pow_one, mul_assoc, inv_mul_cancel₀ ha, mul_one]
  ring

private theorem tail_integer {α : ℝ} (hα : 1 < α) (ε : ℕ → Bool) :
    ∃ z : ℤ, |cantorPoint α ε - (z : ℝ)| ≤ α⁻¹ := by
  have ha : 0 < α := by linarith
  have h := cantor_shift hα ε
  have hb := cantor_bounds hα ε
  have hs := cantor_bounds hα (fun j => ε (j + 1))
  cases he : ε 0
  · refine ⟨0, ?_⟩
    simp [digit, he] at h
    simp only [Int.cast_zero, sub_zero, abs_of_nonneg hb.1, ← one_div]
    exact (le_div_iff₀ ha).2 (by linarith [hs.2])
  · refine ⟨1, ?_⟩
    simp [digit, he] at h
    simp only [Int.cast_one, abs_of_nonpos (sub_nonpos.mpr hb.2), ← one_div]
    apply (le_div_iff₀ ha).2
    rw [neg_sub, sub_mul, one_mul]
    linarith [hs.1]

private theorem orbit_prefix {α : ℝ} (hα : 1 < α) (a : ℕ → ℤ) (n : ℕ)
    (ε : ℕ → Bool) : ∃ z : ℤ,
    |cantorPoint α ε * α ^ n - (z : ℝ) - cantorPoint α (fun j => ε (j + n))| ≤
      ∑ j ∈ range n, |(α - 1) * α ^ j - (a j : ℝ)| := by
  induction n generalizing ε with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    let shifted := fun j => ε (j + 1)
    obtain ⟨z, hz⟩ := ih shifted
    let D : ℤ := if ε 0 then a n else 0
    refine ⟨z + D, ?_⟩
    have hd : (D : ℝ) = digit ε 0 * (a n : ℝ) := by
      cases h : ε 0 <;> simp [D, digit, h]
    have ht : (fun j => shifted (j + n)) = fun j => ε (j + (n + 1)) := by
      funext j
      simp [shifted, Nat.add_assoc]
    rw [ht] at hz
    have hform : cantorPoint α ε * α ^ (n + 1) =
        digit ε 0 * ((α - 1) * α ^ n) + cantorPoint α shifted * α ^ n := by
      calc
        _ = (cantorPoint α ε * α) * α ^ n := by rw [pow_succ]; ring
        _ = _ := by rw [cantor_shift hα ε, add_mul, mul_assoc]
    rw [hform, Int.cast_add, hd, sum_range_succ]
    let A := cantorPoint α shifted * α ^ n - (z : ℝ) - cantorPoint α (fun j => ε (j + (n + 1)))
    let B := (α - 1) * α ^ n - (a n : ℝ)
    have heq : digit ε 0 * ((α - 1) * α ^ n) + cantorPoint α shifted * α ^ n -
        ((z : ℝ) + digit ε 0 * (a n : ℝ)) - cantorPoint α (fun j => ε (j + (n + 1))) =
          A + digit ε 0 * B := by simp only [A, B]; ring
    rw [heq]
    refine (abs_add_le ..).trans (add_le_add hz ?_)
    rw [abs_mul, abs_of_nonneg (digit_nonneg ε 0)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (digit_le_one ε 0) (abs_nonneg B)

private theorem frac_avoids {x : ℝ} {z : ℤ} (h : |x - (z : ℝ)| < 2 / 5) :
    Int.fract x ∉ Set.Icc (2 / 5) (3 / 5) := by
  intro hx
  let a : ℤ := ⌊x⌋ - z
  have he : x - (z : ℝ) = Int.fract x + (a : ℝ) := by
    change x - (z : ℝ) = (x - ((⌊x⌋ : ℤ) : ℝ)) + ((⌊x⌋ - z : ℤ) : ℝ)
    push_cast
    ring
  rw [he] at h
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  have hxl : (2 / 5 : ℝ) ≤ Int.fract x := hx.1
  have hxr : Int.fract x ≤ (3 / 5 : ℝ) := hx.2
  by_cases ha : 0 ≤ a
  · have har : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  · have ha' : a ≤ -1 := by omega
    have har : (a : ℝ) ≤ -1 := by exact_mod_cast ha'
    linarith

private theorem uniform_gap_of_prefix_bound {α : ℝ} (hα : 1 < α) (a : ℕ → ℤ) (B : ℝ)
    (hB : ∀ n : ℕ, (∑ j ∈ range n, |(α - 1) * α ^ j - (a j : ℝ)|) ≤ B)
    (hgap : B + α⁻¹ < 2 / 5) :
    ∀ ξ ∈ pisotCantorSet α, ∀ n : ℕ, Int.fract (ξ * α ^ n) ∉ Set.Icc (2 / 5) (3 / 5) := by
  rintro ξ ⟨ε, rfl⟩ n
  obtain ⟨z, hz⟩ := orbit_prefix hα a n ε
  obtain ⟨w, hw⟩ := tail_integer hα (fun j => ε (j + n))
  apply frac_avoids (z := z + w)
  rw [Int.cast_add]
  have he : cantorPoint α ε * α ^ n - ((z : ℝ) + (w : ℝ)) =
      (cantorPoint α ε * α ^ n - (z : ℝ) - cantorPoint α (fun j => ε (j + n))) +
      (cantorPoint α (fun j => ε (j + n)) - (w : ℝ)) := by ring
  rw [he]
  exact ((abs_add_le ..).trans (add_le_add (hz.trans (hB n)) hw)).trans_lt hgap

private def traceInt (m : ℕ) : ℕ → ℤ
  | 0 => 3
  | 1 => m
  | 2 => (m : ℤ) ^ 2
  | n + 3 => (m : ℤ) * traceInt m (n + 2) + traceInt m n

private noncomputable def correction (α : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => -(α⁻¹ ^ 2)
  | n + 2 => -(α⁻¹ ^ 2) * correction α (n + 1) - α⁻¹ * correction α n

private theorem root_diff {m : ℕ} {α : ℝ} (ha : α ≠ 0)
    (hroot : α ^ 3 = (m : ℝ) * α ^ 2 + 1) : α - (m : ℝ) = α⁻¹ ^ 2 := by
  rw [inv_pow, ← one_div, eq_div_iff (pow_ne_zero _ ha)]
  nlinarith only [hroot]

private theorem correction_cubic {m : ℕ} {α : ℝ} (ha : α ≠ 0)
    (hd : α - (m : ℝ) = α⁻¹ ^ 2) (n : ℕ) :
    correction α (n + 3) = (m : ℝ) * correction α (n + 2) + correction α n := by
  have hib : α * α⁻¹ = 1 := mul_inv_cancel₀ ha
  have hic : α * α⁻¹ ^ 2 = α⁻¹ := by
    calc _ = (α * α⁻¹) * α⁻¹ := by ring
         _ = _ := by rw [hib, one_mul]
  have hmul : α * correction α (n + 2) =
      -α⁻¹ * correction α (n + 1) - correction α n := by
    change α * (-(α⁻¹ ^ 2) * correction α (n + 1) - α⁻¹ * correction α n) = _
    calc
      _ = -(α * α⁻¹ ^ 2) * correction α (n + 1) - (α * α⁻¹) * correction α n := by ring
      _ = _ := by rw [hic, hib, one_mul]
  change -(α⁻¹ ^ 2) * correction α (n + 2) - α⁻¹ * correction α (n + 1) = _
  rw [show (m : ℝ) = α - α⁻¹ ^ 2 by linarith only [hd]]
  linear_combination -hmul

private theorem trace_identity {m : ℕ} {α : ℝ} (ha : α ≠ 0)
    (hroot : α ^ 3 = (m : ℝ) * α ^ 2 + 1) (n : ℕ) :
    (traceInt m n : ℝ) = α ^ n + correction α n := by
  have hd := root_diff ha hroot
  have hib : α * α⁻¹ = 1 := mul_inv_cancel₀ ha
  have hic : α * α⁻¹ ^ 2 = α⁻¹ := by
    calc _ = (α * α⁻¹) * α⁻¹ := by ring
         _ = _ := by rw [hib, one_mul]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [traceInt, correction]
    | 1 => simp only [traceInt, correction, Int.cast_natCast, pow_one]; linarith only [hd]
    | 2 =>
      simp only [traceInt, correction, Int.cast_pow, Int.cast_natCast]
      rw [show (m : ℝ) = α - α⁻¹ ^ 2 by linarith only [hd]]
      linear_combination -2 * hic
    | n + 3 =>
      have hp : α ^ (n + 3) = (m : ℝ) * α ^ (n + 2) + α ^ n := by
        rw [pow_add α n 3, hroot, pow_add α n 2]
        ring
      rw [traceInt, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        ih (n + 2) (by omega), ih n (by omega), hp, correction_cubic ha hd]
      ring

private theorem inverse_le_hundredth {α : ℝ} (ha : 100 ≤ α) : α⁻¹ ≤ 1 / 100 := by
  rw [← one_div α]
  exact one_div_le_one_div_of_le (by norm_num) ha

private theorem correction_bound {α : ℝ} (ha : 100 ≤ α) (n : ℕ) :
    |correction α n| ≤ 2 * (1 / 8 : ℝ) ^ n := by
  have hr : 0 ≤ α⁻¹ := by positivity
  have hr' := inverse_le_hundredth ha
  have hr2 : α⁻¹ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hr hr' _
  have hcoef : α⁻¹ ^ 2 * (1 / 8 : ℝ) + α⁻¹ ≤ (1 / 8 : ℝ) ^ 2 := by linarith only [hr', hr2]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [correction]
    | 1 =>
      simp only [correction, abs_neg, abs_of_nonneg (sq_nonneg (α⁻¹ : ℝ)), pow_one]
      linarith only [hr2]
    | n + 2 =>
      change |-(α⁻¹ ^ 2) * correction α (n + 1) - α⁻¹ * correction α n| ≤ _
      calc
        _ ≤ |-(α⁻¹ ^ 2) * correction α (n + 1)| + |α⁻¹ * correction α n| := by
          simpa only [← sub_eq_add_neg, abs_neg] using
            abs_add_le (-(α⁻¹ ^ 2) * correction α (n + 1)) (-(α⁻¹ * correction α n))
        _ = α⁻¹ ^ 2 * |correction α (n + 1)| + α⁻¹ * |correction α n| := by
          rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (α⁻¹ : ℝ)),
            abs_mul, abs_of_nonneg hr]
        _ ≤ α⁻¹ ^ 2 * (2 * (1 / 8 : ℝ) ^ (n + 1)) + α⁻¹ * (2 * (1 / 8 : ℝ) ^ n) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih (n + 1) (by omega)) (sq_nonneg _))
            (mul_le_mul_of_nonneg_left (ih n (by omega)) hr)
        _ = (2 * (1 / 8 : ℝ) ^ n) * (α⁻¹ ^ 2 * (1 / 8) + α⁻¹) := by rw [pow_succ]; ring
        _ ≤ (2 * (1 / 8 : ℝ) ^ n) * (1 / 8 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = _ := by rw [pow_add]; ring

private def coefficientInt (m : ℕ) : ℕ → ℤ
  | 0 => (m : ℤ) - 1
  | n + 1 => traceInt m (n + 2) - traceInt m (n + 1)

private theorem cubic_prefix_bound {m : ℕ} {α : ℝ} (ha : 100 ≤ α)
    (hroot : α ^ 3 = (m : ℝ) * α ^ 2 + 1) (n : ℕ) :
    (∑ j ∈ range n, |(α - 1) * α ^ j - (coefficientInt m j : ℝ)|) ≤ 1 / 3 := by
  have hα : 0 < α := by linarith
  have hd := root_diff hα.ne' hroot
  let f (i : ℕ) := |(α - 1) * α ^ i - (coefficientInt m i : ℝ)|
  have h0 : f 0 = α⁻¹ ^ 2 := by
    simp only [f, coefficientInt, pow_zero, mul_one, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    rw [show α - 1 - ((m : ℝ) - 1) = α - (m : ℝ) by ring, hd, abs_of_nonneg (sq_nonneg _)]
  have h0' : f 0 ≤ (1 / 100 : ℝ) ^ 2 := by
    rw [h0]
    exact pow_le_pow_left₀ (by positivity) (inverse_le_hundredth ha) _
  let q := (1 / 8 : ℝ)
  have ht (j : ℕ) : f (j + 1) ≤ 2 * (1 + q) * q ^ (j + 1) := by
    have heq : (α - 1) * α ^ (j + 1) - (coefficientInt m (j + 1) : ℝ) =
        correction α (j + 1) - correction α (j + 2) := by
      simp only [coefficientInt, Int.cast_sub, trace_identity hα.ne' hroot]
      rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
      ring
    change |(α - 1) * α ^ (j + 1) - (coefficientInt m (j + 1) : ℝ)| ≤ _
    rw [heq]
    have htri : |correction α (j + 1) - correction α (j + 2)| ≤
        |correction α (j + 1)| + |correction α (j + 2)| := by
      simpa only [← sub_eq_add_neg, abs_neg] using
        abs_add_le (correction α (j + 1)) (-correction α (j + 2))
    refine htri.trans ((add_le_add (correction_bound ha (j + 1))
      (correction_bound ha (j + 2))).trans_eq ?_)
    change _ = 2 * (1 + (1 / 8 : ℝ)) * (1 / 8 : ℝ) ^ (j + 1)
    rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
    ring
  have hgeo := hasSum_geometric_of_lt_one (show 0 ≤ q by norm_num [q]) (show q < 1 by norm_num [q])
  have hsum : HasSum (fun j : ℕ => 2 * (1 + q) * q ^ (j + 1)) (9 / 28) := by
    have hval : (2 * (1 + q) * q) * (1 - q)⁻¹ = (9 / 28 : ℝ) := by norm_num [q]
    have hsum' := hgeo.mul_left (2 * (1 + q) * q)
    rw [hval] at hsum'
    have he : (fun j : ℕ => 2 * (1 + q) * q * q ^ j) =
        fun j => 2 * (1 + q) * q ^ (j + 1) := by
      funext j
      rw [pow_succ]
      ring
    rwa [he] at hsum'
  change (∑ j ∈ range n, f j) ≤ _
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    have htail : (∑ j ∈ range n, f (j + 1)) ≤ 9 / 28 := by
      refine (sum_le_sum (fun j _ => ht j)).trans ?_
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum _ (fun j _ => by positivity)
    linarith only [htail, h0']

private theorem cubic_gap {m : ℕ} {α : ℝ} (ha : 100 ≤ α)
    (hroot : α ^ 3 = (m : ℝ) * α ^ 2 + 1) :
    ∀ ξ ∈ pisotCantorSet α, ∀ n : ℕ, Int.fract (ξ * α ^ n) ∉ Set.Icc (2 / 5) (3 / 5) := by
  refine uniform_gap_of_prefix_bound (by linarith only [ha]) (coefficientInt m) (1 / 3)
    (cubic_prefix_bound ha hroot) ?_
  linarith only [inverse_le_hundredth ha]

private noncomputable def cubicPolynomial (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  X ^ 3 - C (m : R) * X ^ 2 - 1

private theorem cubic_monic (R : Type*) [CommRing R] [Nontrivial R] (m : ℕ) :
    (cubicPolynomial R m).Monic := by
  unfold cubicPolynomial
  monicity!

private theorem cubic_degree (R : Type*) [CommRing R] [Nontrivial R] (m : ℕ) :
    (cubicPolynomial R m).natDegree = 3 := by
  unfold cubicPolynomial
  compute_degree!

private theorem cubic_aeval (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (m : ℕ) (x : S) : aeval x (cubicPolynomial R m) = x ^ 3 - (m : S) * x ^ 2 - 1 := by
  simp [cubicPolynomial]

private theorem cubic_irreducible (m : ℕ) (hm : 3 ≤ m) :
    Irreducible (cubicPolynomial ℚ m) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [cubic_degree]; decide
  intro r hr
  have heval : r ^ 3 - (m : ℚ) * r ^ 2 - 1 = 0 := by
    simpa [cubicPolynomial, Polynomial.IsRoot] using hr
  have hzroot : aeval r (cubicPolynomial ℤ m) = 0 := by rwa [cubic_aeval]
  obtain ⟨z, hzr, hzdvd⟩ := exists_integer_of_is_root_of_monic (cubic_monic ℤ m) hzroot
  have hdiv : z ∣ (-1 : ℤ) := by simpa [cubicPolynomial] using hzdvd
  have hunit : IsUnit z := isUnit_of_dvd_unit hdiv (by simp)
  have hm' : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  rcases Int.isUnit_iff.mp hunit with h | h
  · rw [h] at hzr
    simp at hzr
    rw [hzr] at heval
    norm_num at heval
    linarith
  · rw [h] at hzr
    simp at hzr
    rw [hzr] at heval
    norm_num at heval
    linarith

private theorem cubic_isPisot {m : ℕ} {α : ℝ} (ha : 3 ≤ α)
    (hroot : α ^ 3 = (m : ℝ) * α ^ 2 + 1) : IsPisot α := by
  have hα : 0 < α := by linarith
  have hri : IsIntegral ℤ α := by
    refine ⟨cubicPolynomial ℤ m, cubic_monic ℤ m, ?_⟩
    change aeval α (cubicPolynomial ℤ m) = 0
    rw [cubic_aeval]
    linarith only [hroot]
  refine ⟨by linarith, hri, ?_⟩
  intro z hz hzne
  rw [Polynomial.mem_aroots'] at hz
  have hdvd : minpoly ℚ α ∣ cubicPolynomial ℚ m := by
    apply minpoly.dvd
    rw [cubic_aeval]
    linarith only [hroot]
  obtain ⟨g, hg⟩ := hdvd
  have hzpoly : z ^ 3 - (m : ℂ) * z ^ 2 - 1 = 0 := by
    rw [← cubic_aeval ℚ, hg, map_mul, hz.2, zero_mul]
  let r := α⁻¹
  let a := (α : ℂ)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r ≤ 1 / 3 := by
    change α⁻¹ ≤ 1 / 3
    rw [← one_div α]
    exact one_div_le_one_div_of_le (by norm_num) ha
  have hd : a - (m : ℂ) = (r : ℂ) ^ 2 := by
    dsimp only [a, r]
    exact_mod_cast root_diff hα.ne' hroot
  have har : a * (r : ℂ) = 1 := by
    dsimp only [a, r]
    exact_mod_cast mul_inv_cancel₀ hα.ne'
  have har' : a * (r : ℂ) ^ 2 = (r : ℂ) := by
    calc _ = (a * (r : ℂ)) * (r : ℂ) := by ring
         _ = _ := by rw [har, one_mul]
  have hfact : (z - a) * (z ^ 2 + (r : ℂ) ^ 2 * z + (r : ℂ)) = 0 := by
    linear_combination hzpoly - z ^ 2 * hd - z * har' - har
  have hq : z ^ 2 = -((r : ℂ) ^ 2 * z + (r : ℂ)) := by
    have hh := (mul_eq_zero.mp hfact).resolve_left (sub_ne_zero.mpr hzne)
    linear_combination hh
  have hnorm : ‖z‖ ^ 2 ≤ r ^ 2 * ‖z‖ + r := by
    calc
      _ = ‖z ^ 2‖ := (norm_pow _ _).symm
      _ = ‖(r : ℂ) ^ 2 * z + (r : ℂ)‖ := by rw [hq, norm_neg]
      _ ≤ ‖(r : ℂ) ^ 2 * z‖ + ‖(r : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  by_contra! hlarge
  have hr2 : r ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ hr hr' _
  have hzz : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith only [hlarge, sq_nonneg (‖z‖ - 1)]
  have hzz' : 1 ≤ ‖z‖ ^ 2 := hlarge.trans hzz
  nlinarith only [hnorm, mul_le_mul_of_nonneg_right hr2 (norm_nonneg z), hr', hzz, hzz']

private theorem cubic_exists (m : ℕ) (hm : 3 ≤ m) :
    ∃ α : ℝ, (m : ℝ) < α ∧ α < (m : ℝ) + 1 ∧ α ^ 3 = (m : ℝ) * α ^ 2 + 1 := by
  let f (x : ℝ) := x ^ 3 - (m : ℝ) * x ^ 2 - 1
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hl : f (m : ℝ) < 0 := by dsimp [f]; nlinarith
  have hm' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hu : 0 < f ((m : ℝ) + 1) := by dsimp [f]; nlinarith only [hm', sq_nonneg (m : ℝ)]
  obtain ⟨α, hp, hz⟩ := intermediate_value_Icc (show (m : ℝ) ≤ (m : ℝ) + 1 by linarith)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Icc (f (m : ℝ)) (f ((m : ℝ) + 1)) from ⟨hl.le, hu.le⟩)
  refine ⟨α, lt_of_le_of_ne hp.1 ?_, lt_of_le_of_ne hp.2 ?_, ?_⟩
  · intro he
    rw [he, hz] at hl
    exact (lt_irrefl _ hl)
  · intro he
    rw [← he, hz] at hu
    exact (lt_irrefl _ hu)
  · dsimp [f] at hz
    linarith only [hz]

private theorem not_equidistributed_of_middle_gap {s : ℕ → ℝ}
    (h : ∀ n : ℕ, Int.fract (s n) ∉ Set.Icc (2 / 5) (3 / 5)) :
    ¬ IsEquidistributedModuloOne s := by
  intro he
  have hlim := he (2 / 5) (3 / 5) (by norm_num)
    (Set.Icc_subset_Icc (by norm_num) (by norm_num))
  have hzero : (fun n : ℕ => (((range n).filter fun j => Int.fract (s j) ∈
      Set.Icc (2 / 5) (3 / 5)).card : ℝ) / (n : ℝ)) = fun _ => 0 := by
    funext n
    simp [h]
  rw [hzero] at hlim
  have heq := tendsto_nhds_unique hlim (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  norm_num at heq

/-- An infinite family of cubic Pisot bases has a common interval missed by every Cantor orbit. -/
private theorem large_family_exists (m : ℕ) (hm : 100 ≤ m) :
    ∃ α : ℝ, (m : ℝ) < α ∧ α < (m : ℝ) + 1 ∧ α ^ 3 = (m : ℝ) * α ^ 2 + 1 ∧
      (minpoly ℚ α).natDegree = 3 ∧ IsPisot α ∧
      ∀ ξ ∈ pisotCantorSet α,
        (∀ n : ℕ, Int.fract (ξ * α ^ n) ∉ Set.Icc (2 / 5) (3 / 5)) ∧
        ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * α ^ (n + 1)) := by
  obtain ⟨α, hlo, hhi, hroot⟩ := cubic_exists m (by omega)
  have hm' : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ha := hm'.trans hlo.le
  have hmin : cubicPolynomial ℚ m = minpoly ℚ α := by
    apply minpoly.eq_of_irreducible_of_monic (cubic_irreducible m (by omega)) _ (cubic_monic ℚ m)
    rw [cubic_aeval]
    linarith only [hroot]
  refine ⟨α, hlo, hhi, hroot, ?_, cubic_isPisot (by linarith) hroot, ?_⟩
  · rw [← hmin, cubic_degree]
  · intro ξ hξ
    have hgap := cubic_gap ha hroot ξ hξ
    exact ⟨hgap, not_equidistributed_of_middle_gap (fun n => hgap (n + 1))⟩

private def sevenShadow (j : Fin 6) : ℤ :=
  match j.val with
  | 0 => 20
  | 1 => 264
  | 2 => -293
  | 3 => -32
  | 4 => 42
  | _ => 4
private def sevenCantor : Fin 3 → ℤ := ![858, 122, 17]

private noncomputable def shadowError (α : ℝ) (j : ℕ) : ℝ :=
  (α - 1) * α ^ j - (coefficientInt 7 j : ℝ)

private noncomputable def inverseCorrection (r : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => -(r ^ 2)
  | j + 2 => -(r ^ 2) * inverseCorrection r (j + 1) - r * inverseCorrection r j

private theorem correction_inverse (α : ℝ) (j : ℕ) :
    correction α j = inverseCorrection α⁻¹ j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 | 1 => rfl
    | j + 2 => simp only [correction, inverseCorrection, ih j (by omega), ih (j+1) (by omega)]

private theorem seven_fraction {α : ℝ} (ha : 2 < α) (he : α ^ 3 = 7 * α ^ 2 + 1) :
    (1424/10000 : ℝ) ≤ α⁻¹ ∧ α⁻¹ ≤ 1425/10000 := by
  have ha' : 0 < α := by linarith
  have hr : 0 ≤ α⁻¹ := by positivity
  have hroot : α ^ 3 = (7 : ℕ) * α ^ 2 + 1 := by exact_mod_cast he
  have hd := root_diff ha'.ne' hroot
  simp only [Nat.cast_ofNat] at hd
  have key : 7 * α⁻¹ + α⁻¹ ^ 3 = 1 := by
    calc
      _ = (7 + α⁻¹ ^ 2) * α⁻¹ := by ring
      _ = α * α⁻¹ := by rw [show 7 + α⁻¹ ^ 2 = α by linarith only [hd]]
      _ = 1 := mul_inv_cancel₀ ha'.ne'
  constructor
  · by_contra! hlo
    have hp := pow_le_pow_left₀ hr hlo.le 3
    linarith only [hlo, hp, key]
  · by_contra! hhi
    have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (1425/10000 : ℝ)) hhi.le 3
    linarith only [hhi, hp, key]

private theorem shadow_zero {α : ℝ} (ha : 2 < α) (he : α ^ 3 = 7 * α ^ 2 + 1) :
    shadowError α 0 = α⁻¹ ^ 2 := by
  have hh : α ^ 3 = ((7 : ℕ) : ℝ) * α ^ 2 + 1 := by exact_mod_cast he
  have hd := root_diff (show α ≠ 0 by linarith) hh
  norm_num at hd ⊢
  simp [shadowError, coefficientInt]
  linarith only [hd]

private theorem shadow_succ {α : ℝ} (ha : 2 < α) (he : α ^ 3 = 7 * α ^ 2 + 1) (j : ℕ) :
    shadowError α (j + 1) = inverseCorrection α⁻¹ (j + 1) - inverseCorrection α⁻¹ (j + 2) := by
  have hh : α ^ 3 = ((7 : ℕ) : ℝ) * α ^ 2 + 1 := by exact_mod_cast he
  simp only [shadowError, coefficientInt, Int.cast_sub, trace_identity (show α ≠ 0 by linarith) hh,
    ← correction_inverse, pow_succ α (j + 1)]
  ring

private theorem rPolyBounds {r : ℝ} (hl : (1424/10000 : ℝ) ≤ r) (hu : r ≤ 1425/10000)
    (j : ℕ) : (1424/10000 : ℝ) ^ j ≤ r ^ j ∧ r ^ j ≤ (1425/10000 : ℝ) ^ j := by
  have hr : 0 ≤ r := by linarith
  exact ⟨pow_le_pow_left₀ (by norm_num) hl j, pow_le_pow_left₀ hr hu j⟩

private theorem shadow_quant {α : ℝ} (ha : 2 < α) (he : α ^ 3 = 7 * α ^ 2 + 1) (j : Fin 6) :
    |shadowError α j - ((sevenShadow j : ℤ) : ℝ) / 1000| ≤ 1/1000 := by
  obtain ⟨hl, hu⟩ := seven_fraction ha he
  have h2 := rPolyBounds hl hu 2
  have h3 := rPolyBounds hl hu 3
  have h4 := rPolyBounds hl hu 4
  have h5 := rPolyBounds hl hu 5
  have h6 := rPolyBounds hl hu 6
  have h7 := rPolyBounds hl hu 7
  have h8 := rPolyBounds hl hu 8
  have h9 := rPolyBounds hl hu 9
  have h10 := rPolyBounds hl hu 10
  have h11 := rPolyBounds hl hu 11
  have h12 := rPolyBounds hl hu 12
  apply abs_le.mpr
  fin_cases j
  · change -(1/1000 : ℝ) ≤ shadowError α 0 - 20/1000 ∧ shadowError α 0 - 20/1000 ≤ 1/1000
    rw [shadow_zero ha he]
    constructor <;> linarith only [h2.1, h2.2]
  all_goals
    simp only [Fin.reduceFinMk]
    rw [shadow_succ ha he]
    norm_num [sevenShadow, inverseCorrection]
    ring_nf at *
    constructor <;> linarith only [hl, hu, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2,
      h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2,
      h10.1, h10.2, h11.1, h11.2, h12.1, h12.2]

private theorem cantor_quant {α : ℝ} (ha : 2 < α) (he : α ^ 3 = 7 * α ^ 2 + 1) (j : Fin 3) :
    |(1 - α⁻¹) * α⁻¹ ^ (j : ℕ) - ((sevenCantor j : ℤ) : ℝ) / 1000| ≤ 1/1000 := by
  obtain ⟨hl, hu⟩ := seven_fraction ha he
  have h2 := rPolyBounds hl hu 2
  have h3 := rPolyBounds hl hu 3
  apply abs_le.mpr
  fin_cases j <;> norm_num [sevenCantor] <;> ring_nf at * <;>
    constructor <;> linarith only [hl, hu, h2.1, h2.2, h3.1, h3.2]

private theorem seven_integer_gap :
    ∀ (e : Fin 6 → Bool) (f : Fin 3 → Bool),
      let k := (∑ j, if e j then sevenShadow j else 0) + (∑ j, if f j then sevenCantor j else 0)
      k % 1000 ≤ 469 ∨ 533 ≤ k % 1000 := by decide +kernel

private theorem exact_shadow {α : ℝ} (ha : 1 < α) (n : ℕ) (ε : ℕ → Bool) :
    ∃ z : ℤ, cantorPoint α ε * α ^ n = (z : ℝ) + cantorPoint α (fun j => ε (j + n)) +
      ∑ j ∈ range n, digit ε (n - (j + 1)) * shadowError α j := by
  induction n generalizing ε with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    let shifted := fun j => ε (j + 1)
    obtain ⟨z, hz⟩ := ih shifted
    let D : ℤ := if ε 0 then coefficientInt 7 n else 0
    refine ⟨z + D, ?_⟩
    have hd : (D : ℝ) = digit ε 0 * (coefficientInt 7 n : ℝ) := by
      cases h : ε 0 <;> simp [D, digit, h]
    have ht : (fun j => shifted (j + n)) = fun j => ε (j + (n + 1)) := by
      funext j
      simp [shifted, Nat.add_assoc]
    rw [ht] at hz
    have hform : cantorPoint α ε * α ^ (n + 1) =
        digit ε 0 * ((α - 1) * α ^ n) + cantorPoint α shifted * α ^ n := by
      calc
        _ = (cantorPoint α ε * α) * α ^ n := by rw [pow_succ]; ring
        _ = _ := by rw [cantor_shift ha, add_mul, mul_assoc]
    have hindex : (∑ j ∈ range n, digit shifted (n - (j+1)) * shadowError α j) =
        ∑ j ∈ range n, digit ε (n + 1 - (j+1)) * shadowError α j := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have hidx : n - (j + 1) + 1 = n + 1 - (j + 1) := by omega
      simp only [digit, shifted, hidx]
    rw [hindex] at hz
    rw [hform, hz, Int.cast_add, hd, sum_range_succ, Nat.sub_self]
    unfold shadowError
    ring

private theorem exact_forward3 {α : ℝ} (ha : 1 < α) (ε : ℕ → Bool) :
    cantorPoint α ε = (∑ j : Fin 3, digit ε j * ((1 - α⁻¹) * α⁻¹ ^ (j : ℕ))) +
      α⁻¹ ^ 3 * cantorPoint α (fun j => ε (j + 3)) := by
  have ha' : α ≠ 0 := by linarith
  have hstep (f : ℕ → Bool) :
      cantorPoint α f = digit f 0 * (1 - α⁻¹) + α⁻¹ * cantorPoint α (fun j => f (j + 1)) := by
    have hs := cantor_shift ha f
    calc
      _ = (cantorPoint α f * α) * α⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ ha', mul_one]
      _ = _ := by rw [hs]; field_simp
  rw [hstep ε, hstep (fun j => ε (j + 1)), hstep (fun j => ε (j + 1 + 1))]
  have h3 (n : ℕ) : n + 1 + 1 + 1 = n + 3 := by omega
  simp only [h3, Fin.sum_univ_three]
  change _ = digit ε 0 * ((1 - α⁻¹) * α⁻¹ ^ 0) +
    digit ε 1 * ((1 - α⁻¹) * α⁻¹ ^ 1) + digit ε 2 * ((1 - α⁻¹) * α⁻¹ ^ 2) + _
  rw [show digit (fun j => ε (j + 1)) 0 = digit ε 1 by rfl,
      show digit (fun j => ε (j + 1 + 1)) 0 = digit ε 2 by rfl]
  ring

private theorem seven_correction_bound {α : ℝ} (ha : 2 < α) (he : α ^ 3 = 7 * α ^ 2 + 1) (n : ℕ) :
    |inverseCorrection α⁻¹ n| ≤ 2 * (39 / 100 : ℝ) ^ n := by
  obtain ⟨_, hr'⟩ := seven_fraction ha he
  have hr : 0 ≤ α⁻¹ := by positivity
  have hr2 : α⁻¹ ^ 2 ≤ (1425 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ hr hr' _
  have hcoef : α⁻¹ ^ 2 * (39 / 100 : ℝ) + α⁻¹ ≤ (39 / 100 : ℝ) ^ 2 := by linarith only [hr', hr2]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [inverseCorrection]
    | 1 =>
      simp only [inverseCorrection, abs_neg, abs_of_nonneg (sq_nonneg (α⁻¹ : ℝ)), pow_one]
      linarith only [hr2]
    | n + 2 =>
      change |-(α⁻¹ ^ 2) * inverseCorrection α⁻¹ (n + 1) - α⁻¹ * inverseCorrection α⁻¹ n| ≤ _
      calc
        _ ≤ |-(α⁻¹ ^ 2) * inverseCorrection α⁻¹ (n + 1)| + |α⁻¹ * inverseCorrection α⁻¹ n| :=
          abs_sub _ _
        _ = α⁻¹ ^ 2 * |inverseCorrection α⁻¹ (n + 1)| + α⁻¹ * |inverseCorrection α⁻¹ n| := by
          rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (α⁻¹ : ℝ)), abs_mul, abs_of_nonneg hr]
        _ ≤ α⁻¹ ^ 2 * (2 * (39 / 100 : ℝ) ^ (n + 1)) + α⁻¹ * (2 * (39 / 100 : ℝ) ^ n) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih (n + 1) (by omega)) (sq_nonneg _))
            (mul_le_mul_of_nonneg_left (ih n (by omega)) hr)
        _ = (2 * (39 / 100 : ℝ) ^ n) * (α⁻¹ ^ 2 * (39 / 100) + α⁻¹) := by rw [pow_succ]; ring
        _ ≤ (2 * (39 / 100 : ℝ) ^ n) * (39 / 100 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = _ := by rw [pow_add]; ring

private theorem seven_shadow_tail {α : ℝ} (ha : 2 < α) (he : α ^ 3 = 7 * α ^ 2 + 1)
    (n : ℕ) (ε : ℕ → Bool) :
    ∃ f : Fin 6 → Bool,
      |(∑ j ∈ range n, digit ε (n - (j + 1)) * shadowError α j) -
        (∑ j : Fin 6, if f j then shadowError α j else 0)| ≤ 17 / 1000 := by
  let v (j : ℕ) := if j < n then digit ε (n - (j + 1)) * shadowError α j else 0
  refine ⟨fun j => if (j : ℕ) < n then ε (n - (j + 1)) else false, ?_⟩
  have heq : (∑ j ∈ range n, digit ε (n - (j+1)) * shadowError α j) =
      ∑ j ∈ range (6+n), v j := by
    trans ∑ j ∈ range n, v j
    · apply sum_congr rfl
      intro j hj
      simp [v, mem_range.mp hj]
    · apply sum_subset (range_mono (by omega : n ≤ 6+n))
      intro j _ hNot
      have hj : ¬ j < n := fun h => hNot (mem_range.mpr h)
      exact if_neg hj
  rw [heq, sum_range_add]
  have hfirst : (∑ j : Fin 6, if (if (j : ℕ) < n then ε (n - (j + 1)) else false)
      then shadowError α j else 0) = ∑ j ∈ range 6, v j := by
    trans ∑ j : Fin 6, v j.val
    · apply sum_congr rfl
      intro j _
      by_cases hj : (j : ℕ) < n
      · cases hj' : ε (n - (j+1)) <;> simp [v, digit, hj, hj']
      · simp [v, hj]
    · exact Fin.sum_univ_eq_sum_range v 6
  rw [hfirst, add_sub_cancel_left]
  let q : ℝ := 39/100
  calc
    _ ≤ ∑ j ∈ range n, |v (6+j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range n, (2 * (1+q) * q^6) * q^j := by
      apply sum_le_sum
      intro j _
      have hj : |shadowError α (6+j)| ≤ 2 * (1+q) * q^(6+j) := by
        rw [show 6+j = (5+j)+1 by omega, shadow_succ ha he]
        have h := abs_sub (inverseCorrection α⁻¹ (5+j+1)) (inverseCorrection α⁻¹ (5+j+2))
        refine h.trans (le_trans (add_le_add (seven_correction_bound ha he _) (seven_correction_bound ha he _)) ?_)
        change 2 * q^(5+j+1) + 2 * q^(5+j+2) ≤ 2 * (1+q) * q^(5+j+1)
        rw [show 5+j+2 = (5+j+1)+1 by omega, pow_succ]
        exact le_of_eq (by ring)
      rw [pow_add] at hj
      rw [show (2 * (1+q) * q^6) * q^j = 2 * (1+q) * (q^6 * q^j) by ring]
      by_cases hh : 6+j < n
      · simp only [v, if_pos hh, abs_mul, abs_of_nonneg (digit_nonneg ε _)]
        exact (digit_mul_le ε _ (abs_nonneg _)).trans hj
      · simp only [v, if_neg hh, abs_zero]
        positivity
    _ ≤ 17/1000 := by
      have hgeo := hasSum_geometric_of_lt_one (show 0 ≤ q by norm_num [q]) (show q < 1 by norm_num [q])
      have hg := hgeo.mul_left (2*(1+q)*q^6)
      exact (hg.summable.sum_le_tsum _ (fun j _ => by positivity)).trans
        (by rw [hg.tsum_eq]; norm_num [q])

private theorem sum_round {ι : Type*} [Fintype ι] (d : ι → Bool)
    (x : ι → ℝ) (c : ι → ℤ) (hc : ∀ j, |x j - (c j : ℝ) / 1000| ≤ 1/1000) :
    |(∑ j, if d j then x j else 0) - ((∑ j, if d j then c j else 0 : ℤ) : ℝ) / 1000| ≤
      (Fintype.card ι : ℝ) / 1000 := by
  rw [Int.cast_sum, sum_div, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j, |(if d j then x j else 0) - ((if d j then c j else 0 : ℤ) : ℝ) / 1000| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, (1 / 1000 : ℝ) := by
      apply sum_le_sum
      intro j _
      cases hj : d j
      · simp
      · simpa [hj] using hc j
    _ = _ := by simp [div_eq_mul_inv]

private theorem fold_mod_integer (k : ℤ) :
    (k : ℝ) / 1000 = ((k / 1000 : ℤ) : ℝ) + ((k % 1000 : ℤ) : ℝ) / 1000 := by
  have h := Int.emod_add_mul_ediv k 1000
  have hc : ((k % 1000 : ℤ) : ℝ) + 1000 * ((k / 1000 : ℤ) : ℝ) = (k : ℝ) := by exact_mod_cast h
  linarith only [hc]

private theorem frac_of_small_rounding {x : ℝ} {w : ℤ} {z : ℤ}
    (hz0 : 0 ≤ z) (hz1 : z < 1000) (hsep : z ≤ 469 ∨ 533 ≤ z)
    (hx : |x - (w : ℝ) - (z : ℝ) / 1000| ≤ 29 / 1000) :
    Int.fract x ∉ Set.Icc (499 / 1000) (501 / 1000) := by
  intro h
  let b : ℤ := ⌊x⌋ - w
  have hf : x - (w : ℝ) = Int.fract x + (b : ℝ) := by
    change x - (w : ℝ) = x - (⌊x⌋ : ℝ) + ((⌊x⌋ - w : ℤ) : ℝ)
    push_cast
    ring
  rw [hf] at hx
  obtain ⟨hl, hh⟩ := abs_le.mp hx
  have hab : (499 / 1000 : ℝ) ≤ Int.fract x := h.1
  have hba : Int.fract x ≤ (501 / 1000 : ℝ) := h.2
  have hz0' : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0
  have hz1' : (z : ℝ) < 1000 := by exact_mod_cast hz1
  have hb : b = 0 := by
    by_contra hne
    rcases (show b ≤ -1 ∨ 1 ≤ b by omega) with hneg | hpos
    · have hneg' : (b : ℝ) ≤ -1 := by exact_mod_cast hneg
      linarith only [hneg', hl, hba, hz0']
    · have hpos' : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hpos
      linarith only [hpos', hh, hab, hz1']
  rw [hb, Int.cast_zero, add_zero] at hl hh
  rcases hsep with hsmall | hbig
  · have hs : (z : ℝ) ≤ 469 := by exact_mod_cast hsmall
    linarith only [hh, hab, hs]
  · have hs : (533 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hbig
    linarith only [hl, hba, hs]

private theorem cubic_seven_gap {α : ℝ} (ha : 2 < α) (he : α ^ 3 = 7 * α ^ 2 + 1)
    {ξ : ℝ} (hξ : ξ ∈ pisotCantorSet α) (n : ℕ) :
    Int.fract (ξ * α ^ n) ∉ Set.Icc (499 / 1000) (501 / 1000) := by
  obtain ⟨ε, rfl⟩ := hξ
  have hα : 1 < α := by linarith
  let σ : ℕ → Bool := fun j => ε (j+n)
  obtain ⟨z, hz⟩ := exact_shadow hα n ε
  obtain ⟨f, hf⟩ := seven_shadow_tail ha he n ε
  let g : Fin 3 → Bool := fun j => σ j
  let F : ℤ := ∑ j, if f j then sevenShadow j else 0
  let G : ℤ := ∑ j, if g j then sevenCantor j else 0
  have hF : |(∑ j : Fin 6, if f j then shadowError α j else 0) - (F : ℝ) / 1000| ≤ 6/1000 := by
    simpa [F] using sum_round f (fun j => shadowError α j) sevenShadow (shadow_quant ha he)
  have hG : |(∑ j : Fin 3, if g j then (1 - α⁻¹) * α⁻¹ ^ (j : ℕ) else 0) - (G : ℝ) / 1000| ≤ 3/1000 := by
    simpa [G] using sum_round g (fun j => (1 - α⁻¹) * α⁻¹ ^ (j : ℕ)) sevenCantor (cantor_quant ha he)
  have hforward := exact_forward3 hα σ
  have hdigit : (∑ j : Fin 3, digit σ j * ((1-α⁻¹)*α⁻¹ ^ (j : ℕ))) =
      (∑ j : Fin 3, if g j then (1 - α⁻¹) * α⁻¹ ^ (j : ℕ) else 0) := by
    apply sum_congr rfl
    intro j _
    cases h : σ j <;> simp [digit, g, h]
  rw [hdigit] at hforward
  have hbound := cantor_bounds hα (fun j => σ (j+3))
  have ht : |α⁻¹ ^ 3 * cantorPoint α (fun j => σ (j+3))| ≤ 3/1000 := by
    have hnon : 0 ≤ (α⁻¹ : ℝ)^3 := by positivity
    rw [abs_of_nonneg (mul_nonneg hnon hbound.1)]
    have hv := (rPolyBounds (seven_fraction ha he).1 (seven_fraction ha he).2 3).2
    exact (mul_le_of_le_one_right hnon hbound.2).trans (hv.trans (by norm_num))
  have hS := abs_add_le ((∑ j ∈ range n, digit ε (n - (j + 1)) * shadowError α j) -
        ∑ j : Fin 6, if f j then shadowError α j else 0)
    ((∑ j : Fin 6, if f j then shadowError α j else 0) - (F : ℝ) / 1000)
  have hT := abs_add_le (α⁻¹ ^ 3 * cantorPoint α (fun j => σ (j+3)))
    ((∑ j : Fin 3, if g j then (1 - α⁻¹) * α⁻¹ ^ (j : ℕ) else 0) - (G : ℝ) / 1000)
  have hS' : |(∑ j ∈ range n, digit ε (n - (j + 1)) * shadowError α j) - (F : ℝ) / 1000| ≤ 23/1000 := by
    rw [show (∑ j ∈ range n, digit ε (n - (j + 1)) * shadowError α j) - (F : ℝ) / 1000 =
      ((∑ j ∈ range n, digit ε (n - (j + 1)) * shadowError α j) -
        ∑ j : Fin 6, if f j then shadowError α j else 0) +
      ((∑ j : Fin 6, if f j then shadowError α j else 0) - (F : ℝ) / 1000) by ring]
    linarith only [hS, hf, hF]
  have hT' : |cantorPoint α σ - (G : ℝ) / 1000| ≤ 6/1000 := by
    rw [hforward, add_comm (∑ j : Fin 3, if g j then (1 - α⁻¹) * α⁻¹ ^ (j : ℕ) else 0), add_sub_assoc]
    linarith only [hT, ht, hG]
  have htotal : |cantorPoint α ε * α ^ n - (z : ℝ) - ((F + G : ℤ) : ℝ) / 1000| ≤ 29/1000 := by
    rw [hz, Int.cast_add]
    have h := abs_add_le ((∑ j ∈ range n, digit ε (n - (j + 1)) * shadowError α j) - (F : ℝ) / 1000)
      (cantorPoint α σ - (G : ℝ) / 1000)
    change |(z : ℝ) + cantorPoint α σ + (∑ j ∈ range n, digit ε (n-(j+1)) * shadowError α j) -
      (z : ℝ) - ((F : ℝ) + (G : ℝ))/1000| ≤ _
    rw [show (z : ℝ) + cantorPoint α σ + (∑ j ∈ range n, digit ε (n-(j+1)) * shadowError α j) -
        (z : ℝ) - ((F : ℝ) + (G : ℝ)) / 1000 =
        ((∑ j ∈ range n, digit ε (n-(j+1)) * shadowError α j) - (F : ℝ) / 1000) +
        (cantorPoint α σ - (G : ℝ) / 1000) by ring]
    linarith only [h, hS', hT']
  let k : ℤ := F + G
  have hcon : |cantorPoint α ε * α ^ n - ((z + k / 1000 : ℤ) : ℝ) -
      ((k % 1000 : ℤ) : ℝ) / 1000| ≤ 29/1000 := by
    change |cantorPoint α ε * α ^ n - (z : ℝ) - (k : ℝ) / 1000| ≤ _ at htotal
    rw [fold_mod_integer k] at htotal
    rw [Int.cast_add, ← sub_sub, sub_sub]
    exact htotal
  exact frac_of_small_rounding (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
    (seven_integer_gap f g) hcon

private theorem not_equidistributed_of_seven_gap {s : ℕ → ℝ}
    (h : ∀ n : ℕ, Int.fract (s n) ∉ Set.Icc (499 / 1000) (501 / 1000)) :
    ¬ IsEquidistributedModuloOne s := by
  intro he
  have hlim := he (499/1000) (501/1000) (by norm_num)
    (Set.Icc_subset_Icc (by norm_num) (by norm_num))
  have hzero : (fun n : ℕ => (((range n).filter fun j => Int.fract (s j) ∈
      Set.Icc (499 / 1000) (501 / 1000)).card : ℝ) / (n : ℝ)) = fun _ => 0 := by
    funext n
    simp [h]
  rw [hzero] at hlim
  have heq := tendsto_nhds_unique hlim (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  norm_num at heq

/-- At the coefficient seven, an exact finite digit certificate gives a common gap. -/
private theorem seven_case :
    (∃ β : ℝ, 7 < β ∧ β < 8 ∧ β ^ 3 = 7 * β ^ 2 + 1 ∧
      (minpoly ℚ β).natDegree = 3 ∧ IsPisot β) ∧
    ∀ α : ℝ, 2 < α → α ^ 3 = 7 * α ^ 2 + 1 →
      ∀ ξ ∈ pisotCantorSet α,
        (∀ n : ℕ, Int.fract (ξ * α ^ n) ∉ Set.Icc (499 / 1000) (501 / 1000)) ∧
        ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * α ^ (n + 1)) := by
  constructor
  · obtain ⟨α, hlo, hhi, hroot⟩ := cubic_exists 7 (by decide)
    norm_num at hlo hhi
    have hmin : cubicPolynomial ℚ 7 = minpoly ℚ α := by
      apply minpoly.eq_of_irreducible_of_monic (cubic_irreducible 7 (by decide)) _ (cubic_monic ℚ 7)
      rw [cubic_aeval]
      linarith only [hroot]
    have hdeg : (minpoly ℚ α).natDegree = 3 := by rw [← hmin, cubic_degree]
    exact ⟨α, hlo, hhi, by exact_mod_cast hroot, hdeg, cubic_isPisot (by linarith) hroot⟩
  · intro α ha he ξ hξ
    have h := cubic_seven_gap ha he hξ
    exact ⟨h, not_equidistributed_of_seven_gap (fun n => h (n + 1))⟩

/- Related work: Ralf Stephan, Criteria for Problem 10.61, §6 and the data file
   BB61/m0_gapsweep.json, reported a different numerical confinement gap at this cubic.
   The trace decomposition and basic cubic lemmas here follow the local CubicSeven
   development. The integer interval-union certificate and this gap are independent. -/

private abbrev SixInterval := ℤ × ℤ

private def sixContains (inner outer : SixInterval) : Bool :=
  decide (outer.1 ≤ inner.1 ∧ inner.2 ≤ outer.2)

private def sixStep (weight : ℤ) (old new : List SixInterval) : Bool :=
  old.all fun p => new.any (sixContains p) &&
    new.any (sixContains (p.1 + weight, p.2 + weight))

private def sixCheck : List ℤ → List (List SixInterval) → Bool
  | [], [base] => base.any (sixContains (-11000, 11000))
  | w :: ws, new :: old :: rows => sixStep w old new && sixCheck ws (old :: rows)
  | _, _ => false

private def sixOutside (p : SixInterval) : Bool :=
  decide (-100000000 ≤ p.1 ∧ p.2 < 200000000 ∧
    (p.2 < -61258000 ∨ -61246000 < p.1) ∧
    (p.2 < 38742000 ∨ 38754000 < p.1) ∧
    (p.2 < 138742000 ∨ 138754000 < p.1))

private def sixSubsum : List ℤ → ℤ → Prop
  | [], k => k = 0
  | w :: ws, k => sixSubsum ws k ∨ sixSubsum ws (k - w)

private theorem sixSubsumOfFn {n : ℕ} (weights : Fin n → ℤ) (bits : Fin n → Bool) :
    sixSubsum (List.ofFn weights) (∑ i, if bits i then weights i else 0) := by
  induction n with
  | zero => simp [sixSubsum]
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    cases h : bits 0
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, sixSubsum]
      exact Or.inl (ih (fun i => weights i.succ) (fun i => bits i.succ))
    · simp only [↓reduceIte, sixSubsum, add_sub_cancel_left]
      exact Or.inr (ih (fun i => weights i.succ) (fun i => bits i.succ))

private theorem sixSoundCore {ws : List ℤ} {k : ℤ} (h : sixSubsum ws k)
    {rows : List (List SixInterval)} (hv : sixCheck ws rows = true) (u : ℤ)
    (hu1 : -11000 ≤ u) (hu2 : u ≤ 11000) :
    ∃ row, rows.head? = some row ∧ ∃ p ∈ row, p.1 ≤ k + u ∧ k + u ≤ p.2 := by
  induction ws generalizing rows k with
  | nil =>
    change k = 0 at h
    subst k
    rcases rows with _ | ⟨row, rows⟩
    · simp [sixCheck] at hv
    rcases rows with _ | ⟨other, rows⟩
    · have hb : row.any (sixContains (-11000, 11000)) = true := hv
      obtain ⟨p, hp, hp'⟩ := List.any_eq_true.mp hb
      change decide (p.1 ≤ -11000 ∧ (11000 : ℤ) ≤ p.2) = true at hp'
      obtain ⟨h1, h2⟩ := of_decide_eq_true hp'
      exact ⟨row, rfl, p, hp, by omega, by omega⟩
    · simp [sixCheck] at hv
  | cons w ws ih =>
    rcases rows with _ | ⟨new, rows⟩
    · cases ws <;> simp [sixCheck] at hv
    rcases rows with _ | ⟨old, rows⟩
    · cases ws <;> simp [sixCheck] at hv
    change (sixStep w old new && sixCheck ws (old :: rows)) = true at hv
    obtain ⟨hstep, hold⟩ := Bool.and_eq_true_iff.mp hv
    change sixSubsum ws k ∨ sixSubsum ws (k - w) at h
    rcases h with hs | ht
    · obtain ⟨row, hrow, q, hq, hq1, hq2⟩ := ih hs hold
      have hEq : row = old := by simpa using hrow.symm
      have hq' : q ∈ old := hEq ▸ hq
      have hex := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hstep q hq')).1
      obtain ⟨p, hp, hpq⟩ := List.any_eq_true.mp hex
      change decide (p.1 ≤ q.1 ∧ q.2 ≤ p.2) = true at hpq
      obtain ⟨h1,h2⟩ := of_decide_eq_true hpq
      exact ⟨new, rfl, p, hp, h1.trans hq1, hq2.trans h2⟩
    · obtain ⟨row, hrow, q, hq, hq1, hq2⟩ := ih ht hold
      have hEq : row = old := by simpa using hrow.symm
      have hq' : q ∈ old := hEq ▸ hq
      have hex := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hstep q hq')).2
      obtain ⟨p, hp, hpq⟩ := List.any_eq_true.mp hex
      change decide (p.1 ≤ q.1 + w ∧ q.2 + w ≤ p.2) = true at hpq
      obtain ⟨h1,h2⟩ := of_decide_eq_true hpq
      exact ⟨new, rfl, p, hp, by omega, by omega⟩

private def sixShadow (j : Fin 13) : ℤ :=
  match j.val with
  | 0 => 2752466
  | 1 => 30352890
  | 2 => -34473219
  | 3 => -4086850
  | 4 => 5831789
  | 5 => 517513
  | 6 => -981771
  | 7 => -58835
  | 8 => 164501
  | 9 => 5233
  | 10 => -27436
  | 11 => -113
  | _ => 4555
private def sixCantor (j : Fin 6) : ℤ :=
  match j.val with
  | 0 => 83409442
  | 1 => 13838092
  | 2 => 2295817
  | 3 => 380889
  | 4 => 63192
  | _ => 10484
private def sixOrder : Fin 19 → Fin 13 ⊕ Fin 6 := ![
Sum.inr 0,
  Sum.inl 2,
  Sum.inl 1,
  Sum.inr 1,
  Sum.inl 4,
  Sum.inl 3,
  Sum.inl 0,
  Sum.inr 2,
  Sum.inl 6,
  Sum.inl 5,
  Sum.inr 3,
  Sum.inl 8,
  Sum.inr 4,
  Sum.inl 7,
  Sum.inl 10,
  Sum.inr 5,
  Sum.inl 9,
  Sum.inl 12,
  Sum.inl 11]

/-- Interval covers for ordered subset sums with initial rounding and tail slack. -/
private def sixTable : List (List SixInterval) := [
[(-39639224, -39282875), (-39258335, -38765362), (-38740822, -38301104), (-38276564, -37783591), (-37759051, -37402702), (-37343407, -36987058), (-36962518, -36005287), (-35988356, -34214254), (-34210052, -27864952), (-27860750, -26086648), (-26069717, -22167195), (-22150264, -20376162), (-20371960, -14026860), (-14022658, -12248556), (-12231625, -11274394), (-11249854, -10893505), (-10834210, -10477861), (-10453321, -9960348), (-9935808, -9496090), (-9471550, -8412472), (-8387932, -7948214), (-7923674, -7430701), (-7406161, -7049812), (-6990517, -6634168), (-6609628, -5652397), (-5635466, 22224663), (22241594, 23198825), (23223365, 23579714), (23639009, 23995358), (24019898, 24512871), (24537411, 24977129), (25001669, 26060747), (26085287, 26525005), (26549545, 27042518), (27067058, 27423407), (27482702, 27839051), (27863591, 28820822), (28837753, 30611855), (30616057, 36961157), (36965359, 38739461), (38756392, 42658914), (42675845, 57322794), (57339725, 61242247), (61259178, 63033280), (63037482, 69382582), (69386784, 71160886), (71177817, 72135048), (72159588, 72515937), (72575232, 72931581), (72956121, 73449094), (73473634, 73913352), (73937892, 74996970), (75021510, 75461228), (75485768, 75978741), (76003281, 76359630), (76418925, 76775274), (76799814, 77757045), (77773976, 105634105), (105651036, 106608267), (106632807, 106989156), (107048451, 107404800), (107429340, 107922313), (107946853, 108386571), (108411111, 109470189), (109494729, 109934447), (109958987, 110451960), (110476500, 110832849), (110892144, 111248493), (111273033, 112230264), (112247195, 114021297), (114025499, 120370599), (120374801, 122148903), (122165834, 126068356), (126085287, 127859389), (127863591, 134208691), (134212893, 135986995), (136003926, 136961157), (136985697, 137342046), (137401341, 137757690), (137782230, 138275203), (138299743, 138739461), (138764001, 139256974), (139281514, 139637863)],
  [(-39639224, -39282875), (-39258335, -38765362), (-38740822, -38301104), (-38276564, -37783591), (-37759051, -37402702), (-37343407, -36987058), (-36962518, -36005287), (-35988356, -34214254), (-34210052, -27864952), (-27860750, -26086648), (-26069717, -22167195), (-22150264, -20376162), (-20371960, -14026860), (-14022658, -12248556), (-12231625, -11274394), (-11249854, -10893505), (-10834210, -10477861), (-10453321, -9960348), (-9935808, -9496090), (-9471550, -8412472), (-8387932, -7948214), (-7923674, -7430701), (-7406161, -7049812), (-6990517, -6634168), (-6609628, -5652397), (-5635466, 22224663), (22241594, 23198825), (23223365, 23579714), (23639009, 23995358), (24019898, 24512871), (24537411, 24977129), (25001669, 26060747), (26085287, 26525005), (26549545, 27042518), (27067058, 27423407), (27482702, 27839051), (27863591, 28820822), (28837753, 30611855), (30616057, 36961157), (36965359, 38739461), (38756392, 42658914), (42675845, 44449947), (44454149, 50799249), (50803451, 52577553), (52594484, 53551715), (53576255, 53932604), (53991899, 54348248), (54372788, 54865761), (54890301, 55330019), (55354559, 55847532), (55872072, 56228421)],
  [(-5166005, -4809656), (-4785116, -4292143), (-4267603, -3827885), (-3803345, -3310372), (-3285832, -2929483), (-2870188, -2513839), (-2489299, -1532068), (-1515137, 258965), (263167, 6608267), (6612469, 8386571), (8403502, 12306024), (12322955, 14097057), (14101259, 20446359), (20450561, 22224663), (22241594, 23198825), (23223365, 23579714), (23639009, 23995358), (24019898, 24512871), (24537411, 24977129), (25001669, 26060747), (26085287, 26525005), (26549545, 27042518), (27067058, 27423407), (27482702, 27839051), (27863591, 28820822), (28837753, 30611855), (30616057, 36961157), (36965359, 38739461), (38756392, 42658914), (42675845, 44449947), (44454149, 50799249), (50803451, 52577553), (52594484, 53551715), (53576255, 53932604), (53991899, 54348248), (54372788, 54865761), (54890301, 55330019), (55354559, 55847532), (55872072, 56228421)],
  [(-5166005, -4809656), (-4785116, -4292143), (-4267603, -3827885), (-3803345, -3310372), (-3285832, -2929483), (-2870188, -2513839), (-2489299, -1532068), (-1515137, 258965), (263167, 6608267), (6612469, 8386571), (8403502, 12306024), (12322955, 14097057), (14101259, 20446359), (20450561, 22224663), (22241594, 23198825), (23223365, 23579714), (23639009, 23995358), (24019898, 24512871), (24537411, 24977129), (25001669, 25494642), (25519182, 25875531)],
  [(-5166005, -4809656), (-4785116, -4292143), (-4267603, -3827885), (-3803345, -3310372), (-3285832, -2929483), (-2870188, -2513839), (-2489299, -1532068), (-1515137, 258965), (263167, 6608267), (6612469, 8386571), (8403502, 9360733), (9385273, 9741622), (9800917, 10157266), (10181806, 10674779), (10699319, 11139037), (11163577, 11656550), (11681090, 12037439)],
  [(-5166005, -4809656), (-4785116, -4292143), (-4267603, -3827885), (-3803345, -3310372), (-3285832, -2929483), (-2870188, -2513839), (-2489299, -1532068), (-1515137, 258965), (263167, 776478), (780680, 2554782), (2571713, 3528944), (3553484, 3909833), (3969128, 4325477), (4350017, 4842990), (4867530, 5307248), (5331788, 5824761), (5849301, 6205650)],
  [(-1079155, -722806), (-698266, -205293), (-180753, 258965), (283505, 776478), (801018, 1157367), (1216662, 1573011), (1597551, 2554782), (2571713, 3528944), (3553484, 3909833), (3969128, 4325477), (4350017, 4842990), (4867530, 5307248), (5331788, 5824761), (5849301, 6205650)],
  [(-1079155, -722806), (-698266, -205293), (-180753, 258965), (283505, 776478), (801018, 1157367), (1216662, 1573011), (1597551, 2090524), (2115064, 2554782), (2579322, 3072295), (3096835, 3453184)],
  [(-1079155, -722806), (-698266, -205293), (-180753, 258965), (283505, 776478), (801018, 1157367)],
  [(-97384, 258965), (283505, 776478), (801018, 1157367)],
  [(-97384, 258965), (283505, 639854)],
  [(-97384, 258965)],
  [(-97384, 94464)],
  [(-97384, 31272)],
  [(-38549, 31272)],
  [(-11113, 31272)],
  [(-11113, 20788)],
  [(-11113, 15555)],
  [(-11113, 11000)],
  [(-11000, 11000)]]

private theorem sixOrderBijective : Function.Bijective sixOrder := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, by simp⟩
  change ∀ i j : Fin 19, sixOrder i = sixOrder j → i = j
  decide +kernel

private theorem sixIntegerGap (e : Fin 13 → Bool) (f : Fin 6 → Bool)
    (u : ℤ) (hu1 : -11000 ≤ u) (hu2 : u ≤ 11000) :
    let k := (∑ i, if e i then sixShadow i else 0) + (∑ i, if f i then sixCantor i else 0)
    let res := (k + u) % 100000000
    res < 38742000 ∨ 38754000 < res := by
  let weight := Sum.elim sixShadow sixCantor
  let bits := Sum.elim e f
  let W := Equiv.ofBijective sixOrder sixOrderBijective
  let k := (∑ i, if e i then sixShadow i else 0) + (∑ i, if f i then sixCantor i else 0)
  have hk : (∑ i, if bits (sixOrder i) then weight (sixOrder i) else 0) = k := by
    change (∑ i, (fun j => if bits j then weight j else 0) (W i)) = k
    exact (W.sum_comp (fun j => if bits j then weight j else 0)).trans
      (Fintype.sum_sum_type (fun j => if bits j then weight j else 0))
  have hsub := sixSubsumOfFn (fun i => weight (sixOrder i)) (fun i => bits (sixOrder i))
  rw [hk] at hsub
  have hc : sixCheck (List.ofFn (fun i => weight (sixOrder i))) sixTable = true := by decide +kernel
  obtain ⟨row, hr, p, hp, h1, h2⟩ := sixSoundCore hsub hc u hu1 hu2
  have hout : (sixTable.head?.getD []).all sixOutside = true := by decide +kernel
  rw [hr] at hout
  have hsep := List.all_eq_true.mp hout p hp
  change decide (-100000000 ≤ p.1 ∧ p.2 < 200000000 ∧
    (p.2 < -61258000 ∨ -61246000 < p.1) ∧
    (p.2 < 38742000 ∨ 38754000 < p.1) ∧
    (p.2 < 138742000 ∨ 138754000 < p.1)) = true at hsep
  have hsep' := of_decide_eq_true hsep
  change (k + u) % 100000000 < 38742000 ∨ 38754000 < (k + u) % 100000000
  omega

private noncomputable def sixShadowError (α : ℝ) (j : ℕ) : ℝ :=
  (α - 1) * α ^ j - (coefficientInt 6 j : ℝ)

private noncomputable def sixInverseCorrection (r : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => -(r ^ 2)
  | j + 2 => -(r ^ 2) * sixInverseCorrection r (j + 1) - r * sixInverseCorrection r j

private theorem sixCorrectionInverse (α : ℝ) (j : ℕ) :
    correction α j = sixInverseCorrection α⁻¹ j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 | 1 => rfl
    | j + 2 => simp only [correction, sixInverseCorrection, ih j (by omega), ih (j+1) (by omega)]

private theorem six_fraction {α : ℝ} (ha : 2 < α) (he : α ^ 3 = 6 * α ^ 2 + 1) :
    (1659055841/10000000000 : ℝ) ≤ α⁻¹ ∧ α⁻¹ ≤ 1659055842/10000000000 := by
  have ha' : 0 < α := by linarith
  have hr : 0 ≤ α⁻¹ := by positivity
  have hroot : α ^ 3 = (6 : ℕ) * α ^ 2 + 1 := by exact_mod_cast he
  have hd := root_diff ha'.ne' hroot
  simp only [Nat.cast_ofNat] at hd
  have key : 6 * α⁻¹ + α⁻¹ ^ 3 = 1 := by
    calc
      _ = (6 + α⁻¹ ^ 2) * α⁻¹ := by ring
      _ = α * α⁻¹ := by rw [show 6 + α⁻¹ ^ 2 = α by linarith only [hd]]
      _ = 1 := mul_inv_cancel₀ ha'.ne'
  constructor
  · by_contra! hlo
    have hp := pow_le_pow_left₀ hr hlo.le 3
    linarith only [hlo, hp, key]
  · by_contra! hhi
    have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (1659055842/10000000000 : ℝ)) hhi.le 3
    linarith only [hhi, hp, key]

private theorem sixShadowZero {α : ℝ} (ha : 2 < α) (he : α ^ 3 = 6 * α ^ 2 + 1) :
    sixShadowError α 0 = α⁻¹ ^ 2 := by
  have hh : α ^ 3 = ((6 : ℕ) : ℝ) * α ^ 2 + 1 := by exact_mod_cast he
  have hd := root_diff (show α ≠ 0 by linarith) hh
  norm_num at hd ⊢
  simp [sixShadowError, coefficientInt]
  linarith only [hd]

private theorem sixShadowSucc {α : ℝ} (ha : 2 < α) (he : α ^ 3 = 6 * α ^ 2 + 1) (j : ℕ) :
    sixShadowError α (j + 1) = sixInverseCorrection α⁻¹ (j + 1) - sixInverseCorrection α⁻¹ (j + 2) := by
  have hh : α ^ 3 = ((6 : ℕ) : ℝ) * α ^ 2 + 1 := by exact_mod_cast he
  simp only [sixShadowError, coefficientInt, Int.cast_sub, trace_identity (show α ≠ 0 by linarith) hh,
    ← sixCorrectionInverse, pow_succ α (j + 1)]
  ring

private theorem sixPowBounds {r : ℝ} (hl : (1659055841/10000000000 : ℝ) ≤ r) (hu : r ≤ 1659055842/10000000000)
    (j : ℕ) : (1659055841/10000000000 : ℝ) ^ j ≤ r ^ j ∧ r ^ j ≤ (1659055842/10000000000 : ℝ) ^ j := by
  have hr : 0 ≤ r := by linarith
  exact ⟨pow_le_pow_left₀ (by norm_num) hl j, pow_le_pow_left₀ hr hu j⟩

set_option maxHeartbeats 1000000 in
private theorem sixShadowQuant {α : ℝ} (ha : 2 < α) (he : α ^ 3 = 6 * α ^ 2 + 1) (j : Fin 13) :
    |sixShadowError α j - ((sixShadow j : ℤ) : ℝ) / 100000000| ≤ 1/100000000 := by
  obtain ⟨hl, hu⟩ := six_fraction ha he
  have h2 := sixPowBounds hl hu 2
  have h3 := sixPowBounds hl hu 3
  have h4 := sixPowBounds hl hu 4
  have h5 := sixPowBounds hl hu 5
  have h6 := sixPowBounds hl hu 6
  have h7 := sixPowBounds hl hu 7
  have h8 := sixPowBounds hl hu 8
  have h9 := sixPowBounds hl hu 9
  have h10 := sixPowBounds hl hu 10
  have h11 := sixPowBounds hl hu 11
  have h12 := sixPowBounds hl hu 12
  have h13 := sixPowBounds hl hu 13
  have h14 := sixPowBounds hl hu 14
  have h15 := sixPowBounds hl hu 15
  have h16 := sixPowBounds hl hu 16
  have h17 := sixPowBounds hl hu 17
  have h18 := sixPowBounds hl hu 18
  have h19 := sixPowBounds hl hu 19
  have h20 := sixPowBounds hl hu 20
  have h21 := sixPowBounds hl hu 21
  have h22 := sixPowBounds hl hu 22
  have h23 := sixPowBounds hl hu 23
  have h24 := sixPowBounds hl hu 24
  have h25 := sixPowBounds hl hu 25
  have h26 := sixPowBounds hl hu 26
  apply abs_le.mpr
  fin_cases j
  · change -(1/100000000 : ℝ) ≤ sixShadowError α 0 - 2752466/100000000 ∧
        sixShadowError α 0 - 2752466/100000000 ≤ 1/100000000
    rw [sixShadowZero ha he]
    constructor <;> linarith only [h2.1, h2.2]
  all_goals
    simp only [Fin.reduceFinMk]
    rw [sixShadowSucc ha he]
    norm_num [sixShadow, sixInverseCorrection]
    ring_nf
    constructor <;> linarith only [hl, hu, 
      h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2,
      h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2, h11.1, h11.2,
      h12.1, h12.2, h13.1, h13.2, h14.1, h14.2, h15.1, h15.2, h16.1, h16.2,
      h17.1, h17.2, h18.1, h18.2, h19.1, h19.2, h20.1, h20.2, h21.1, h21.2,
      h22.1, h22.2, h23.1, h23.2, h24.1, h24.2, h25.1, h25.2, h26.1, h26.2]

private theorem sixCantorQuant {α : ℝ} (ha : 2 < α) (he : α ^ 3 = 6 * α ^ 2 + 1) (j : Fin 6) :
    |(1 - α⁻¹) * α⁻¹ ^ (j : ℕ) - ((sixCantor j : ℤ) : ℝ) / 100000000| ≤ 1/100000000 := by
  obtain ⟨hl, hu⟩ := six_fraction ha he
  have h2 := sixPowBounds hl hu 2
  have h3 := sixPowBounds hl hu 3
  have h4 := sixPowBounds hl hu 4
  have h5 := sixPowBounds hl hu 5
  have h6 := sixPowBounds hl hu 6
  apply abs_le.mpr
  fin_cases j <;> norm_num [sixCantor] <;> ring_nf <;>
    constructor <;> linarith only [hl, hu, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

private theorem sixExactShadow {α : ℝ} (ha : 1 < α) (n : ℕ) (ε : ℕ → Bool) :
    ∃ z : ℤ, cantorPoint α ε * α ^ n = (z : ℝ) + cantorPoint α (fun j => ε (j + n)) +
      ∑ j ∈ range n, digit ε (n - (j + 1)) * sixShadowError α j := by
  induction n generalizing ε with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    let shifted := fun j => ε (j + 1)
    obtain ⟨z, hz⟩ := ih shifted
    let D : ℤ := if ε 0 then coefficientInt 6 n else 0
    refine ⟨z + D, ?_⟩
    have hd : (D : ℝ) = digit ε 0 * (coefficientInt 6 n : ℝ) := by
      cases h : ε 0 <;> simp [D, digit, h]
    have ht : (fun j => shifted (j + n)) = fun j => ε (j + (n + 1)) := by
      funext j
      simp [shifted, Nat.add_assoc]
    rw [ht] at hz
    have hform : cantorPoint α ε * α ^ (n + 1) =
        digit ε 0 * ((α - 1) * α ^ n) + cantorPoint α shifted * α ^ n := by
      calc
        _ = (cantorPoint α ε * α) * α ^ n := by rw [pow_succ]; ring
        _ = _ := by rw [cantor_shift ha, add_mul, mul_assoc]
    have hindex : (∑ j ∈ range n, digit shifted (n - (j+1)) * sixShadowError α j) =
        ∑ j ∈ range n, digit ε (n + 1 - (j+1)) * sixShadowError α j := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have hidx : n - (j + 1) + 1 = n + 1 - (j + 1) := by omega
      simp only [digit, shifted, hidx]
    rw [hindex] at hz
    rw [hform, hz, Int.cast_add, hd, sum_range_succ, Nat.sub_self]
    unfold sixShadowError
    ring

private theorem sixCorrectionBound {α : ℝ} (ha : 2 < α) (he : α ^ 3 = 6 * α ^ 2 + 1) (n : ℕ) :
    |sixInverseCorrection α⁻¹ n| ≤ 2 * (43 / 100 : ℝ) ^ n := by
  obtain ⟨_, hr'⟩ := six_fraction ha he
  have hr : 0 ≤ α⁻¹ := by positivity
  have hr2 : α⁻¹ ^ 2 ≤ (1659055842 / 10000000000 : ℝ) ^ 2 := pow_le_pow_left₀ hr hr' _
  have hcoef : α⁻¹ ^ 2 * (43 / 100 : ℝ) + α⁻¹ ≤ (43 / 100 : ℝ) ^ 2 := by linarith only [hr', hr2]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [sixInverseCorrection]
    | 1 =>
      simp only [sixInverseCorrection, abs_neg, abs_of_nonneg (sq_nonneg (α⁻¹ : ℝ)), pow_one]
      linarith only [hr2]
    | n + 2 =>
      change |-(α⁻¹ ^ 2) * sixInverseCorrection α⁻¹ (n + 1) - α⁻¹ * sixInverseCorrection α⁻¹ n| ≤ _
      calc
        _ ≤ |-(α⁻¹ ^ 2) * sixInverseCorrection α⁻¹ (n + 1)| + |α⁻¹ * sixInverseCorrection α⁻¹ n| :=
          abs_sub _ _
        _ = α⁻¹ ^ 2 * |sixInverseCorrection α⁻¹ (n + 1)| + α⁻¹ * |sixInverseCorrection α⁻¹ n| := by
          rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (α⁻¹ : ℝ)), abs_mul, abs_of_nonneg hr]
        _ ≤ α⁻¹ ^ 2 * (2 * (43 / 100 : ℝ) ^ (n + 1)) + α⁻¹ * (2 * (43 / 100 : ℝ) ^ n) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih (n + 1) (by omega)) (sq_nonneg _))
            (mul_le_mul_of_nonneg_left (ih n (by omega)) hr)
        _ = (2 * (43 / 100 : ℝ) ^ n) * (α⁻¹ ^ 2 * (43 / 100) + α⁻¹) := by rw [pow_succ]; ring
        _ ≤ (2 * (43 / 100 : ℝ) ^ n) * (43 / 100 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = _ := by rw [pow_add]; ring

private theorem six_shadow_tail {α : ℝ} (ha : 2 < α) (he : α ^ 3 = 6 * α ^ 2 + 1)
    (n : ℕ) (ε : ℕ → Bool) :
    ∃ f : Fin 13 → Bool,
      |(∑ j ∈ range n, digit ε (n - (j + 1)) * sixShadowError α j) -
        (∑ j : Fin 13, if f j then sixShadowError α j else 0)| ≤ 8622 / 100000000 := by
  let v (j : ℕ) := if j < n then digit ε (n - (j + 1)) * sixShadowError α j else 0
  refine ⟨fun j => if (j : ℕ) < n then ε (n - (j + 1)) else false, ?_⟩
  have heq : (∑ j ∈ range n, digit ε (n - (j+1)) * sixShadowError α j) =
      ∑ j ∈ range (13+n), v j := by
    trans ∑ j ∈ range n, v j
    · apply sum_congr rfl
      intro j hj
      simp [v, mem_range.mp hj]
    · apply sum_subset (range_mono (by omega : n ≤ 13+n))
      intro j _ hNot
      have hj : ¬ j < n := fun h => hNot (mem_range.mpr h)
      exact if_neg hj
  rw [heq, sum_range_add]
  have hfirst : (∑ j : Fin 13, if (if (j : ℕ) < n then ε (n - (j + 1)) else false)
      then sixShadowError α j else 0) = ∑ j ∈ range 13, v j := by
    trans ∑ j : Fin 13, v j.val
    · apply sum_congr rfl
      intro j _
      by_cases hj : (j : ℕ) < n
      · cases hj' : ε (n - (j+1)) <;> simp [v, digit, hj, hj']
      · simp [v, hj]
    · exact Fin.sum_univ_eq_sum_range v 13
  rw [hfirst, add_sub_cancel_left]
  let q : ℝ := 43/100
  calc
    _ ≤ ∑ j ∈ range n, |v (13+j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range n, (2 * (1+q) * q^13) * q^j := by
      apply sum_le_sum
      intro j _
      have hj : |sixShadowError α (13+j)| ≤ 2 * (1+q) * q^(13+j) := by
        rw [show 13+j = (12+j)+1 by omega, sixShadowSucc ha he]
        have h := abs_sub (sixInverseCorrection α⁻¹ (12+j+1)) (sixInverseCorrection α⁻¹ (12+j+2))
        refine h.trans (le_trans (add_le_add (sixCorrectionBound ha he _) (sixCorrectionBound ha he _)) ?_)
        change 2 * q^(12+j+1) + 2 * q^(12+j+2) ≤ 2 * (1+q) * q^(12+j+1)
        rw [show 12+j+2 = (12+j+1)+1 by omega, pow_succ]
        exact le_of_eq (by ring)
      rw [pow_add] at hj
      rw [show (2 * (1+q) * q^13) * q^j = 2 * (1+q) * (q^13 * q^j) by ring]
      by_cases hh : 13+j < n
      · simp only [v, if_pos hh, abs_mul, abs_of_nonneg (digit_nonneg ε _)]
        exact (digit_mul_le ε _ (abs_nonneg _)).trans hj
      · simp only [v, if_neg hh, abs_zero]
        positivity
    _ ≤ 8622/100000000 := by
      have hgeo := hasSum_geometric_of_lt_one (show 0 ≤ q by norm_num [q]) (show q < 1 by norm_num [q])
      have hg := hgeo.mul_left (2*(1+q)*q^13)
      exact (hg.summable.sum_le_tsum _ (fun j _ => by positivity)).trans
        (by rw [hg.tsum_eq]; norm_num [q])

private theorem sixSumRound {ι : Type*} [Fintype ι] (d : ι → Bool)
    (x : ι → ℝ) (c : ι → ℤ) (hc : ∀ j, |x j - (c j : ℝ) / 100000000| ≤ 1/100000000) :
    |(∑ j, if d j then x j else 0) - ((∑ j, if d j then c j else 0 : ℤ) : ℝ) / 100000000| ≤
      (Fintype.card ι : ℝ) / 100000000 := by
  rw [Int.cast_sum, sum_div, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j, |(if d j then x j else 0) - ((if d j then c j else 0 : ℤ) : ℝ) / 100000000| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, (1 / 100000000 : ℝ) := by
      apply sum_le_sum
      intro j _
      cases hj : d j
      · simp
      · simpa [hj] using hc j
    _ = _ := by simp [div_eq_mul_inv]

private theorem sixExactForward {α : ℝ} (ha : 1 < α) (d : ℕ) (ε : ℕ → Bool) :
    cantorPoint α ε = (∑ j : Fin d, digit ε j * ((1 - α⁻¹) * α⁻¹ ^ (j : ℕ))) +
      α⁻¹ ^ d * cantorPoint α (fun j => ε (j + d)) := by
  have ha' : α ≠ 0 := by linarith
  have hstep (f : ℕ → Bool) :
      cantorPoint α f = digit f 0 * (1 - α⁻¹) + α⁻¹ * cantorPoint α (fun j => f (j + 1)) := by
    have hs := cantor_shift ha f
    calc
      _ = (cantorPoint α f * α) * α⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ ha', mul_one]
      _ = _ := by rw [hs]; field_simp
  induction d generalizing ε with
  | zero => simp
  | succ d ih =>
    let shifted := fun j : ℕ => ε (j + 1)
    rw [hstep ε, ih shifted, Fin.sum_univ_succ]
    have hsum : α⁻¹ * (∑ j : Fin d, digit shifted j * ((1 - α⁻¹) * α⁻¹ ^ (j : ℕ))) =
        ∑ j : Fin d, digit ε j.succ * ((1 - α⁻¹) * α⁻¹ ^ (j.succ : ℕ)) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      change α⁻¹ * (digit ε ((i : ℕ) + 1) * ((1 - α⁻¹) * α⁻¹ ^ (i : ℕ))) =
        digit ε ((i : ℕ) + 1) * ((1 - α⁻¹) * α⁻¹ ^ ((i : ℕ) + 1))
      rw [pow_succ]
      ring
    have hind : (fun j => shifted (j + d)) = fun j => ε (j + (d + 1)) := by
      funext j
      simp [shifted, Nat.add_assoc]
    simp only [hind, mul_add, hsum, Fin.val_zero, pow_zero, mul_one, pow_succ]
    ring

private theorem sixFracFromRounding {x : ℝ} {z k : ℤ}
    (h : |x - (z : ℝ) - (k : ℝ) / 100000000| ≤ 10999/100000000)
    (hgap : ∀ u : ℤ, -11000 ≤ u → u ≤ 11000 →
      (k + u) % 100000000 < 38742000 ∨ 38754000 < (k + u) % 100000000) :
    Int.fract x ∉ Set.Icc (38742000/100000000) (38754000/100000000) := by
  let y := (x - (z : ℝ)) * 100000000
  let u : ℤ := ⌊y⌋ - k
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hfl := Int.floor_le y
  have hfh := Int.lt_floor_add_one y
  have hul' : -(11000 : ℝ) ≤ (u : ℝ) := by
    dsimp [u]
    rw [Int.cast_sub]
    dsimp [y] at hfh
    linarith only [hfh, hl]
  have huu' : (u : ℝ) ≤ 11000 := by
    dsimp [u]
    rw [Int.cast_sub]
    dsimp [y] at hfl
    linarith only [hfl, hu]
  have hul : -11000 ≤ u := by exact_mod_cast hul'
  have huu : u ≤ 11000 := by exact_mod_cast huu'
  have hu_eq : k + u = ⌊y⌋ := by dsimp [u]; omega
  let a : ℤ := ⌊Int.fract x * 100000000⌋
  have hy_eq : y = (((⌊x⌋ - z) * 100000000 : ℤ) : ℝ) + Int.fract x * 100000000 := by
    change (x - (z : ℝ)) * 100000000 =
      (((⌊x⌋ - z) * 100000000 : ℤ) : ℝ) + (x - (⌊x⌋ : ℝ)) * 100000000
    push_cast
    ring
  have hmod : (k + u) % 100000000 = a % 100000000 := by
    rw [hu_eq, hy_eq, Int.floor_intCast_add]
    change (((⌊x⌋ - z) * 100000000) + a) % 100000000 = a % 100000000
    omega
  intro hx
  have hxlo : (38742000/100000000 : ℝ) ≤ Int.fract x := hx.1
  have hxhi : Int.fract x ≤ (38754000/100000000 : ℝ) := hx.2
  have hal : 38742000 ≤ a := Int.le_floor.mpr (by norm_num; linarith only [hxlo])
  have hah : a ≤ 38754000 := by
    have hreal : Int.fract x * 100000000 ≤ (38754000 : ℝ) := by linarith only [hxhi]
    simpa using Int.floor_mono hreal
  have ha : a % 100000000 = a := Int.emod_eq_of_lt (by omega) (by omega)
  have hg := hgap u hul huu
  rw [hmod, ha] at hg
  omega

private theorem cubic_six_gap {α : ℝ} (ha : 2 < α) (he : α ^ 3 = 6 * α ^ 2 + 1)
    {ξ : ℝ} (hξ : ξ ∈ pisotCantorSet α) (n : ℕ) :
    Int.fract (ξ * α ^ n) ∉ Set.Icc (38742000/100000000) (38754000/100000000) := by
  obtain ⟨ε, rfl⟩ := hξ
  have hα : 1 < α := by linarith
  let σ : ℕ → Bool := fun j => ε (j+n)
  obtain ⟨z, hz⟩ := sixExactShadow hα n ε
  obtain ⟨f, hf⟩ := six_shadow_tail ha he n ε
  let g : Fin 6 → Bool := fun j => σ j
  let F : ℤ := ∑ j, if f j then sixShadow j else 0
  let G : ℤ := ∑ j, if g j then sixCantor j else 0
  have hF : |(∑ j : Fin 13, if f j then sixShadowError α j else 0) - (F : ℝ) / 100000000| ≤
      13/100000000 := by
    simpa [F] using sixSumRound f (fun j => sixShadowError α j) sixShadow (sixShadowQuant ha he)
  have hG : |(∑ j : Fin 6, if g j then (1 - α⁻¹) * α⁻¹ ^ (j : ℕ) else 0) -
      (G : ℝ) / 100000000| ≤ 6/100000000 := by
    simpa [G] using sixSumRound g (fun j => (1 - α⁻¹) * α⁻¹ ^ (j : ℕ)) sixCantor (sixCantorQuant ha he)
  have hforward := sixExactForward hα 6 σ
  have hdigit : (∑ j : Fin 6, digit σ j * ((1-α⁻¹)*α⁻¹ ^ (j : ℕ))) =
      (∑ j : Fin 6, if g j then (1 - α⁻¹) * α⁻¹ ^ (j : ℕ) else 0) := by
    apply sum_congr rfl
    intro j _
    cases h : σ j <;> simp [digit, g, h]
  rw [hdigit] at hforward
  have hbound := cantor_bounds hα (fun j => σ (j+6))
  have ht : |α⁻¹ ^ 6 * cantorPoint α (fun j => σ (j+6))| ≤ 2086/100000000 := by
    have hnon : 0 ≤ (α⁻¹ : ℝ)^6 := by positivity
    rw [abs_of_nonneg (mul_nonneg hnon hbound.1)]
    have hv := (sixPowBounds (six_fraction ha he).1 (six_fraction ha he).2 6).2
    exact (mul_le_of_le_one_right hnon hbound.2).trans (hv.trans (by norm_num))
  have hS := abs_add_le ((∑ j ∈ range n, digit ε (n - (j + 1)) * sixShadowError α j) -
        ∑ j : Fin 13, if f j then sixShadowError α j else 0)
    ((∑ j : Fin 13, if f j then sixShadowError α j else 0) - (F : ℝ) / 100000000)
  have hT := abs_add_le (α⁻¹ ^ 6 * cantorPoint α (fun j => σ (j+6)))
    ((∑ j : Fin 6, if g j then (1 - α⁻¹) * α⁻¹ ^ (j : ℕ) else 0) - (G : ℝ) / 100000000)
  have hS' : |(∑ j ∈ range n, digit ε (n - (j + 1)) * sixShadowError α j) -
      (F : ℝ) / 100000000| ≤ (8622+13)/100000000 := by
    rw [show (∑ j ∈ range n, digit ε (n - (j + 1)) * sixShadowError α j) - (F : ℝ) / 100000000 =
      ((∑ j ∈ range n, digit ε (n - (j + 1)) * sixShadowError α j) -
        ∑ j : Fin 13, if f j then sixShadowError α j else 0) +
      ((∑ j : Fin 13, if f j then sixShadowError α j else 0) - (F : ℝ) / 100000000) by ring]
    linarith only [hS, hf, hF]
  have hT' : |cantorPoint α σ - (G : ℝ) / 100000000| ≤ (2086+6)/100000000 := by
    rw [hforward, add_comm (∑ j : Fin 6, if g j then (1 - α⁻¹) * α⁻¹ ^ (j : ℕ) else 0), add_sub_assoc]
    linarith only [hT, ht, hG]
  apply sixFracFromRounding (z := z) (k := F+G)
  · rw [hz, Int.cast_add]
    have h := abs_add_le ((∑ j ∈ range n, digit ε (n - (j + 1)) * sixShadowError α j) - (F : ℝ) / 100000000)
      (cantorPoint α σ - (G : ℝ) / 100000000)
    change |(z : ℝ) + cantorPoint α σ + (∑ j ∈ range n, digit ε (n-(j+1)) * sixShadowError α j) -
      (z : ℝ) - ((F : ℝ) + (G : ℝ))/100000000| ≤ _
    rw [show (z : ℝ) + cantorPoint α σ + (∑ j ∈ range n, digit ε (n-(j+1)) * sixShadowError α j) -
        (z : ℝ) - ((F : ℝ) + (G : ℝ))/100000000 =
        ((∑ j ∈ range n, digit ε (n-(j+1)) * sixShadowError α j) - (F : ℝ) / 100000000) +
        (cantorPoint α σ - (G : ℝ) / 100000000) by ring]
    linarith only [h, hS', hT']
  · exact sixIntegerGap f g

private theorem not_equidistributed_of_six_gap {s : ℕ → ℝ}
    (h : ∀ n : ℕ, Int.fract (s n) ∉ Set.Icc (38742000/100000000) (38754000/100000000)) :
    ¬ IsEquidistributedModuloOne s := by
  intro he
  have hlim := he (38742000/100000000) (38754000/100000000) (by norm_num)
    (Set.Icc_subset_Icc (by norm_num) (by norm_num))
  have hzero : (fun n : ℕ => (((range n).filter fun j => Int.fract (s j) ∈
      Set.Icc (38742000/100000000) (38754000/100000000)).card : ℝ) / (n : ℝ)) = fun _ => 0 := by
    funext n
    simp [h]
  rw [hzero] at hlim
  have heq := tendsto_nhds_unique hlim (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  norm_num at heq

/-- At the coefficient six, an exact finite digit certificate gives a common gap. -/
private theorem six_case :
    (∃ β : ℝ, 6 < β ∧ β < 7 ∧ β ^ 3 = 6 * β ^ 2 + 1 ∧
      (minpoly ℚ β).natDegree = 3 ∧ IsPisot β) ∧
    ∀ α : ℝ, 2 < α → α ^ 3 = 6 * α ^ 2 + 1 →
      ∀ ξ ∈ pisotCantorSet α,
        (∀ n : ℕ, Int.fract (ξ * α ^ n) ∉ Set.Icc (38742000/100000000) (38754000/100000000)) ∧
        ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * α ^ (n + 1)) := by
  constructor
  · obtain ⟨α, hlo, hhi, hroot⟩ := cubic_exists 6 (by decide)
    norm_num at hlo hhi
    have hmin : cubicPolynomial ℚ 6 = minpoly ℚ α := by
      apply minpoly.eq_of_irreducible_of_monic (cubic_irreducible 6 (by decide)) _ (cubic_monic ℚ 6)
      rw [cubic_aeval]
      linarith only [hroot]
    have hdeg : (minpoly ℚ α).natDegree = 3 := by rw [← hmin, cubic_degree]
    exact ⟨α, hlo, hhi, by exact_mod_cast hroot, hdeg, cubic_isPisot (by linarith) hroot⟩
  · intro α ha he ξ hξ
    have h := cubic_six_gap ha he hξ
    exact ⟨h, not_equidistributed_of_six_gap (fun n => h (n + 1))⟩

private theorem integer_case (b : ℤ) (hb : 2 < (b : ℝ)) :
    ∀ ξ ∈ pisotCantorSet (b : ℝ),
      ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * (b : ℝ) ^ (n + 1)) := by
  have hi : (2 : ℤ) < b := by exact_mod_cast hb
  have hr : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show (3 : ℤ) ≤ b by omega)
  have hinv : (b : ℝ)⁻¹ ≤ 1 / 3 := by
    rw [← one_div (b : ℝ)]
    exact one_div_le_one_div_of_le (by norm_num) hr
  have hgap := uniform_gap_of_prefix_bound (by linarith only [hr] : (1 : ℝ) < (b : ℝ))
    (fun n => (b - 1) * b ^ n) 0 (by
      intro n
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_pow,
        sub_self, abs_zero, sum_const_zero, le_rfl]) (by linarith only [hinv])
  intro ξ hξ
  exact not_equidistributed_of_middle_gap (fun n => hgap ξ hξ (n + 1))

private theorem large_case {m : ℕ} (hm : 100 ≤ m) :
    (∃ β : ℝ, (m : ℝ) < β ∧ β < (m : ℝ) + 1 ∧ β ^ 3 = (m : ℝ) * β ^ 2 + 1 ∧
      (minpoly ℚ β).natDegree = 3 ∧ IsPisot β) ∧
    ∀ a : ℝ, 2 < a → a ^ 3 = (m : ℝ) * a ^ 2 + 1 →
      ∀ ξ ∈ pisotCantorSet a,
        (∀ n : ℕ, Int.fract (ξ * a ^ n) ∉ Set.Icc (2 / 5) (3 / 5)) ∧
        ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * a ^ (n + 1)) := by
  obtain ⟨β, hlo, hhi, hroot, hdeg, hPisot, _⟩ := large_family_exists m hm
  refine ⟨⟨β, hlo, hhi, hroot, hdeg, hPisot⟩, ?_⟩
  intro a ha hc ξ hξ
  have hm_lt : (m : ℝ) < a := by
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_right h (sq_nonneg a)
    have heq : a * a ^ 2 = a ^ 3 := by ring
    linarith only [hc, heq, hmul]
  have hm_real : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hgap := cubic_gap (hm_real.trans hm_lt.le) hc ξ hξ
  exact ⟨hgap, not_equidistributed_of_middle_gap (fun n => hgap (n + 1))⟩

/-- The other coefficients in the bounded part of the cubic trinomial family. -/
def H1 : Prop :=
  ∀ (m : ℕ) (α : ℝ), 2 ≤ m → m < 100 → m ≠ 6 → m ≠ 7 →
    IsPisot α → 2 < α → α ^ 3 = (m : ℝ) * α ^ 2 + 1 →
    ∀ ξ ∈ pisotCantorSet α, ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * α ^ (n + 1))

/-- Noninteger bases of degree at most three outside the cubic trinomial family. -/
def H2 : Prop :=
  ∀ α : ℝ, IsPisot α → 2 < α → (minpoly ℚ α).natDegree ≤ 3 →
    (¬ ∃ b : ℤ, α = (b : ℝ)) → (¬ ∃ m : ℕ, α ^ 3 = (m : ℝ) * α ^ 2 + 1) →
    ∀ ξ ∈ pisotCantorSet α, ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * α ^ (n + 1))

/-- The degree-four-and-higher range. -/
def H3 : Prop :=
  ∀ α : ℝ, IsPisot α → 2 < α → 4 ≤ (minpoly ℚ α).natDegree →
    ∀ ξ ∈ pisotCantorSet α, ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * α ^ (n + 1))

theorem main : H1 → H2 → H3 → type_of% @Bugeaud61.problem_10_61 := by
  intro h1 h2 h3 α hPisot hα
  by_cases hint : ∃ b : ℤ, α = (b : ℝ)
  · obtain ⟨b, rfl⟩ := hint
    exact integer_case b hα
  by_cases hpoly : ∃ m : ℕ, α ^ 3 = (m : ℝ) * α ^ 2 + 1
  · obtain ⟨m, hm⟩ := hpoly
    by_cases h6 : m = 6
    · subst m
      exact fun ξ hξ => (six_case.2 α hα (by simpa using hm) ξ hξ).2
    by_cases h7 : m = 7
    · subst m
      exact fun ξ hξ => (seven_case.2 α hα (by simpa using hm) ξ hξ).2
    by_cases hlarge : 100 ≤ m
    · exact fun ξ hξ => ((large_case hlarge).2 α hα hm ξ hξ).2
    have hm2 : 2 ≤ m := by
      by_contra! hsmall
      have hm1 : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
      have hsq : (4 : ℝ) < α ^ 2 := by
        nlinarith only [hα, sq_nonneg (α - 2)]
      have hmul : (m : ℝ) * α ^ 2 ≤ α ^ 2 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hm1 (sq_nonneg α)
      have htwice : 2 * α ^ 2 < α ^ 3 := by
        rw [← show α * α ^ 2 = α ^ 3 by ring]
        exact mul_lt_mul_of_pos_right hα (by positivity)
      linarith only [hm, hmul, htwice, hsq]
    exact h1 m α hm2 (by omega) h6 h7 hPisot hα hm
  by_cases hdegree : (minpoly ℚ α).natDegree ≤ 3
  · exact h2 α hPisot hα hdegree hint hpoly
  · exact h3 α hPisot hα (by omega)

end OMA.R_Bugeaud61_problem_10_61_R1
