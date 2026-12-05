import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1

/-
Ported from: Zhihong Li, Unimodality of Generalized Glasby-Paseman Sequences:
A Lean-Verified Proof of Byun-Poznanovic Conjecture 1.1(a), version 1.0.0 (2026-11-04),
Zenodo record 24098383, https://doi.org/10.5281/zenodo.24098383
Author of the Lean source: Zhihong Li (Hainan University).
The original Lean source is licensed under the Apache License, Version 2.0, and is used
here under that licence (http://www.apache.org/licenses/LICENSE-2.0).
Changes: the 20 modules of lean/OpenMath were concatenated in import order, each wrapped in
its own section; import lines, comments and #print commands were removed; references to
Finset.antidiagonal and Finset.mem_antidiagonal were renamed to their HasAntidiagonal
forms and three convert steps were adjusted for the pinned Lean and Mathlib versions;
the final theorem OMA.solution below restates byun_poznanovic_conjecture_a for the step H1
of arxiv-2604.14639.R1.H3.R2.H2.R1 (natural a, every l >= 1); the body is the same port as
proofs/arxiv-2604.14639.R1.H1.lean.
-/

section

namespace OpenMath.Glasby

def term (m l : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
  ((m.choose i : ℝ) * a ^ i) ^ l

def numerator (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (r + 1), term m l a i

def denominator (l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  numerator r l a r

noncomputable def ratio (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  numerator m l a r / denominator l a r

def UnimodalThrough (f : ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ j : ℕ, j ≤ m ∧
    (∀ r : ℕ, r < j → f r ≤ f (r + 1)) ∧
    (∀ r : ℕ, j ≤ r → r < m → f (r + 1) ≤ f r)

def ConjectureA : Prop :=
  ∀ m l : ℕ, 1 ≤ m → 1 ≤ l → ∀ a : ℝ, 0 < a →
    UnimodalThrough (ratio m l a) m

theorem term_nonneg (m l : ℕ) (a : ℝ) (ha : 0 ≤ a) (i : ℕ) :
    0 ≤ term m l a i := by
  unfold term
  positivity

theorem term_zero (m l : ℕ) (a : ℝ) : term m l a 0 = 1 := by
  simp [term]

theorem numerator_ge_one (m l : ℕ) (a : ℝ) (ha : 0 ≤ a) (r : ℕ) :
    1 ≤ numerator m l a r := by
  have h := Finset.single_le_sum (fun i _ => term_nonneg m l a ha i)
    (by simp : 0 ∈ Finset.range (r + 1))
  simpa only [numerator, term_zero] using h

theorem denominator_pos (l : ℕ) (a : ℝ) (ha : 0 ≤ a) (r : ℕ) :
    0 < denominator l a r :=
  lt_of_lt_of_le (by norm_num) (numerator_ge_one r l a ha r)

end OpenMath.Glasby

end

section

open scoped BigOperators Polynomial

namespace OpenMath.Glasby

noncomputable def turanPoly (l n : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i ((n.choose i : ℝ) ^ l)

end OpenMath.Glasby

end

section

namespace OpenMath.Glasby

theorem term_pos_of_le (m l : ℕ) (a : ℝ) (ha : 0 < a) {i : ℕ} (hi : i ≤ m) :
    0 < term m l a i := by
  have hc : 0 < (m.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  unfold term
  positivity

theorem numerator_succ (m l : ℕ) (a : ℝ) (r : ℕ) :
    numerator m l a (r + 1) = numerator m l a r + term m l a (r + 1) := by
  unfold numerator
  exact Finset.sum_range_succ _ _

theorem denominator_one (a : ℝ) (r : ℕ) :
    denominator 1 a r = (1 + a) ^ r := by
  simpa [denominator, numerator, term, add_comm, mul_comm] using
    (add_pow a 1 r).symm

end OpenMath.Glasby

end

section

namespace OpenMath.GlasbyA

open scoped BigOperators

def highPairA (r i j : ℕ) : ℝ :=
  ((r + 1).choose i : ℝ) * (r - 1).choose j

def highPairB (r i j : ℕ) : ℝ :=
  (r.choose i : ℝ) * r.choose j

def highPairC (r i j : ℕ) : ℝ :=
  (r.choose i : ℝ) * (r - 1).choose j

def binomialConvolutionAt (u v k i : ℕ) : ℝ :=
  if i ≤ k then (u.choose i : ℝ) * v.choose (k - i) else 0

def highA (r k i : ℕ) : ℝ := binomialConvolutionAt (r + 1) (r - 1) k i
def highB (r k i : ℕ) : ℝ := binomialConvolutionAt r r k i
theorem highPairA_nonneg (r i j : ℕ) : 0 ≤ highPairA r i j := by
  unfold highPairA
  positivity

theorem highPairB_nonneg (r i j : ℕ) : 0 ≤ highPairB r i j := by
  unfold highPairB
  positivity

theorem highPairC_nonneg (r i j : ℕ) : 0 ≤ highPairC r i j := by
  unfold highPairC
  positivity

theorem binomialConvolutionAt_nonneg (u v k i : ℕ) :
    0 ≤ binomialConvolutionAt u v k i := by
  unfold binomialConvolutionAt
  split_ifs <;> positivity

theorem high_choose_down (r j : ℕ) (hr : 1 ≤ r) :
    (r : ℝ) * ((r - 1).choose j : ℝ) =
      ((r : ℝ) - j) * (r.choose j : ℝ) := by
  by_cases hj : j ≤ r
  · have hnat : (r - 1).choose j * r = r.choose j * (r - j) := by
      simpa only [Nat.sub_add_cancel hr] using Nat.choose_mul_succ_eq (r - 1) j
    have hreal : ((r - 1).choose j : ℝ) * (r : ℝ) =
        (r.choose j : ℝ) * ((r : ℝ) - j) := by exact_mod_cast hnat
    nlinarith only [hreal]
  · have hjr : r < j := Nat.lt_of_not_ge hj
    have hprev : r - 1 < j := (Nat.sub_le r 1).trans_lt hjr
    simp [Nat.choose_eq_zero_of_lt hjr, Nat.choose_eq_zero_of_lt hprev]

theorem highPairC_reflected_difference (r i j : ℕ) (hr : 1 ≤ r) :
    (r : ℝ) * (highPairC r i j - highPairC r j i) =
      ((i : ℝ) - j) * highPairB r i j := by
  unfold highPairC highPairB
  calc
    _ = (r.choose i : ℝ) * ((r : ℝ) * ((r - 1).choose j : ℝ)) -
        (r.choose j : ℝ) * ((r : ℝ) * ((r - 1).choose i : ℝ)) := by ring
    _ = _ := by rw [high_choose_down r j hr, high_choose_down r i hr]; ring

theorem highPairC_reflected_order (r i j : ℕ) (hr : 1 ≤ r) (hij : i ≤ j) :
    highPairC r i j ≤ highPairC r j i := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hd := highPairC_reflected_difference r i j hr
  have hnonpos := mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hij') (highPairB_nonneg r i j)
  apply (mul_le_mul_iff_right₀ hr0).mp
  nlinarith only [hd, hnonpos]

theorem highPairC_reflected_power_nonneg (r i j p : ℕ) (hr : 1 ≤ r) :
    0 ≤ ((i : ℝ) - j) * (highPairC r i j ^ p - highPairC r j i ^ p) := by
  by_cases hij : i ≤ j
  · have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have hp := pow_le_pow_left₀ (highPairC_nonneg r i j)
      (highPairC_reflected_order r i j hr hij) p
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hij') (sub_nonpos.mpr hp)
  · have hji : j ≤ i := (Nat.lt_of_not_ge hij).le
    have hji' : (j : ℝ) ≤ i := by exact_mod_cast hji
    have hp := pow_le_pow_left₀ (highPairC_nonneg r j i)
      (highPairC_reflected_order r j i hr hji) p
    exact mul_nonneg (sub_nonneg.mpr hji') (sub_nonneg.mpr hp)

theorem highPairC_weighted_mean (r k p : ℕ) (hr : 1 ≤ r) :
    (k : ℝ) / 2 * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) ≤
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, (q.1 : ℝ) * highPairC r q.1 q.2 ^ p := by
  have hswap :
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
        ((q.1 : ℝ) - q.2) * highPairC r q.2 q.1 ^ p) =
      -(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
        ((q.1 : ℝ) - q.2) * highPairC r q.1 q.2 ^ p) := by
    calc
      _ = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
          ((q.2 : ℝ) - q.1) * highPairC r q.1 q.2 ^ p := by
        simpa only [Prod.fst_swap, Prod.snd_swap] using
          (Finset.Nat.sum_antidiagonal_swap (n := k)
            (f := fun q => ((q.2 : ℝ) - q.1) * highPairC r q.1 q.2 ^ p))
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro q hq
        ring
  have hnonneg : 0 ≤ ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
      ((q.1 : ℝ) - q.2) * (highPairC r q.1 q.2 ^ p - highPairC r q.2 q.1 ^ p) := by
    exact Finset.sum_nonneg (fun q _ => highPairC_reflected_power_nonneg r q.1 q.2 p hr)
  simp_rw [mul_sub] at hnonneg
  rw [Finset.sum_sub_distrib, hswap] at hnonneg
  have hcenter : 0 ≤ ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
      ((q.1 : ℝ) - q.2) * highPairC r q.1 q.2 ^ p := by linarith
  have htotal : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
      ((q.1 : ℝ) - q.2) * highPairC r q.1 q.2 ^ p) =
      2 * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, (q.1 : ℝ) * highPairC r q.1 q.2 ^ p) -
        (k : ℝ) * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    have hq' : (q.1 : ℝ) + q.2 = k := by exact_mod_cast Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    rw [← hq']
    ring
  rw [htotal] at hcenter
  linarith

private theorem high_sum_range_eq_of_support (f : ℕ → ℝ) (n m : ℕ)
    (hn : ∀ i : ℕ, n ≤ i → f i = 0) (hm : ∀ i : ℕ, m ≤ i → f i = 0) :
    (∑ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range m, f i := by
  rcases le_total n m with hnm | hmn
  · apply Finset.sum_subset (Finset.range_mono hnm)
    intro i hi hin
    exact hn i (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hin))
  · symm
    apply Finset.sum_subset (Finset.range_mono hmn)
    intro i hi hin
    exact hm i (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hin))

theorem binomialConvolution_power_sum (u v k p : ℕ) (hp : 1 ≤ p) :
    (∑ i ∈ Finset.range (u + 1), binomialConvolutionAt u v k i ^ p) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, ((u.choose q.1 : ℝ) * v.choose q.2) ^ p := by
  have hp0 : p ≠ 0 := by omega
  have hcut : (∑ i ∈ Finset.range (u + 1), binomialConvolutionAt u v k i ^ p) =
      ∑ i ∈ Finset.range (k + 1), binomialConvolutionAt u v k i ^ p := by
    apply high_sum_range_eq_of_support
    · intro i hi
      unfold binomialConvolutionAt
      split_ifs
      · simp [Nat.choose_eq_zero_of_lt (by omega : u < i), hp0]
      · simp [hp0]
    · intro i hi
      simp [binomialConvolutionAt, show ¬i ≤ k by omega, hp0]
  rw [hcut, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp [binomialConvolutionAt, show i ≤ k from Nat.le_of_lt_succ (Finset.mem_range.mp hi)]

theorem highA_power_sum (r k p : ℕ) (hp : 1 ≤ p) :
    (∑ i ∈ Finset.range (r + 2), highA r k i ^ p) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p := by
  simpa only [highA, highPairA, Nat.add_assoc] using
    binomialConvolution_power_sum (r + 1) (r - 1) k p hp

theorem highB_power_sum (r k p : ℕ) (hp : 1 ≤ p) :
    (∑ i ∈ Finset.range (r + 1), highB r k i ^ p) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p :=
  binomialConvolution_power_sum r r k p hp

end OpenMath.GlasbyA

end

section

noncomputable section

namespace OpenMath.GlasbyA

open OpenMath.Glasby

def strongIncrementP (r l : ℕ) (a : ℝ) : ℝ :=
  ((r : ℝ) + 1) ^ l * (denominator l a (r + 1) - denominator l a r) *
      denominator l a (r - 1) -
    (r : ℝ) ^ l * (denominator l a r - denominator l a (r - 1)) * denominator l a r

end OpenMath.GlasbyA

end

end

section

noncomputable section

namespace OpenMath.GlasbyA

open OpenMath.Glasby
open scoped BigOperators Polynomial

theorem actual_turanPoly_coeff (l n k : ℕ) (hl : 1 ≤ l) :
    (turanPoly l n).coeff k = (n.choose k : ℝ)^l := by
  classical
  by_cases hk : k < n+1
  · simp [turanPoly, Polynomial.coeff_monomial, hk]
  · have hnk : n < k := by omega
    simp [turanPoly, Polynomial.coeff_monomial, hk, Nat.choose_eq_zero_of_lt hnk,
      zero_pow (show l ≠ 0 by omega)]

theorem actual_turanPoly_degree (l n : ℕ) (hl : 1 ≤ l) :
    (turanPoly l n).natDegree ≤ n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [actual_turanPoly_coeff l n k hl, Nat.choose_eq_zero_of_lt hk]
  simp [zero_pow (show l ≠ 0 by omega)]

theorem actual_turanPoly_eval (l n : ℕ) (a : ℝ) :
    (turanPoly l n).eval (a^l) = denominator l a n := by
  simp only [turanPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    denominator, numerator, term, mul_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_mul, ← pow_mul, Nat.mul_comm l i]

def strongIncrementPolynomial (r l : ℕ) : ℝ[X] :=
  Polynomial.C (((r:ℝ)+1)^l) * (turanPoly l (r+1) * turanPoly l (r-1)) -
    Polynomial.C ((r:ℝ)^l) * (turanPoly l r * turanPoly l r) -
    Polynomial.C (((r:ℝ)+1)^l-(r:ℝ)^l) * (turanPoly l r * turanPoly l (r-1))

theorem strongIncrementPolynomial_coeff (r l k : ℕ) (hl : 1 ≤ l) :
    (strongIncrementPolynomial r l).coeff k =
      ((r:ℝ)+1)^l * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ l) -
      (r:ℝ)^l * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ l) -
      (((r:ℝ)+1)^l-(r:ℝ)^l) * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ l) := by
  simp only [strongIncrementPolynomial, Polynomial.coeff_sub]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  simp only [Polynomial.coeff_mul, actual_turanPoly_coeff _ _ _ hl,
    highPairA, highPairB, highPairC, mul_pow]

theorem strongIncrementPolynomial_degree (r l : ℕ) (hr : 1 ≤ r) (hl : 1 ≤ l) :
    (strongIncrementPolynomial r l).natDegree ≤ 2*r := by
  have h1 := actual_turanPoly_degree l (r+1) hl
  have h2 := actual_turanPoly_degree l (r-1) hl
  have h3 := actual_turanPoly_degree l r hl
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_C_mul_le _ _).trans
      apply Polynomial.natDegree_mul_le.trans
      omega
    · apply (Polynomial.natDegree_C_mul_le _ _).trans
      apply Polynomial.natDegree_mul_le.trans
      omega
  · apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply Polynomial.natDegree_mul_le.trans
    omega

theorem strongIncrementPolynomial_eval (r l : ℕ) (a : ℝ) :
    (strongIncrementPolynomial r l).eval (a^l) = strongIncrementP r l a := by
  simp only [strongIncrementPolynomial, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, actual_turanPoly_eval, strongIncrementP]
  ring

theorem strongIncrementP_one_nonneg (r : ℕ) (hr : 1 ≤ r) (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ strongIncrementP r 1 a := by
  have hprev : denominator 1 a r = (1+a) * denominator 1 a (r-1) := by
    simp only [denominator_one]
    rw [← pow_succ', Nat.sub_add_cancel hr]
  have hnext : denominator 1 a (r+1) = (1+a) * denominator 1 a r := by
    simp only [denominator_one, pow_succ']
  have hid : strongIncrementP r 1 a = a * denominator 1 a r * denominator 1 a (r-1) := by
    unfold strongIncrementP
    simp only [pow_one]
    rw [hnext, hprev]
    ring
  rw [hid]
  exact mul_nonneg (mul_nonneg ha (denominator_pos 1 a ha r).le)
    (denominator_pos 1 a ha (r-1)).le

end OpenMath.GlasbyA

end

end

section

namespace OpenMath.GlasbyA

private theorem young_one_core (k : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x ^ (k + 1) + (k : ℝ) * y ^ (k + 1) -
      ((k : ℝ) + 1) * x * y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 0 ≤ x * (x ^ (k + 1) + (k : ℝ) * y ^ (k + 1) -
        ((k : ℝ) + 1) * x * y ^ k) +
        ((k : ℝ) + 1) * (x - y) ^ 2 * y ^ k := by positivity
    convert h using 1
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring

theorem pow_tangent_one (p : ℕ) (hp : 1 ≤ p) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (p : ℝ) * y ^ (p - 1) * (x - y) ≤ x ^ p - y ^ p := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 1 := ⟨p - 1, by omega⟩
  have h := young_one_core k x y hx hy
  simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_one, pow_add] at *
  nlinarith only [h]

private theorem young_square_core (k : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ 2 * x ^ (k + 2) + (k : ℝ) * y ^ (k + 2) -
      ((k : ℝ) + 2) * x ^ 2 * y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 0 ≤ x * (2 * x ^ (k + 2) + (k : ℝ) * y ^ (k + 2) -
        ((k : ℝ) + 2) * x ^ 2 * y ^ k) +
        (x - y) ^ 2 * y ^ k * (((k : ℝ) + 2) * x + ((k : ℝ) + 1) * y) := by positivity
    convert h using 1
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring

theorem pow_tangent_square (p : ℕ) (hp : 2 ≤ p) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (p : ℝ) * y ^ (p - 2) * (x ^ 2 - y ^ 2) ≤ 2 * (x ^ p - y ^ p) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 2 := ⟨p - 2, by omega⟩
  have h := young_square_core k x y hx hy
  simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_ofNat, pow_add] at *
  nlinarith only [h]

private theorem young_fourth_core (k : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ 4 * x ^ (k + 4) + (k : ℝ) * y ^ (k + 4) -
      ((k : ℝ) + 4) * x ^ 4 * y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 0 ≤ x * (4 * x ^ (k + 4) + (k : ℝ) * y ^ (k + 4) -
        ((k : ℝ) + 4) * x ^ 4 * y ^ k) +
        (x - y) ^ 2 * y ^ k *
          (((k : ℝ) + 4) * x ^ 3 + ((k : ℝ) + 3) * x ^ 2 * y +
            ((k : ℝ) + 2) * x * y ^ 2 + ((k : ℝ) + 1) * y ^ 3) := by positivity
    convert h using 1
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring

theorem pow_tangent_fourth (p : ℕ) (hp : 4 ≤ p) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (p : ℝ) * y ^ (p - 4) * (x ^ 4 - y ^ 4) ≤ 4 * (x ^ p - y ^ p) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 4 := ⟨p - 4, by omega⟩
  have h := young_fourth_core k x y hx hy
  simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_ofNat, pow_add] at *
  nlinarith only [h]

theorem four_power_sum_le_of_sq_prefix (p : ℕ) (hp : 2 ≤ p)
    (x1 x2 x3 x4 y1 y2 y3 y4 : ℝ)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4)
    (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3) (hy4 : 0 ≤ y4)
    (hy12 : y2 ≤ y1) (hy23 : y3 ≤ y2) (hy34 : y4 ≤ y3)
    (h1 : y1 ^ 2 ≤ x1 ^ 2)
    (h2 : y1 ^ 2 + y2 ^ 2 ≤ x1 ^ 2 + x2 ^ 2)
    (h3 : y1 ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ x1 ^ 2 + x2 ^ 2 + x3 ^ 2)
    (h4 : y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2 ≤
      x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) :
    y1 ^ p + y2 ^ p + y3 ^ p + y4 ^ p ≤ x1 ^ p + x2 ^ p + x3 ^ p + x4 ^ p := by
  let w1 := (p : ℝ) * y1 ^ (p - 2)
  let w2 := (p : ℝ) * y2 ^ (p - 2)
  let w3 := (p : ℝ) * y3 ^ (p - 2)
  let w4 := (p : ℝ) * y4 ^ (p - 2)
  have hw12 : 0 ≤ w1 - w2 := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy2 hy12 _) (Nat.cast_nonneg p))
  have hw23 : 0 ≤ w2 - w3 := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy3 hy23 _) (Nat.cast_nonneg p))
  have hw34 : 0 ≤ w3 - w4 := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy4 hy34 _) (Nat.cast_nonneg p))
  have hw4 : 0 ≤ w4 := by dsimp [w4]; positivity
  have hs : 0 ≤ w1 * (x1 ^ 2 - y1 ^ 2) + w2 * (x2 ^ 2 - y2 ^ 2) +
      w3 * (x3 ^ 2 - y3 ^ 2) + w4 * (x4 ^ 2 - y4 ^ 2) := by
    have hpos := add_nonneg
      (add_nonneg
        (add_nonneg (mul_nonneg hw12 (sub_nonneg.mpr h1))
          (mul_nonneg hw23 (sub_nonneg.mpr h2)))
        (mul_nonneg hw34 (sub_nonneg.mpr h3)))
      (mul_nonneg hw4 (sub_nonneg.mpr h4))
    convert hpos using 1 <;> first | ring | rfl
    skip
  dsimp [w1, w2, w3, w4] at hs
  have ht1 := pow_tangent_square p hp x1 y1 hx1 hy1
  have ht2 := pow_tangent_square p hp x2 y2 hx2 hy2
  have ht3 := pow_tangent_square p hp x3 y3 hx3 hy3
  have ht4 := pow_tangent_square p hp x4 y4 hx4 hy4
  linarith

theorem three_weighted_power_le_of_fourth_prefix (p : ℕ) (hp : 4 ≤ p)
    (a b c x1 x2 x3 y1 y2 y3 : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3)
    (hy12 : y2 ≤ y1) (hy23 : y3 ≤ y2)
    (h1 : 0 ≤ a * (x1 ^ 4 - y1 ^ 4))
    (h2 : 0 ≤ a * (x1 ^ 4 - y1 ^ 4) + b * (x2 ^ 4 - y2 ^ 4))
    (h3 : 0 ≤ a * (x1 ^ 4 - y1 ^ 4) + b * (x2 ^ 4 - y2 ^ 4) + c * (x3 ^ 4 - y3 ^ 4)) :
    a * y1 ^ p + b * y2 ^ p + c * y3 ^ p ≤
      a * x1 ^ p + b * x2 ^ p + c * x3 ^ p := by
  let w1 := (p : ℝ) * y1 ^ (p - 4)
  let w2 := (p : ℝ) * y2 ^ (p - 4)
  let w3 := (p : ℝ) * y3 ^ (p - 4)
  have hw12 : 0 ≤ w1 - w2 := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy2 hy12 _) (Nat.cast_nonneg p))
  have hw23 : 0 ≤ w2 - w3 := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy3 hy23 _) (Nat.cast_nonneg p))
  have hw3 : 0 ≤ w3 := by dsimp [w3]; positivity
  have hs : 0 ≤ w1 * (a * (x1 ^ 4 - y1 ^ 4)) + w2 * (b * (x2 ^ 4 - y2 ^ 4)) +
      w3 * (c * (x3 ^ 4 - y3 ^ 4)) := by
    have hpos := add_nonneg (add_nonneg (mul_nonneg hw12 h1) (mul_nonneg hw23 h2))
      (mul_nonneg hw3 h3)
    convert hpos using 1 <;> first | ring | rfl
    skip
  dsimp [w1, w2, w3] at hs
  have ht1 := mul_le_mul_of_nonneg_left (pow_tangent_fourth p hp x1 y1 hx1 hy1) ha
  have ht2 := mul_le_mul_of_nonneg_left (pow_tangent_fourth p hp x2 y2 hx2 hy2) hb
  have ht3 := mul_le_mul_of_nonneg_left (pow_tangent_fourth p hp x3 y3 hx3 hy3) hc
  nlinarith only [hs, ht1, ht2, ht3]

end OpenMath.GlasbyA

end

section

noncomputable section

namespace OpenMath.GlasbyA

def ringHigh (r u v : ℝ) : ℝ := (r + 1) ^ 2 * u / (r * (v + 1))

def ringLow (r u v : ℝ) : ℝ := (r + 1) ^ 2 * v / (r * (u + 1))

def pairRatio (u v : ℝ) : ℝ := u ^ 2 / (v + 1) ^ 2 + v ^ 2 / (u + 1) ^ 2

theorem pairRatio_imbalance_lower (r w t : ℝ) (hr : 1 ≤ r)
    (hw : r / 2 ≤ w) (hwr : w ≤ r) (ht : 0 ≤ t) (htr : t ≤ r - w) :
    2 * (2 * r + 1) * t ^ 2 ≤
      (r + 1) ^ 4 * (pairRatio (w + t) (w - t) - 2 * w ^ 2 / (w + 1) ^ 2) := by
  have hr0 : 0 ≤ r := by linarith
  have hw0 : 0 ≤ w := by linarith
  have htw : t ≤ w := by linarith
  let a : ℝ := w + 1
  let C : ℝ := 2 * w + 1
  let D : ℝ := a ^ 2 * (a ^ 2 - t ^ 2) ^ 2
  let N : ℝ := 2 * C * t ^ 2 * (a ^ 2 * (4 * w + 1) + t ^ 2)
  have ha : 0 < a := by dsimp [a]; linarith
  have hma : 0 < w - t + 1 := by linarith
  have hpa : 0 < w + t + 1 := by linarith
  have hat : 0 < a ^ 2 - t ^ 2 := by dsimp [a]; nlinarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hDfactor : D = (w + 1) ^ 2 * (w - t + 1) ^ 2 * (w + t + 1) ^ 2 := by
    dsimp [D, a]
    ring
  have hid :
      pairRatio (w + t) (w - t) - 2 * w ^ 2 / (w + 1) ^ 2 = N / D := by
    rw [hDfactor]
    dsimp [pairRatio, N, a, C]
    field_simp [ne_of_gt (show 0 < w + 1 by linarith), ne_of_gt hma, ne_of_gt hpa]
    ring
  have hsq : (a ^ 2 - t ^ 2) ^ 2 ≤ a ^ 4 := by
    have h := pow_le_pow_left₀ hat.le
      (show a ^ 2 - t ^ 2 ≤ a ^ 2 by nlinarith [sq_nonneg t]) 2
    nlinarith only [h]
  have haA : a ≤ r + 1 := by dsimp [a]; linarith
  have hp4 : a ^ 4 ≤ (r + 1) ^ 4 := pow_le_pow_left₀ ha.le haA 4
  have hDbound : D ≤ (r + 1) ^ 4 * a ^ 2 := by
    calc
      D ≤ a ^ 2 * a ^ 4 := mul_le_mul_of_nonneg_left hsq (sq_nonneg a)
      _ ≤ a ^ 2 * (r + 1) ^ 4 := mul_le_mul_of_nonneg_left hp4 (sq_nonneg a)
      _ = _ := by ring
  have hcoef : 2 * r + 1 ≤ C * (4 * w + 1) := by
    dsimp [C]
    nlinarith
  have hm : (2 * r + 1) * D ≤
      (C * (4 * w + 1)) * ((r + 1) ^ 4 * a ^ 2) :=
    mul_le_mul hcoef hDbound hD.le (by dsimp [C]; positivity)
  have hND : 2 * (2 * r + 1) * t ^ 2 * D ≤ (r + 1) ^ 4 * N := by
    calc
      _ = (2 * t ^ 2) * ((2 * r + 1) * D) := by ring
      _ ≤ (2 * t ^ 2) *
          ((C * (4 * w + 1)) * ((r + 1) ^ 4 * a ^ 2)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (r + 1) ^ 4 * (2 * C * t ^ 2 * (a ^ 2 * (4 * w + 1))) := by ring
      _ ≤ (r + 1) ^ 4 * N := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (sq_nonneg t)) (by dsimp [C]; positivity)
  rw [hid, ← mul_div_assoc]
  exact (le_div_iff₀ hD).2 hND

theorem balanced_low_polynomial_nonneg (r w : ℝ) (hr : 1 ≤ r)
    (hw : 2 * r / 3 ≤ w) (hwr : w ≤ r) :
    0 ≤ (r + 1) ^ 4 * w ^ 2 - r ^ 4 * (w + 1) ^ 2 -
      (2 * r + 1) * w ^ 2 * (w + 1) ^ 2 := by
  let z : ℝ := w - 2 * r / 3
  let G : ℝ := (2 * r + 1) * w ^ 3 + (2 * r ^ 2 + 5 * r + 2) * w ^ 2 -
    (2 * r ^ 3 + r ^ 2) * w - r ^ 3
  have hr0 : 0 ≤ r := by linarith
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have hGid : G =
      (2 * r + 1) * z ^ 3 + (6 * r ^ 2 + 7 * r + 2) * z ^ 2 +
      (10 * r ^ 3 / 3 + 7 * r ^ 2 + 8 * r / 3) * z +
      4 * r ^ 4 / 27 + 23 * r ^ 3 / 27 + 8 * r ^ 2 / 9 := by
    dsimp [G, z]
    ring
  have hG : 0 ≤ G := by rw [hGid]; positivity
  have h := mul_nonneg (sub_nonneg.mpr hwr) hG
  convert h using 1 <;> first | (dsimp only [G]; ring) | ring | rfl
  skip
  skip

theorem low_ring_total_sq (r u v : ℝ) (hr : 1 ≤ r)
    (hv : 0 ≤ v) (hvu : v ≤ u) (hur : u ≤ r) (hlo : 4 * r / 3 ≤ u + v) :
    2 * r ^ 2 + ((r + 1) * u / r) ^ 2 + ((r + 1) * v / r) ^ 2 ≤
      ringHigh r u v ^ 2 + ringLow r u v ^ 2 + u ^ 2 + v ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 ≤ u := le_trans hv hvu
  let w : ℝ := (u + v) / 2
  let t : ℝ := (u - v) / 2
  have hw : 2 * r / 3 ≤ w := by dsimp [w]; linarith
  have hwr : w ≤ r := by dsimp [w]; linarith
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have htr : t ≤ r - w := by dsimp [t, w]; linarith
  have he1 : w + t = u := by dsimp [w, t]; ring
  have he2 : w - t = v := by dsimp [w, t]; ring
  have hw0 : 0 < w + 1 := by linarith
  have hi := pairRatio_imbalance_lower r w t hr (by linarith) hwr ht htr
  rw [he1, he2] at hi
  have hb := balanced_low_polynomial_nonneg r w hr hw hwr
  have hb' : 0 ≤ (r + 1) ^ 4 * (2 * w ^ 2 / (w + 1) ^ 2) -
      2 * r ^ 4 - 2 * (2 * r + 1) * w ^ 2 := by
    have hid :
        (r + 1) ^ 4 * (2 * w ^ 2 / (w + 1) ^ 2) -
            2 * r ^ 4 - 2 * (2 * r + 1) * w ^ 2 =
          2 * ((r + 1) ^ 4 * w ^ 2 - r ^ 4 * (w + 1) ^ 2 -
            (2 * r + 1) * w ^ 2 * (w + 1) ^ 2) / (w + 1) ^ 2 := by
      field_simp [ne_of_gt hw0]
    rw [hid]
    exact div_nonneg (by positivity) (sq_nonneg _)
  have huv : u ^ 2 + v ^ 2 = 2 * w ^ 2 + 2 * t ^ 2 := by
    dsimp [w, t]
    ring
  have hF : 0 ≤ (r + 1) ^ 4 * pairRatio u v - 2 * r ^ 4 -
      (2 * r + 1) * (u ^ 2 + v ^ 2) := by
    rw [huv]
    nlinarith only [hi, hb']
  have hgap :
      (ringHigh r u v ^ 2 + ringLow r u v ^ 2 + u ^ 2 + v ^ 2 -
        (2 * r ^ 2 + ((r + 1) * u / r) ^ 2 + ((r + 1) * v / r) ^ 2)) * r ^ 2 =
      (r + 1) ^ 4 * pairRatio u v - 2 * r ^ 4 -
        (2 * r + 1) * (u ^ 2 + v ^ 2) := by
    dsimp [ringHigh, ringLow, pairRatio]
    field_simp [ne_of_gt hr0, ne_of_gt (show 0 < u + 1 by linarith),
      ne_of_gt (show 0 < v + 1 by linarith)]
    ring
  rw [← hgap] at hF
  have h := (mul_nonneg_iff_of_pos_right (sq_pos_of_pos hr0)).mp hF
  exact sub_nonneg.mp h

theorem low_ring_main_sum (r u v : ℝ) (hr : 1 ≤ r)
    (hv : 0 ≤ v) (hvu : v ≤ u) (_hur : u ≤ r) (hlo : r ≤ u + v) :
    2 * r ≤ ringHigh r u v + ringLow r u v := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 ≤ u := le_trans hv hvu
  have hu1 : 0 < u + 1 := by linarith
  have hv1 : 0 < v + 1 := by linarith
  have huv1 : 0 < u + v + 2 := by linarith
  have hrat : 2 * (u + v) / (u + v + 2) ≤ u / (v + 1) + v / (u + 1) := by
    apply (div_le_iff₀ huv1).2
    have hid : (u / (v + 1) + v / (u + 1)) * (u + v + 2) - 2 * (u + v) =
        (u - v) ^ 2 * (u + v + 1) / ((u + 1) * (v + 1)) := by
      field_simp [ne_of_gt hu1, ne_of_gt hv1]
      ring
    have hn : 0 ≤ (u - v) ^ 2 * (u + v + 1) / ((u + 1) * (v + 1)) := by positivity
    rw [← hid] at hn
    linarith
  have hscale : 2 * r ≤ ((r + 1) ^ 2 / r) * (2 * (u + v) / (u + v + 2)) := by
    rw [div_mul_div_comm]
    apply (le_div_iff₀ (mul_pos hr0 huv1)).2
    nlinarith [mul_nonneg (show 0 ≤ 2 * r + 1 by linarith) (sub_nonneg.mpr hlo)]
  calc
    2 * r ≤ ((r + 1) ^ 2 / r) * (2 * (u + v) / (u + v + 2)) := hscale
    _ ≤ ((r + 1) ^ 2 / r) * (u / (v + 1) + v / (u + 1)) :=
      mul_le_mul_of_nonneg_left hrat (by positivity)
    _ = ringHigh r u v + ringLow r u v := by
      dsimp [ringHigh, ringLow]
      field_simp [ne_of_gt hr0, ne_of_gt hu1, ne_of_gt hv1]

theorem low_ring_square_prefixes (r u v : ℝ) (hr : 1 ≤ r)
    (hv : 0 ≤ v) (hvu : v ≤ u) (hur : u ≤ r - 1) (hlo : 4 * r / 3 ≤ u + v) :
    r ^ 2 ≤ ringHigh r u v ^ 2 ∧
    r ^ 2 + r ^ 2 ≤ ringHigh r u v ^ 2 + ringLow r u v ^ 2 ∧
    r ^ 2 + r ^ 2 + ((r + 1) * u / r) ^ 2 ≤
      ringHigh r u v ^ 2 + ringLow r u v ^ 2 + u ^ 2 ∧
    r ^ 2 + r ^ 2 + ((r + 1) * u / r) ^ 2 + ((r + 1) * v / r) ^ 2 ≤
      ringHigh r u v ^ 2 + ringLow r u v ^ 2 + u ^ 2 + v ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 ≤ u := le_trans hv hvu
  have hsum := low_ring_main_sum r u v hr hv hvu (by linarith) (by linarith)
  have hXY : ringLow r u v ≤ ringHigh r u v := by
    dsimp [ringLow, ringHigh]
    apply (div_le_div_iff₀ (mul_pos hr0 (by linarith))
      (mul_pos hr0 (by linarith))).2
    have hbase : v * (v + 1) ≤ u * (u + 1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hvu) (show 0 ≤ u + v + 1 by linarith)]
    have hm := mul_le_mul_of_nonneg_left hbase
      (show 0 ≤ (r + 1) ^ 2 * r by positivity)
    convert hm using 1 <;> ring
  have hX : r ≤ ringHigh r u v := by linarith
  have h1 : r ^ 2 ≤ ringHigh r u v ^ 2 :=
    pow_le_pow_left₀ hr0.le hX 2
  have h2 : r ^ 2 + r ^ 2 ≤ ringHigh r u v ^ 2 + ringLow r u v ^ 2 := by
    have hsq := pow_le_pow_left₀ (show 0 ≤ 2 * r by linarith) hsum 2
    nlinarith [sq_nonneg (ringHigh r u v - ringLow r u v)]
  have htotal := low_ring_total_sq r u v hr hv hvu (by linarith) hlo
  have hsmall : v ^ 2 ≤ ((r + 1) * v / r) ^ 2 := by
    apply pow_le_pow_left₀ hv _ 2
    apply (le_div_iff₀ hr0).2
    nlinarith
  refine ⟨h1, h2, ?_, ?_⟩
  · nlinarith only [htotal, hsmall]
  · nlinarith only [htotal]

theorem low_ring_power_sum (p : ℕ) (hp : 2 ≤ p) (r u v : ℝ) (hr : 1 ≤ r)
    (hv : 0 ≤ v) (hvu : v ≤ u) (hur : u ≤ r - 1) (hlo : 4 * r / 3 ≤ u + v) :
    r ^ p + r ^ p + ((r + 1) * u / r) ^ p + ((r + 1) * v / r) ^ p ≤
      ringHigh r u v ^ p + ringLow r u v ^ p + u ^ p + v ^ p := by
  have hr0 : 0 < r := by linarith
  have hu0 : 0 ≤ u := le_trans hv hvu
  obtain ⟨h1, h2, h3, h4⟩ := low_ring_square_prefixes r u v hr hv hvu hur hlo
  apply four_power_sum_le_of_sq_prefix p hp
    (ringHigh r u v) (ringLow r u v) u v
    r r ((r + 1) * u / r) ((r + 1) * v / r)
    (by dsimp [ringHigh]; positivity) (by dsimp [ringLow]; positivity) hu0 hv
    hr0.le hr0.le (by positivity) (by positivity) le_rfl ?_ ?_ h1 h2 h3 h4
  · apply (div_le_iff₀ hr0).2
    nlinarith [mul_nonneg (show 0 ≤ r + 1 by linarith)
      (show 0 ≤ r - 1 - u by linarith)]
  · exact (div_le_div_iff_of_pos_right hr0).2
      (mul_le_mul_of_nonneg_left hvu (by linarith))

def boundaryRingHigh (r v : ℝ) : ℝ := (r + 1) ^ 2 / (v + 1)

def boundaryRingMid (r v : ℝ) : ℝ := (r + 1) * v / r

theorem boundary_ring_square_prefixes (r v : ℝ) (hr : 1 ≤ r)
    (hv : 0 ≤ v) (hvr : v ≤ r - 1) :
    (r + 1) ^ 2 ≤ boundaryRingHigh r v ^ 2 ∧
    (r + 1) ^ 2 + r ^ 2 ≤ boundaryRingHigh r v ^ 2 + r ^ 2 ∧
    (r + 1) ^ 2 + r ^ 2 + r ^ 2 ≤
      boundaryRingHigh r v ^ 2 + r ^ 2 + boundaryRingMid r v ^ 2 ∧
    (r + 1) ^ 2 + r ^ 2 + r ^ 2 + boundaryRingMid r v ^ 2 ≤
      boundaryRingHigh r v ^ 2 + r ^ 2 + boundaryRingMid r v ^ 2 + v ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hv1 : 0 < v + 1 := by linarith
  have hX : r + 1 ≤ boundaryRingHigh r v := by
    dsimp [boundaryRingHigh]
    apply (le_div_iff₀ hv1).2
    nlinarith [mul_nonneg (show 0 ≤ r + 1 by linarith) (show 0 ≤ r - v by linarith)]
  have hY : v ≤ boundaryRingMid r v := by
    dsimp [boundaryRingMid]
    apply (le_div_iff₀ hr0).2
    nlinarith
  have hYsq : v ^ 2 ≤ boundaryRingMid r v ^ 2 := pow_le_pow_left₀ hv hY 2
  have hpow : (v + 1) ^ 2 ≤ (r + 1) ^ 2 :=
    pow_le_pow_left₀ hv1.le (by linarith) 2
  have hratio : 1 ≤ (r + 1) ^ 2 / (v + 1) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hv1)).2
    simpa only [one_mul] using hpow
  have hbracket : 0 ≤ (r + 1) ^ 2 * (r + v + 2) / (v + 1) ^ 2 - (r + v) := by
    have h := mul_le_mul_of_nonneg_right hratio
      (show 0 ≤ r + v + 2 by linarith)
    rw [show (r + 1) ^ 2 * (r + v + 2) / (v + 1) ^ 2 =
      ((r + 1) ^ 2 / (v + 1) ^ 2) * (r + v + 2) by ring]
    nlinarith only [h]
  have htotal : (r + 1) ^ 2 + r ^ 2 ≤ boundaryRingHigh r v ^ 2 + v ^ 2 := by
    have h := mul_nonneg (show 0 ≤ r - v by linarith) hbracket
    have hid : boundaryRingHigh r v ^ 2 + v ^ 2 - (r + 1) ^ 2 - r ^ 2 =
        (r - v) * ((r + 1) ^ 2 * (r + v + 2) / (v + 1) ^ 2 - (r + v)) := by
      dsimp [boundaryRingHigh]
      field_simp [ne_of_gt hv1]
      ring
    rw [← hid] at h
    linarith only [h]
  have h1 : (r + 1) ^ 2 ≤ boundaryRingHigh r v ^ 2 :=
    pow_le_pow_left₀ (by linarith) hX 2
  refine ⟨h1, add_le_add h1 le_rfl, ?_, ?_⟩
  · nlinarith only [htotal, hYsq]
  · nlinarith only [htotal]

theorem boundary_ring_power_sum (p : ℕ) (hp : 2 ≤ p) (r v : ℝ) (hr : 1 ≤ r)
    (hv : 0 ≤ v) (hvr : v ≤ r - 1) :
    (r + 1) ^ p + r ^ p + r ^ p + boundaryRingMid r v ^ p ≤
      boundaryRingHigh r v ^ p + r ^ p + boundaryRingMid r v ^ p + v ^ p := by
  have hr0 : 0 < r := by linarith
  obtain ⟨h1, h2, h3, h4⟩ := boundary_ring_square_prefixes r v hr hv hvr
  apply four_power_sum_le_of_sq_prefix p hp
    (boundaryRingHigh r v) r (boundaryRingMid r v) v
    (r + 1) r r (boundaryRingMid r v)
    (by dsimp [boundaryRingHigh]; positivity) hr0.le
    (by dsimp [boundaryRingMid]; positivity) hv
    (by linarith) hr0.le hr0.le (by dsimp [boundaryRingMid]; positivity)
    (by linarith) le_rfl ?_ h1 h2 h3 h4
  dsimp [boundaryRingMid]
  apply (div_le_iff₀ hr0).2
  nlinarith [mul_nonneg (show 0 ≤ r + 1 by linarith) (show 0 ≤ r - 1 - v by linarith)]

theorem ringHigh_boundary (r v : ℝ) (hr : 1 ≤ r) (hv : 0 ≤ v) :
    ringHigh r r v = boundaryRingHigh r v := by
  dsimp [ringHigh, boundaryRingHigh]
  field_simp [ne_of_gt (show 0 < r by linarith), ne_of_gt (show 0 < v + 1 by linarith)]

theorem ringLow_boundary (r v : ℝ) (hr : 1 ≤ r) (_hv : 0 ≤ v) :
    ringLow r r v = boundaryRingMid r v := by
  dsimp [ringLow, boundaryRingMid]
  field_simp [ne_of_gt (show 0 < r by linarith), ne_of_gt (show 0 < r + 1 by linarith)]

end OpenMath.GlasbyA

end

end

section

namespace OpenMath.GlasbyA

open scoped BigOperators

theorem low_choose_up (r i : ℕ) :
    ((r : ℝ) + 1 - i) * ((r + 1).choose i : ℝ) =
      ((r : ℝ) + 1) * (r.choose i : ℝ) := by
  have h := high_choose_down (r + 1) i (by omega)
  simpa using h.symm

theorem low_pairC_mul (r i j : ℕ) (hr : 1 ≤ r) :
    (r : ℝ) * highPairC r i j = ((r : ℝ) - j) * highPairB r i j := by
  unfold highPairC highPairB
  calc
    _ = (r.choose i : ℝ) * ((r : ℝ) * ((r - 1).choose j : ℝ)) := by ring
    _ = _ := by rw [high_choose_down r j hr]; ring

theorem low_pairA_mul (r i j : ℕ) :
    ((r : ℝ) + 1 - i) * highPairA r i j = ((r : ℝ) + 1) * highPairC r i j := by
  unfold highPairA highPairC
  calc
    _ = (((r : ℝ) + 1 - i) * ((r + 1).choose i : ℝ)) *
        ((r - 1).choose j : ℝ) := by ring
    _ = _ := by rw [low_choose_up]; ring

theorem low_pairC_eq (r i j : ℕ) (hr : 1 ≤ r) :
    highPairC r i j = ((r : ℝ) - j) * highPairB r i j / r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  apply (eq_div_iff hr0.ne').2
  calc
    _ = (r : ℝ) * highPairC r i j := by ring
    _ = _ := low_pairC_mul r i j hr

theorem low_pairA_eq (r i j : ℕ) (hr : 1 ≤ r) (hi : i ≤ r) :
    highPairA r i j = ((r : ℝ) + 1) * ((r : ℝ) - j) * highPairB r i j /
      ((r : ℝ) * ((r : ℝ) + 1 - i)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hi' : (i : ℝ) ≤ r := by exact_mod_cast hi
  have hden : 0 < (r : ℝ) * ((r : ℝ) + 1 - i) :=
    mul_pos hr0 (by linarith)
  apply (eq_div_iff hden.ne').2
  calc
    _ = (r : ℝ) * (((r : ℝ) + 1 - i) * highPairA r i j) := by ring
    _ = (r : ℝ) * (((r : ℝ) + 1) * highPairC r i j) := by rw [low_pairA_mul]
    _ = ((r : ℝ) + 1) * ((r : ℝ) * highPairC r i j) := by ring
    _ = _ := by rw [low_pairC_mul r i j hr]; ring

private theorem low_pair_power_ordered (r i j p : ℕ) (hr : 1 ≤ r) (hp : 2 ≤ p)
    (hij : i ≤ j) (hlo : 3 * (i + j) ≤ 2 * r) :
    (r : ℝ) ^ p * (highPairB r i j ^ p + highPairB r j i ^ p) +
      (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) *
        (highPairC r i j ^ p + highPairC r j i ^ p) ≤
      ((r : ℝ) + 1) ^ p * (highPairA r i j ^ p + highPairA r j i ^ p) := by
  by_cases hk0 : i + j = 0
  · have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst i
    subst j
    simp only [highPairA, highPairB, highPairC, Nat.choose_zero_right, Nat.cast_one,
      one_mul, one_pow]
    nlinarith
  have hi : i ≤ r := by omega
  have hj : j ≤ r := by omega
  let R : ℝ := r
  let U : ℝ := R - i
  let V : ℝ := R - j
  let b : ℝ := highPairB r i j
  have hR : 1 ≤ R := by dsimp [R]; exact_mod_cast hr
  have hR0 : 0 < R := by linarith
  have hiR : (i : ℝ) ≤ R := by dsimp [R]; exact_mod_cast hi
  have hjR : (j : ℝ) ≤ R := by dsimp [R]; exact_mod_cast hj
  have hijR : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hUV : 4 * R / 3 ≤ U + V := by
    have h : (3 : ℝ) * ((i : ℝ) + j) ≤ 2 * R := by dsimp [R]; exact_mod_cast hlo
    dsimp [U, V]
    linarith
  have hV : 0 ≤ V := by dsimp [V]; linarith
  have hVU : V ≤ U := by dsimp [U, V]; linarith
  have hUi : 0 < (r : ℝ) + 1 - i := by dsimp [R] at hiR; linarith
  have hVj : 0 < (r : ℝ) + 1 - j := by dsimp [R] at hjR; linarith
  have hswap : highPairB r j i = b := by dsimp [b, highPairB]; ring
  have hnorm :
      R ^ p + R ^ p + ((R + 1) * U / R) ^ p + ((R + 1) * V / R) ^ p ≤
        ringHigh R U V ^ p + ringLow R U V ^ p + U ^ p + V ^ p := by
    by_cases hi0 : i = 0
    · have hj1 : 1 ≤ j := by omega
      have hj1R : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hU : U = R := by simp [U, hi0]
      have hVr : V ≤ R - 1 := by dsimp [V]; linarith
      have h := boundary_ring_power_sum p hp R V hR hV hVr
      have hcancel : (R + 1) * R / R = R + 1 := by field_simp [ne_of_gt hR0]
      rw [hU, ringHigh_boundary R V hR hV, ringLow_boundary R V hR hV, hcancel]
      convert h using 1 <;> dsimp [boundaryRingMid] <;> ring
    · have hi1 : 1 ≤ i := by omega
      have hi1R : (1 : ℝ) ≤ i := by exact_mod_cast hi1
      exact low_ring_power_sum p hp R U V hR hV hVU (by dsimp [U]; linarith) hUV
  have hA : (R + 1) * highPairA r i j = ringLow R U V * b := by
    rw [low_pairA_eq r i j hr hi]
    dsimp [ringLow, R, U, V, b]
    have hUiN : (1 : ℝ) + r - i ≠ 0 := by linarith
    field_simp [ne_of_gt (show (0 : ℝ) < r by exact_mod_cast (by omega : 0 < r)),
      ne_of_gt hUi, hUiN]
    ring_nf
    field_simp [hUiN]
    ring
  have hAr : (R + 1) * highPairA r j i = ringHigh R U V * b := by
    rw [low_pairA_eq r j i hr hj, hswap]
    dsimp [ringHigh, R, U, V, b]
    have hVjN : (1 : ℝ) + r - j ≠ 0 := by linarith
    field_simp [ne_of_gt (show (0 : ℝ) < r by exact_mod_cast (by omega : 0 < r)),
      ne_of_gt hVj, hVjN]
    ring_nf
    field_simp [hVjN]
    ring
  have hC : R * highPairC r i j = V * b := by
    simpa only [R, V, b] using low_pairC_mul r i j hr
  have hCr : R * highPairC r j i = U * b := by
    have h := low_pairC_mul r j i hr
    rw [hswap] at h
    exact h
  have hCa : (R + 1) * highPairC r i j = ((R + 1) * V / R) * b := by
    rw [low_pairC_eq r i j hr]
    dsimp [R, V, b]
    ring
  have hCar : (R + 1) * highPairC r j i = ((R + 1) * U / R) * b := by
    rw [low_pairC_eq r j i hr, hswap]
    dsimp [R, U, b]
    ring
  have hm := mul_le_mul_of_nonneg_right hnorm (pow_nonneg (highPairB_nonneg r i j) p)
  have hscaled :
      (R * highPairB r i j) ^ p + (R * highPairB r j i) ^ p +
        ((R + 1) * highPairC r i j) ^ p + ((R + 1) * highPairC r j i) ^ p ≤
      ((R + 1) * highPairA r i j) ^ p + ((R + 1) * highPairA r j i) ^ p +
        (R * highPairC r i j) ^ p + (R * highPairC r j i) ^ p := by
    rw [hswap, hCa, hCar, hA, hAr, hC, hCr]
    simp only [mul_pow] at *
    nlinarith only [hm]
  simp only [mul_pow] at hscaled
  nlinarith only [hscaled]

theorem low_pair_power (r i j p : ℕ) (hr : 1 ≤ r) (hp : 2 ≤ p)
    (hlo : 3 * (i + j) ≤ 2 * r) :
    (r : ℝ) ^ p * (highPairB r i j ^ p + highPairB r j i ^ p) +
      (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) *
        (highPairC r i j ^ p + highPairC r j i ^ p) ≤
      ((r : ℝ) + 1) ^ p * (highPairA r i j ^ p + highPairA r j i ^ p) := by
  rcases le_total i j with hij | hji
  · exact low_pair_power_ordered r i j p hr hp hij hlo
  · have h := low_pair_power_ordered r j i p hr hp hji (by omega)
    convert h using 1 <;> ring

theorem low_coefficient_power_sum (r k p : ℕ) (hr : 1 ≤ r) (hp : 2 ≤ p)
    (hk : 3 * k ≤ 2 * r) :
    (r : ℝ) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p) +
      (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) *
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) ≤
      ((r : ℝ) + 1) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p) := by
  have hs := Finset.sum_le_sum (s := Finset.HasAntidiagonal.antidiagonal k) (fun q hq =>
    low_pair_power r q.1 q.2 p hr hp (by
      have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      omega))
  have hAswap : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.2 q.1 ^ p) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p := by
    simpa only [Prod.fst_swap, Prod.snd_swap] using
      (Finset.Nat.sum_antidiagonal_swap (n := k) (f := fun q => highPairA r q.1 q.2 ^ p))
  have hBswap : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.2 q.1 ^ p) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p := by
    simpa only [Prod.fst_swap, Prod.snd_swap] using
      (Finset.Nat.sum_antidiagonal_swap (n := k) (f := fun q => highPairB r q.1 q.2 ^ p))
  have hCswap : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.2 q.1 ^ p) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p := by
    simpa only [Prod.fst_swap, Prod.snd_swap] using
      (Finset.Nat.sum_antidiagonal_swap (n := k) (f := fun q => highPairC r q.1 q.2 ^ p))
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    hAswap, hBswap, hCswap] at hs
  nlinarith only [hs]

theorem low_coefficient_nonneg (r k p : ℕ) (hr : 1 ≤ r)
    (hlow : 3 * k ≤ 2 * r) (hp : 2 ≤ p) :
    (r : ℝ) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p) +
      (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) *
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) ≤
      ((r : ℝ) + 1) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p) :=
  low_coefficient_power_sum r k p hr hp hlow

end OpenMath.GlasbyA

end

section

namespace OpenMath.GlasbyA

theorem two_weight_power_le (p : ℕ) (hp : 1 ≤ p)
    (w1 w2 α x y : ℝ) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hα : 0 < α) (hsum : w1 + w2 = α) :
    (w1 * x + w2 * y) ^ p ≤
      α ^ (p - 1) * (w1 * x ^ p + w2 * y ^ p) := by
  let z : ℝ := (w1 * x + w2 * y) / α
  have hz : 0 ≤ z :=
    div_nonneg (add_nonneg (mul_nonneg hw1 hx) (mul_nonneg hw2 hy)) hα.le
  have hmean : α * z = w1 * x + w2 * y := by
    dsimp [z]
    field_simp [hα.ne']
  have hbalance : w1 * (x - z) + w2 * (y - z) = 0 := by
    rw [← hsum] at hmean
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left (pow_tangent_one p hp x z hx hz) hw1
  have h2 := mul_le_mul_of_nonneg_left (pow_tangent_one p hp y z hy hz) hw2
  have htangent :
      w1 * ((p : ℝ) * z ^ (p - 1) * (x - z)) +
        w2 * ((p : ℝ) * z ^ (p - 1) * (y - z)) = 0 := by
    calc
      _ = (p : ℝ) * z ^ (p - 1) *
          (w1 * (x - z) + w2 * (y - z)) := by ring
      _ = 0 := by rw [hbalance]; ring
  have hmoment : α * z ^ p ≤ w1 * x ^ p + w2 * y ^ p := by
    rw [← hsum]
    nlinarith only [h1, h2, htangent]
  have hexp : α ^ (p - 1) * α = α ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  calc
    (w1 * x + w2 * y) ^ p = (α * z) ^ p := by rw [hmean]
    _ = α ^ p * z ^ p := by rw [mul_pow]
    _ = α ^ (p - 1) * (α * z ^ p) := by rw [← mul_assoc, hexp]
    _ ≤ α ^ (p - 1) * (w1 * x ^ p + w2 * y ^ p) :=
      mul_le_mul_of_nonneg_left hmoment (pow_nonneg hα.le (p - 1))

end OpenMath.GlasbyA

end

section

noncomputable section

namespace OpenMath.GlasbyA

def highAlpha (r : ℕ) : ℝ := 1 - 1 / ((r : ℝ) + 1) ^ 2
def highBeta (r : ℕ) : ℝ := (r : ℝ) / ((r : ℝ) + 1)
def highT (r i : ℕ) : ℝ :=
  (r : ℝ) * ((r : ℝ) + 1 - i) / ((r : ℝ) + 1) ^ 2
def highS (r i : ℕ) : ℝ :=
  (r : ℝ) * ((i : ℝ) + 1) / ((r : ℝ) + 1) ^ 2

theorem highAlpha_pos (r : ℕ) (hr : 1 ≤ r) : 0 < highAlpha r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hn : (r : ℝ) + 1 ≠ 0 := by positivity
  have heq : highAlpha r = (r : ℝ) * ((r : ℝ) + 2) / ((r : ℝ) + 1) ^ 2 := by
    unfold highAlpha
    field_simp [hn]
    ring
  rw [heq]
  positivity

theorem highAlpha_le_one (r : ℕ) : highAlpha r ≤ 1 := by
  unfold highAlpha
  have h : 0 ≤ 1 / ((r : ℝ) + 1) ^ 2 := by positivity
  linarith

theorem highBeta_nonneg (r : ℕ) : 0 ≤ highBeta r := by
  unfold highBeta
  positivity

theorem highBeta_le_one (r : ℕ) : highBeta r ≤ 1 := by
  unfold highBeta
  apply (div_le_one (by positivity)).2
  linarith

theorem highT_nonneg (r i : ℕ) (hi : i ≤ r) : 0 ≤ highT r i := by
  have hi' : (i : ℝ) ≤ r := by exact_mod_cast hi
  unfold highT
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg r) (by linarith)) (sq_nonneg _)

theorem highS_nonneg (r i : ℕ) : 0 ≤ highS r i := by
  unfold highS
  positivity

theorem high_row_mass (r i : ℕ) : highT r i + highS r i = highAlpha r := by
  have hn : (r : ℝ) + 1 ≠ 0 := by positivity
  unfold highT highS highAlpha
  field_simp [hn]
  ring

theorem high_first_column (r : ℕ) : highT r 0 = highBeta r := by
  have hn : (r : ℝ) + 1 ≠ 0 := by positivity
  unfold highT highBeta
  norm_num only [Nat.cast_zero, sub_zero]
  field_simp [hn]

theorem high_last_column (r : ℕ) : highS r r = highBeta r := by
  have hn : (r : ℝ) + 1 ≠ 0 := by positivity
  unfold highS highBeta
  field_simp [hn]

theorem high_inner_column (r i : ℕ) : highT r (i + 1) + highS r i = highBeta r := by
  have hn : (r : ℝ) + 1 ≠ 0 := by positivity
  unfold highT highS highBeta
  push_cast
  field_simp [hn]
  ring

theorem high_band_raw_identity (r k i : ℕ) (hr : 1 ≤ r) (hi : i ≤ r) :
    ((r : ℝ) + 1 - i) * highA r k i + ((i : ℝ) + 1) * highA r k (i + 1) =
      ((r : ℝ) + 1) * highB r k i := by
  have hin : i ≤ r + 1 := hi.trans (Nat.le_succ r)
  have hup : ((r : ℝ) + 1 - i) * ((r + 1).choose i : ℝ) =
      ((r : ℝ) + 1) * (r.choose i : ℝ) := by
    have h : (r.choose i : ℝ) * ((r : ℝ) + 1) =
        ((r + 1).choose i : ℝ) * ((r : ℝ) + 1 - i) := by
      exact_mod_cast Nat.choose_mul_succ_eq r i
    nlinarith only [h]
  have hright : ((i : ℝ) + 1) * ((r + 1).choose (i + 1) : ℝ) =
      ((r : ℝ) + 1) * (r.choose i : ℝ) := by
    have h := congrArg (fun z : ℕ => (z : ℝ)) (Nat.add_one_mul_choose_eq r i)
    push_cast at h
    nlinarith only [h]
  by_cases hik : i ≤ k
  · by_cases hik1 : i + 1 ≤ k
    · have hidx : k - (i + 1) + 1 = k - i := by omega
      have hnat := Nat.choose_succ_succ' (r - 1) (k - (i + 1))
      rw [Nat.sub_add_cancel hr, hidx] at hnat
      have hpas : (r.choose (k - i) : ℝ) =
          ((r - 1).choose (k - i) : ℝ) + (r - 1).choose (k - (i + 1)) := by
        exact_mod_cast hnat.trans (Nat.add_comm _ _)
      simp only [highA, highB, binomialConvolutionAt, hik, hik1, ↓reduceIte]
      calc
        _ = (((r : ℝ) + 1 - i) * ((r + 1).choose i : ℝ)) *
              ((r - 1).choose (k - i) : ℝ) +
            (((i : ℝ) + 1) * ((r + 1).choose (i + 1) : ℝ)) *
              ((r - 1).choose (k - (i + 1)) : ℝ) := by ring
        _ = _ := by rw [hup, hright, hpas]; ring
    · have hki : k = i := by omega
      subst k
      simpa [highA, highB, binomialConvolutionAt] using hup
  · have hik1 : ¬i + 1 ≤ k := by omega
    simp [highA, highB, binomialConvolutionAt, hik, hik1]

theorem high_band_identity (r k i : ℕ) (hr : 1 ≤ r) (hi : i ≤ r) :
    (r : ℝ) * highB r k i =
      highT r i * (((r : ℝ) + 1) * highA r k i) +
        highS r i * (((r : ℝ) + 1) * highA r k (i + 1)) := by
  have hn : (r : ℝ) + 1 ≠ 0 := by positivity
  have hraw := high_band_raw_identity r k i hr hi
  calc
    _ = (r : ℝ) / ((r : ℝ) + 1) * (((r : ℝ) + 1) * highB r k i) := by
      field_simp [hn]
    _ = (r : ℝ) / ((r : ℝ) + 1) *
        (((r : ℝ) + 1 - i) * highA r k i + ((i : ℝ) + 1) * highA r k (i + 1)) := by
      rw [hraw]
    _ = _ := by
      unfold highT highS
      field_simp [hn]

theorem high_band_sum (r : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range (r + 1), (highT r i * f i + highS r i * f (i + 1))) =
      highBeta r * (∑ i ∈ Finset.range (r + 2), f i) := by
  have hinner :
      (∑ i ∈ Finset.range r, highT r (i + 1) * f (i + 1)) +
        (∑ i ∈ Finset.range r, highS r i * f (i + 1)) =
      highBeta r * (∑ i ∈ Finset.range r, f (i + 1)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← add_mul, high_inner_column]
  calc
    _ =
        ((∑ i ∈ Finset.range r, highT r (i + 1) * f (i + 1)) +
          (∑ i ∈ Finset.range r, highS r i * f (i + 1))) +
        highT r 0 * f 0 + highS r r * f (r + 1) := by
      rw [Finset.sum_add_distrib,
        Finset.sum_range_succ' (fun i => highT r i * f i) r,
        Finset.sum_range_succ (fun i => highS r i * f (i + 1)) r]
      ring
    _ = highBeta r * (∑ i ∈ Finset.range r, f (i + 1)) +
        highBeta r * f 0 + highBeta r * f (r + 1) := by
      rw [hinner, high_first_column, high_last_column]
    _ = _ := by
      rw [Finset.sum_range_succ f (r + 1), Finset.sum_range_succ' f r]
      ring

theorem high_array_contraction (r k p : ℕ) (hr : 1 ≤ r) (hp : 1 ≤ p) :
    (r : ℝ) ^ p * (∑ i ∈ Finset.range (r + 1), highB r k i ^ p) ≤
      highAlpha r ^ (p - 1) * highBeta r * ((r : ℝ) + 1) ^ p *
        (∑ i ∈ Finset.range (r + 2), highA r k i ^ p) := by
  have hrow (i : ℕ) (hi : i ∈ Finset.range (r + 1)) :
      ((r : ℝ) * highB r k i) ^ p ≤ highAlpha r ^ (p - 1) *
        (highT r i * (((r : ℝ) + 1) * highA r k i) ^ p +
          highS r i * (((r : ℝ) + 1) * highA r k (i + 1)) ^ p) := by
    have hir : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [high_band_identity r k i hr hir]
    apply two_weight_power_le p hp
    · exact highT_nonneg r i hir
    · exact highS_nonneg r i
    · exact mul_nonneg (by positivity) (binomialConvolutionAt_nonneg _ _ _ _)
    · exact mul_nonneg (by positivity) (binomialConvolutionAt_nonneg _ _ _ _)
    · exact highAlpha_pos r hr
    · exact high_row_mass r i
  have hsum := Finset.sum_le_sum hrow
  have hleft : (∑ i ∈ Finset.range (r + 1), ((r : ℝ) * highB r k i) ^ p) =
      (r : ℝ) ^ p * (∑ i ∈ Finset.range (r + 1), highB r k i ^ p) := by
    simp only [mul_pow, ← Finset.mul_sum]
  have hright :
      (∑ i ∈ Finset.range (r + 1), highAlpha r ^ (p - 1) *
        (highT r i * (((r : ℝ) + 1) * highA r k i) ^ p +
          highS r i * (((r : ℝ) + 1) * highA r k (i + 1)) ^ p)) =
      highAlpha r ^ (p - 1) * highBeta r * ((r : ℝ) + 1) ^ p *
        (∑ i ∈ Finset.range (r + 2), highA r k i ^ p) := by
    rw [← Finset.mul_sum, high_band_sum r (fun i => (((r : ℝ) + 1) * highA r k i) ^ p)]
    simp only [mul_pow, ← Finset.mul_sum]
    ring
  rw [hleft, hright] at hsum
  exact hsum

theorem high_binomial_contraction (r k p : ℕ) (hr : 1 ≤ r) (hp : 1 ≤ p) :
    (r : ℝ) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p) ≤
      highAlpha r ^ (p - 1) * highBeta r * ((r : ℝ) + 1) ^ p *
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p) := by
  have h := high_array_contraction r k p hr hp
  rw [highB_power_sum r k p hp, highA_power_sum r k p hp] at h
  exact h

end OpenMath.GlasbyA

end

end

section

noncomputable section

namespace OpenMath.GlasbyA

def highEta (r k : ℕ) : ℝ :=
  ((r : ℝ) + 1) / ((r : ℝ) + 1 - (k : ℝ) / 2)

def highEtaSlope (r k : ℕ) : ℝ :=
  ((r : ℝ) + 1) / ((r : ℝ) + 1 - (k : ℝ) / 2) ^ 2

theorem highEta_den_pos (r k : ℕ) (hk : k ≤ 2 * r) :
    0 < (r : ℝ) + 1 - (k : ℝ) / 2 := by
  have hk' : (k : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hk
  linarith

theorem highEta_nonneg (r k : ℕ) (hk : k ≤ 2 * r) : 0 ≤ highEta r k :=
  (div_pos (by positivity) (highEta_den_pos r k hk)).le

theorem highEtaSlope_nonneg (r k : ℕ) : 0 ≤ highEtaSlope r k := by
  unfold highEtaSlope
  positivity

theorem highEta_lower (r k : ℕ) (hk : k ≤ 2 * r) (hhigh : 2 * r ≤ 3 * k) :
    3 * ((r : ℝ) + 1) / (2 * ((r : ℝ) + 1) + 1) ≤ highEta r k := by
  have hden := highEta_den_pos r k hk
  have hhigh' : 2 * (r : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hhigh
  have hn : 0 ≤ (r : ℝ) + 1 := by positivity
  have hbase : 3 * ((r : ℝ) + 1 - (k : ℝ) / 2) ≤ 2 * ((r : ℝ) + 1) + 1 := by
    linarith
  have hm := mul_le_mul_of_nonneg_left hbase hn
  unfold highEta
  apply (div_le_div_iff₀ (by positivity) hden).2
  nlinarith only [hm]

theorem highPairA_C_identity (r i j : ℕ) (hi : i ≤ r) :
    ((r : ℝ) + 1 - i) * highPairA r i j = ((r : ℝ) + 1) * highPairC r i j := by
  have hin : i ≤ r + 1 := hi.trans (Nat.le_succ r)
  have hreal : (r.choose i : ℝ) * ((r : ℝ) + 1) =
      ((r + 1).choose i : ℝ) * ((r : ℝ) + 1 - i) := by
    exact_mod_cast Nat.choose_mul_succ_eq r i
  have hm := congrArg (fun z : ℝ => z * ((r - 1).choose j : ℝ)) hreal
  unfold highPairA highPairC
  nlinarith only [hm]

private theorem high_reciprocal_tangent (n t i : ℝ) (hn : 0 ≤ n) (hden : n - t ≠ 0) :
    (n - i) * (n / (n - t) + n / (n - t) ^ 2 * (i - t)) ≤ n := by
  have hid : n - (n - i) * (n / (n - t) + n / (n - t) ^ 2 * (i - t)) =
      n * (i - t) ^ 2 / (n - t) ^ 2 := by
    field_simp [hden]
    ring
  have hpos : 0 ≤ n * (i - t) ^ 2 / (n - t) ^ 2 := by positivity
  rw [← hid] at hpos
  linarith

theorem highPairA_C_tangent (r k i j : ℕ) (hk : k ≤ 2 * r) (hi : i ≤ r) :
    (highEta r k + highEtaSlope r k * ((i : ℝ) - (k : ℝ) / 2)) * highPairC r i j ≤
      highPairA r i j := by
  have hden := highEta_den_pos r k hk
  have hni : 0 < (r : ℝ) + 1 - i := by
    have hi' : (i : ℝ) ≤ r := by exact_mod_cast hi
    linarith
  have hs := high_reciprocal_tangent ((r : ℝ) + 1) ((k : ℝ) / 2) i
    (by positivity) hden.ne'
  have hm := mul_le_mul_of_nonneg_right hs (highPairC_nonneg r i j)
  have heq := highPairA_C_identity r i j hi
  apply (mul_le_mul_iff_right₀ hni).mp
  unfold highEta highEtaSlope
  nlinarith only [hm, heq]

theorem highPairA_C_weighted_tangent (r k i j p : ℕ) (hk : k ≤ 2 * r) (hp : 1 ≤ p) :
    (highEta r k + highEtaSlope r k * ((i : ℝ) - (k : ℝ) / 2)) * highPairC r i j ^ p ≤
      highPairA r i j * highPairC r i j ^ (p - 1) := by
  have hp0 : p ≠ 0 := by omega
  by_cases hi : i ≤ r
  · have h := mul_le_mul_of_nonneg_right (highPairA_C_tangent r k i j hk hi)
      (pow_nonneg (highPairC_nonneg r i j) (p - 1))
    have hpow : highPairC r i j * highPairC r i j ^ (p - 1) = highPairC r i j ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel hp]
    simpa only [mul_assoc, hpow] using h
  · have hc0 : highPairC r i j = 0 := by
      simp [highPairC, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]
    rw [hc0, zero_pow hp0, mul_zero]
    exact mul_nonneg (highPairA_nonneg r i j) (pow_nonneg (by norm_num) _)

theorem high_mixed_sum_ge_eta (r k p : ℕ) (hr : 1 ≤ r) (hk : k ≤ 2 * r) (hp : 1 ≤ p) :
    highEta r k * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) ≤
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 * highPairC r q.1 q.2 ^ (p - 1) := by
  have hpoint := Finset.sum_le_sum (s := Finset.HasAntidiagonal.antidiagonal k)
    (fun q _ => highPairA_C_weighted_tangent r k q.1 q.2 p hk hp)
  have hre :
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
        (highEta r k + highEtaSlope r k * ((q.1 : ℝ) - (k : ℝ) / 2)) *
          highPairC r q.1 q.2 ^ p) =
      highEta r k * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) +
        highEtaSlope r k *
          ((∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, (q.1 : ℝ) * highPairC r q.1 q.2 ^ p) -
            (k : ℝ) / 2 * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p)) := by
    calc
      _ = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
          (highEta r k * highPairC r q.1 q.2 ^ p +
            highEtaSlope r k * ((q.1 : ℝ) * highPairC r q.1 q.2 ^ p -
              (k : ℝ) / 2 * highPairC r q.1 q.2 ^ p)) := by
        apply Finset.sum_congr rfl
        intro q hq
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hre] at hpoint
  have hnonneg := mul_nonneg (highEtaSlope_nonneg r k)
    (sub_nonneg.mpr (highPairC_weighted_mean r k p hr))
  linarith

private theorem high_power_sum_of_mixed {ι : Type*} (s : Finset ι)
    (A C : ι → ℝ) (p : ℕ) (hp : 1 ≤ p) (η : ℝ) (hη : 0 ≤ η)
    (hA : ∀ i ∈ s, 0 ≤ A i) (hC : ∀ i ∈ s, 0 ≤ C i)
    (hmixed : η * (∑ i ∈ s, C i ^ p) ≤ ∑ i ∈ s, A i * C i ^ (p - 1)) :
    η ^ p * (∑ i ∈ s, C i ^ p) ≤ ∑ i ∈ s, A i ^ p := by
  have ht (i : ι) (hi : i ∈ s) :
      (p : ℝ) * η ^ (p - 1) * (A i * C i ^ (p - 1) - η * C i ^ p) ≤
        A i ^ p - η ^ p * C i ^ p := by
    have h := pow_tangent_one p hp (A i) (η * C i) (hA i hi) (mul_nonneg hη (hC i hi))
    have hc : C i ^ p = C i ^ (p - 1) * C i := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    calc
      _ = (p : ℝ) * (η * C i) ^ (p - 1) * (A i - η * C i) := by
        rw [mul_pow, hc]
        ring
      _ ≤ _ := by simpa only [mul_pow] using h
  have hsum := Finset.sum_le_sum ht
  have hglobal :
      (p : ℝ) * η ^ (p - 1) *
          ((∑ i ∈ s, A i * C i ^ (p - 1)) - η * (∑ i ∈ s, C i ^ p)) ≤
        (∑ i ∈ s, A i ^ p) - η ^ p * (∑ i ∈ s, C i ^ p) := by
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using hsum
  have hnonneg := mul_nonneg
    (show 0 ≤ (p : ℝ) * η ^ (p - 1) by positivity) (sub_nonneg.mpr hmixed)
  linarith

theorem high_eta_power_sum (r k p : ℕ) (hr : 1 ≤ r) (hk : k ≤ 2 * r) (hp : 1 ≤ p) :
    highEta r k ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) ≤
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p := by
  exact high_power_sum_of_mixed (Finset.HasAntidiagonal.antidiagonal k)
    (fun q => highPairA r q.1 q.2) (fun q => highPairC r q.1 q.2) p hp
    (highEta r k) (highEta_nonneg r k hk)
    (fun q _ => highPairA_nonneg r q.1 q.2)
    (fun q _ => highPairC_nonneg r q.1 q.2)
    (high_mixed_sum_ge_eta r k p hr hk hp)

end OpenMath.GlasbyA

end

end

section

noncomputable section

namespace OpenMath.GlasbyA

def highScalarA (n : ℝ) : ℝ := 3 * n / (2 * n + 1)
def highScalarBeta (n : ℝ) : ℝ := (n - 1) / n
def highScalarAlpha (n : ℝ) : ℝ := 1 - 1 / n ^ 2
def highScalarGamma (n : ℝ) : ℝ := n / (n + 1)

private theorem scalar_fourth_extension (p : ℕ) (hp : 4 ≤ p)
    (A b g t : ℝ) (hA : 1 ≤ A) (hb : 0 ≤ b) (_hb1 : b ≤ 1)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hbt : b ≤ t) (htA : t ≤ A)
    (hbase : 1 + g * t ^ 4 ≤ A ^ 4 + g * b ^ 4) :
    1 + g * t ^ p ≤ A ^ p + g * b ^ p := by
  have hA0 : 0 ≤ A := by linarith
  have ht0 : 0 ≤ t := hb.trans hbt
  have hA4 : 0 ≤ A ^ 4 - 1 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hA 4
    norm_num at h
    linarith
  have hng : 0 ≤ 1 - g := sub_nonneg.mpr hg1
  by_cases ht1 : t ≤ 1
  · have h1 : 0 ≤ g * (A ^ 4 - 1 ^ 4) := by simpa using mul_nonneg hg hA4
    have h2 : 0 ≤ g * (A ^ 4 - 1 ^ 4) + (1-g) * (A ^ 4 - 1 ^ 4) :=
      add_nonneg h1 (by simpa using mul_nonneg hng hA4)
    have h3 : 0 ≤ g * (A ^ 4 - 1 ^ 4) + (1-g) * (A ^ 4 - 1 ^ 4) +
        g * (b ^ 4 - t ^ 4) := by nlinarith only [hbase]
    have h := three_weighted_power_le_of_fourth_prefix p hp g (1-g) g
      A A b 1 1 t hg hng hg hA0 hA0 hb (by norm_num) (by norm_num) ht0
      le_rfl ht1 h1 h2 h3
    norm_num only [one_pow] at h
    nlinarith only [h]
  · have h1t : 1 ≤ t := le_of_lt (lt_of_not_ge ht1)
    have hAt4 : 0 ≤ A ^ 4 - t ^ 4 :=
      sub_nonneg.mpr (pow_le_pow_left₀ ht0 htA 4)
    have h1 : 0 ≤ g * (A ^ 4 - t ^ 4) := mul_nonneg hg hAt4
    have h2 : 0 ≤ g * (A ^ 4 - t ^ 4) + (1-g) * (A ^ 4 - 1 ^ 4) :=
      add_nonneg h1 (by simpa using mul_nonneg hng hA4)
    have h3 : 0 ≤ g * (A ^ 4 - t ^ 4) + (1-g) * (A ^ 4 - 1 ^ 4) +
        g * (b ^ 4 - 1 ^ 4) := by nlinarith only [hbase]
    have h := three_weighted_power_le_of_fourth_prefix p hp g (1-g) g
      A A b t 1 1 hg hng hg hA0 hA0 hb ht0 (by norm_num) (by norm_num)
      h1t le_rfl h1 h2 h3
    norm_num only [one_pow] at h
    nlinarith only [h]

theorem high_scalar_power (n : ℝ) (hn : 2 ≤ n) (p : ℕ) (hp : 2 ≤ p) :
    1 - highScalarBeta n ^ p ≤
      (1 - highScalarBeta n * highScalarAlpha n ^ (p-1)) * highScalarA n ^ p := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n+1 := by linarith
  have hn2 : 0 < 2*n+1 := by linarith
  have hnq : 0 < n^2 := sq_pos_of_pos hn0
  have hA : 1 ≤ highScalarA n := by
    dsimp [highScalarA]
    apply (le_div_iff₀ hn2).mpr
    linarith
  have hA0 : 0 ≤ highScalarA n := by linarith
  have hb : 0 ≤ highScalarBeta n := div_nonneg (by linarith) hn0.le
  have hb1 : highScalarBeta n ≤ 1 := by
    dsimp [highScalarBeta]
    apply (div_le_iff₀ hn0).mpr
    linarith
  have hg : 0 ≤ highScalarGamma n := div_nonneg hn0.le hn1.le
  have hg1 : highScalarGamma n ≤ 1 := by
    dsimp [highScalarGamma]
    apply (div_le_iff₀ hn1).mpr
    linarith
  have ha : 0 ≤ highScalarAlpha n := by
    dsimp [highScalarAlpha]
    have h : 1 / n^2 ≤ (1 : ℝ) := (div_le_iff₀ hnq).mpr (by nlinarith)
    linarith
  have ha1 : highScalarAlpha n ≤ 1 := by
    dsimp [highScalarAlpha]
    have h : 0 ≤ 1 / n^2 := div_nonneg (by norm_num) hnq.le
    linarith
  have htA : highScalarA n * highScalarAlpha n ≤ highScalarA n := by
    simpa using mul_le_mul_of_nonneg_left ha1 hA0
  have hbt : highScalarBeta n ≤ highScalarA n * highScalarAlpha n := by
    have hid : highScalarA n * highScalarAlpha n - highScalarBeta n =
        (n-1)*(n+2)/(n*(2*n+1)) := by
      dsimp [highScalarA, highScalarAlpha, highScalarBeta]
      field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hn2]
      ring
    have hnm1 : 0 ≤ n-1 := by linarith
    have hpos : 0 ≤ (n-1)*(n+2)/(n*(2*n+1)) := by positivity
    linarith
  have hbg : highScalarBeta n = highScalarGamma n * highScalarAlpha n := by
    dsimp [highScalarBeta, highScalarGamma, highScalarAlpha]
    field_simp [ne_of_gt hn0, ne_of_gt hn1]
    ring
  let z : ℝ := n-2
  have hz : 0 ≤ z := sub_nonneg.mpr hn
  have hbase2 : 0 ≤ highScalarA n ^ 2 + highScalarBeta n ^ 2 - 1 -
      highScalarGamma n * (highScalarA n * highScalarAlpha n)^2 := by
    have hid : highScalarA n ^ 2 + highScalarBeta n ^ 2 - 1 -
        highScalarGamma n * (highScalarA n * highScalarAlpha n)^2 =
        (z^3+11*z^2+25*z+15)/(n^2*(2*n+1)^2) := by
      dsimp [highScalarA, highScalarBeta, highScalarGamma, highScalarAlpha, z]
      field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hn2]
      ring
    rw [hid]
    positivity
  have hbase3 : 0 ≤ highScalarA n ^ 3 + highScalarBeta n ^ 3 - 1 -
      highScalarGamma n * (highScalarA n * highScalarAlpha n)^3 := by
    have hid : highScalarA n ^ 3 + highScalarBeta n ^ 3 - 1 -
        highScalarGamma n * (highScalarA n * highScalarAlpha n)^3 =
        (3*z^5+72*z^4+412*z^3+960*z^2+984*z+367)/(n^3*(2*n+1)^3) := by
      dsimp [highScalarA, highScalarBeta, highScalarGamma, highScalarAlpha, z]
      field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hn2]
      ring
    rw [hid]
    positivity
  have hbase4 : 1 + highScalarGamma n * (highScalarA n * highScalarAlpha n)^4 ≤
      highScalarA n ^ 4 + highScalarGamma n * highScalarBeta n ^ 4 := by
    have hid : highScalarA n ^ 4 + highScalarGamma n * highScalarBeta n ^ 4 - 1 -
        highScalarGamma n * (highScalarA n * highScalarAlpha n)^4 =
        (z^7+274*z^6+3212*z^5+15466*z^4+38507*z^3+52052*z^2+36240*z+10168)/
          (n^3*(n+1)*(2*n+1)^4) := by
      dsimp [highScalarA, highScalarBeta, highScalarGamma, highScalarAlpha, z]
      field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hn2]
      ring
    have hnonneg : 0 ≤
        (z^7+274*z^6+3212*z^5+15466*z^4+38507*z^3+52052*z^2+36240*z+10168)/
          (n^3*(n+1)*(2*n+1)^4) := by positivity
    linarith
  have hcore : 0 ≤ highScalarA n ^ p + highScalarBeta n ^ p - 1 -
      highScalarGamma n * (highScalarA n * highScalarAlpha n)^p := by
    by_cases hp2 : p=2
    · simpa [hp2] using hbase2
    by_cases hp3 : p=3
    · simpa [hp3] using hbase3
    have hp4 : 4 ≤ p := by omega
    have h := scalar_fourth_extension p hp4 (highScalarA n) (highScalarBeta n)
      (highScalarGamma n) (highScalarA n * highScalarAlpha n) hA hb hb1 hg hg1 hbt htA hbase4
    have hrest : 0 ≤ (1-highScalarGamma n)*highScalarBeta n^p :=
      mul_nonneg (sub_nonneg.mpr hg1) (pow_nonneg hb p)
    nlinarith only [h,hrest]
  have hexp : highScalarBeta n * highScalarAlpha n ^ (p-1) =
      highScalarGamma n * highScalarAlpha n ^ p := by
    rw [hbg, mul_assoc, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ p by omega)]
  have hid : (1-highScalarBeta n * highScalarAlpha n^(p-1))*highScalarA n^p -
      (1-highScalarBeta n^p) = highScalarA n^p + highScalarBeta n^p - 1 -
        highScalarGamma n*(highScalarA n*highScalarAlpha n)^p := by
    rw [hexp, mul_pow]
    ring
  linarith

end OpenMath.GlasbyA

end

end

section

noncomputable section

namespace OpenMath.GlasbyA

theorem high_coefficient_nonneg (r k p : ℕ) (hr : 1 ≤ r) (hk : k ≤ 2 * r)
    (hhigh : 2 * r ≤ 3 * k) (hp : 2 ≤ p) :
    (r : ℝ) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p) +
      (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) *
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) ≤
      ((r : ℝ) + 1) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p) := by
  let A : ℝ := ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p
  let B : ℝ := ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p
  let C : ℝ := ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p
  let κ : ℝ := highBeta r * highAlpha r ^ (p - 1)
  have hp1 : 1 ≤ p := by omega
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn : (2 : ℝ) ≤ (r : ℝ) + 1 := by linarith
  have hn0 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
  have hn_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  have hC : 0 ≤ C := Finset.sum_nonneg fun q _ =>
    pow_nonneg (highPairC_nonneg r q.1 q.2) p
  have hA0 : 0 ≤ highScalarA ((r : ℝ) + 1) := by
    unfold highScalarA
    positivity
  have hAeta : highScalarA ((r : ℝ) + 1) ≤ highEta r k :=
    highEta_lower r k hk hhigh
  have hnorm : highScalarA ((r : ℝ) + 1) ^ p * C ≤ A := by
    calc
      _ ≤ highEta r k ^ p * C :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA0 hAeta p) hC
      _ ≤ _ := high_eta_power_sum r k p hr hk hp1
  have hκ : κ ≤ 1 := by
    calc
      _ ≤ highBeta r * 1 := mul_le_mul_of_nonneg_left
        (pow_le_one₀ (highAlpha_pos r hr).le (highAlpha_le_one r)) (highBeta_nonneg r)
      _ ≤ 1 := by simpa using highBeta_le_one r
  have hb : highScalarBeta ((r : ℝ) + 1) = highBeta r := by
    dsimp [highScalarBeta, highBeta]
    congr 1
    ring
  have hα : highScalarAlpha ((r : ℝ) + 1) = highAlpha r := rfl
  have hscalar : 1 - highBeta r ^ p ≤
      (1 - κ) * highScalarA ((r : ℝ) + 1) ^ p := by
    have h := high_scalar_power ((r : ℝ) + 1) hn p hp
    rw [hb, hα] at h
    exact h
  have henergy : (1 - highBeta r ^ p) * C ≤ (1 - κ) * A := by
    calc
      _ ≤ ((1 - κ) * highScalarA ((r : ℝ) + 1) ^ p) * C :=
        mul_le_mul_of_nonneg_right hscalar hC
      _ = (1 - κ) * (highScalarA ((r : ℝ) + 1) ^ p * C) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (sub_nonneg.mpr hκ)
  have hβpow : ((r : ℝ) + 1) ^ p * highBeta r ^ p = (r : ℝ) ^ p := by
    rw [← mul_pow]
    congr 1
    dsimp [highBeta]
    field_simp [hn_ne]
  have hscaled : (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) * C ≤
      (1 - κ) * ((r : ℝ) + 1) ^ p * A := by
    calc
      _ = (((r : ℝ) + 1) ^ p - ((r : ℝ) + 1) ^ p * highBeta r ^ p) * C := by
        rw [hβpow]
      _ = ((r : ℝ) + 1) ^ p * ((1 - highBeta r ^ p) * C) := by ring
      _ ≤ ((r : ℝ) + 1) ^ p * ((1 - κ) * A) :=
        mul_le_mul_of_nonneg_left henergy (pow_nonneg hn0 p)
      _ = _ := by ring
  have hcon : (r : ℝ) ^ p * B ≤ κ * ((r : ℝ) + 1) ^ p * A := by
    calc
      _ ≤ highAlpha r ^ (p - 1) * highBeta r * ((r : ℝ) + 1) ^ p * A :=
        high_binomial_contraction r k p hr hp1
      _ = _ := by dsimp [κ]; ring
  change (r : ℝ) ^ p * B + (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) * C ≤
    ((r : ℝ) + 1) ^ p * A
  nlinarith only [hcon, hscaled]

end OpenMath.GlasbyA

end

end

section

noncomputable section

namespace OpenMath.GlasbyA

open OpenMath.Glasby
open scoped BigOperators Polynomial

theorem strongIncrementPolynomial_coeff_nonneg (r l k : ℕ)
    (hr : 1 ≤ r) (hl : 2 ≤ l) :
    0 ≤ (strongIncrementPolynomial r l).coeff k := by
  by_cases hk : k ≤ 2*r
  · rw [strongIncrementPolynomial_coeff r l k (by omega)]
    by_cases hlow : 3*k ≤ 2*r
    · have h := low_coefficient_nonneg r k l hr hlow hl
      linarith only [h]
    · have hhigh : 2*r ≤ 3*k := by omega
      have h := high_coefficient_nonneg r k l hr hk hhigh hl
      linarith only [h]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((strongIncrementPolynomial_degree r l hr (by omega)).trans_lt (by omega : 2*r < k))]

theorem strongIncrementPolynomial_eval_nonneg (r l : ℕ) (hr : 1 ≤ r)
    (hl : 2 ≤ l) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (strongIncrementPolynomial r l).eval x := by
  rw [Polynomial.eval_eq_sum_range]
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (strongIncrementPolynomial_coeff_nonneg r l k hr hl) (pow_nonneg hx k)

theorem strongIncrementP_nonneg (r l : ℕ) (hr : 1 ≤ r) (hl : 1 ≤ l)
    (a : ℝ) (ha : 0 ≤ a) : 0 ≤ strongIncrementP r l a := by
  by_cases hl1 : l=1
  · subst l
    exact strongIncrementP_one_nonneg r hr a ha
  · have hl2 : 2 ≤ l := by omega
    rw [← strongIncrementPolynomial_eval]
    exact strongIncrementPolynomial_eval_nonneg r l hr hl2 (a^l) (pow_nonneg ha l)

end OpenMath.GlasbyA

end

end

section

namespace OpenMath.GlasbyA

open OpenMath.Glasby

theorem unimodal_of_no_recovery (f : ℕ → ℝ) (m : ℕ)
    (h : ∀ i j : ℕ, i < j → j < m → f (i + 1) < f i →
      f (j + 1) ≤ f j) : UnimodalThrough f m := by
  classical
  by_cases hex : ∃ i : ℕ, i < m ∧ f (i + 1) < f i
  · let j := Nat.find hex
    have hj : j < m ∧ f (j + 1) < f j := Nat.find_spec hex
    refine ⟨j, hj.1.le, ?_, ?_⟩
    · intro r hr
      by_contra hle
      have hdrop : r < m ∧ f (r + 1) < f r :=
        ⟨hr.trans hj.1, lt_of_not_ge hle⟩
      have hmin : j ≤ r := Nat.find_min' hex hdrop
      exact (not_le_of_gt hr) hmin
    · intro r hjr hrm
      rcases hjr.eq_or_lt with he | he
      · subst r
        exact hj.2.le
      · exact h j r he hrm hj.2
  · refine ⟨m, le_rfl, ?_, ?_⟩
    · intro r hr
      by_contra hle
      exact hex ⟨r, hr, lt_of_not_ge hle⟩
    · intro r hr hrm
      omega

end OpenMath.GlasbyA

end

section

namespace OpenMath.GlasbyA

open OpenMath.Glasby

end OpenMath.GlasbyA

end

section

noncomputable section

namespace OpenMath.GlasbyA

open OpenMath.Glasby

def denominatorIncrement (l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  denominator l a (r + 1) - denominator l a r

theorem term_row_mono (r l : ℕ) (a : ℝ) (ha : 0 ≤ a) (i : ℕ) :
    term r l a i ≤ term (r + 1) l a i := by
  unfold term
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg ha i)
  exact_mod_cast Nat.choose_le_succ r i

theorem denominatorIncrement_pos (l : ℕ) (a : ℝ) (ha : 0 < a) (r : ℕ) :
    0 < denominatorIncrement l a r := by
  apply sub_pos.mpr
  calc
    denominator l a r = ∑ i ∈ Finset.range (r + 1), term r l a i := rfl
    _ ≤ ∑ i ∈ Finset.range (r + 1), term (r + 1) l a i := by
      exact Finset.sum_le_sum (fun i _ => term_row_mono r l a ha.le i)
    _ < (∑ i ∈ Finset.range (r + 1), term (r + 1) l a i) +
        term (r + 1) l a (r + 1) :=
      lt_add_of_pos_right _ (term_pos_of_le (r + 1) l a ha le_rfl)
    _ = denominator l a (r + 1) := by
      symm
      exact Finset.sum_range_succ _ _

end OpenMath.GlasbyA

end

end

section

noncomputable section

namespace OpenMath.GlasbyA

open OpenMath.Glasby

def scaledPrefix (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  numerator m l a r / (((r : ℝ) + 1) ^ l * term m l a (r + 1))

def scaledGrowth (l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  ((r : ℝ) + 1) ^ l * denominatorIncrement l a r / denominator l a r

def crossingStatistic (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  scaledPrefix m l a r * scaledGrowth l a r

theorem term_adjacent_scaled (m l : ℕ) (a : ℝ) (i : ℕ) :
    ((i : ℝ) + 1) ^ l * term m l a (i + 1) =
      (a * ((m - i : ℕ) : ℝ)) ^ l * term m l a i := by
  have hc : (m.choose (i + 1) : ℝ) * ((i : ℝ) + 1) =
      (m.choose i : ℝ) * ((m - i : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq m i
  unfold term
  rw [← mul_pow, ← mul_pow]
  congr 1
  calc
    ((i : ℝ) + 1) * ((m.choose (i + 1) : ℝ) * a ^ (i + 1)) =
        ((m.choose (i + 1) : ℝ) * ((i : ℝ) + 1)) * (a ^ i * a) := by
      rw [pow_succ]
      ring
    _ = (a * ((m - i : ℕ) : ℝ)) * ((m.choose i : ℝ) * a ^ i) := by
      rw [hc]
      ring

theorem term_prefix_shift_bound (m l s : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (i : ℕ) (hi : i < s) :
    (a * ((m - s : ℕ) : ℝ)) ^ l * term m l a i ≤
      (s : ℝ) ^ l * term m l a (i + 1) := by
  have hnat : m.choose i * (m - s) ≤ s * m.choose (i + 1) := by
    calc
      m.choose i * (m - s) ≤ m.choose i * (m - i) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = m.choose (i + 1) * (i + 1) := (Nat.choose_succ_right_eq m i).symm
      _ ≤ s * m.choose (i + 1) := by
        simpa only [Nat.mul_comm] using
          (Nat.mul_le_mul_left (m.choose (i + 1)) (show i + 1 ≤ s by omega))
  have hc : (m.choose i : ℝ) * ((m - s : ℕ) : ℝ) ≤
      (s : ℝ) * (m.choose (i + 1) : ℝ) := by
    exact_mod_cast hnat
  have hbase :
      (a * ((m - s : ℕ) : ℝ)) * ((m.choose i : ℝ) * a ^ i) ≤
        (s : ℝ) * ((m.choose (i + 1) : ℝ) * a ^ (i + 1)) := by
    calc
      _ = ((m.choose i : ℝ) * ((m - s : ℕ) : ℝ)) * a ^ (i + 1) := by
        rw [pow_succ]
        ring
      _ ≤ ((s : ℝ) * (m.choose (i + 1) : ℝ)) * a ^ (i + 1) :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg ha (i + 1))
      _ = _ := by ring
  have hpow := pow_le_pow_left₀ (by positivity) hbase l
  simpa only [mul_pow, term] using hpow

theorem numerator_prefix_shift_bound (m l s : ℕ) (hs : 1 ≤ s)
    (a : ℝ) (ha : 0 ≤ a) :
    (a * ((m - s : ℕ) : ℝ)) ^ l * numerator m l a (s - 1) ≤
      (s : ℝ) ^ l * numerator m l a s := by
  have hsum :
      (a * ((m - s : ℕ) : ℝ)) ^ l * numerator m l a (s - 1) ≤
        (s : ℝ) ^ l * ∑ i ∈ Finset.range s, term m l a (i + 1) := by
    rw [numerator, Nat.sub_add_cancel hs, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi =>
      term_prefix_shift_bound m l s a ha i (Finset.mem_range.mp hi))
  have hshift : (∑ i ∈ Finset.range s, term m l a (i + 1)) + 1 =
      numerator m l a s := by
    simpa only [numerator, term_zero] using
      (Finset.sum_range_succ' (fun i => term m l a i) s).symm
  exact hsum.trans (mul_le_mul_of_nonneg_left (by linarith [hshift]) (by positivity))

theorem scaledPrefix_pos (m l : ℕ) (a : ℝ) (ha : 0 < a) (r : ℕ) (hr : r < m) :
    0 < scaledPrefix m l a r := by
  have hu := term_pos_of_le m l a ha (show r + 1 ≤ m by omega)
  have hN : 0 < numerator m l a r :=
    lt_of_lt_of_le (by norm_num) (numerator_ge_one m l a ha.le r)
  exact div_pos hN (mul_pos (by positivity) hu)

theorem scaledPrefix_succ_le (m l : ℕ) (a : ℝ) (ha : 0 < a)
    (r : ℕ) (hr : r + 1 < m) :
    scaledPrefix m l a r ≤ scaledPrefix m l a (r + 1) := by
  have hu := term_pos_of_le m l a ha (show r + 1 ≤ m by omega)
  have hv := term_pos_of_le m l a ha (show r + 1 + 1 ≤ m by omega)
  have hprefix := numerator_prefix_shift_bound m l (r + 1) (by omega) a ha.le
  simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_one] at hprefix
  have hterm := term_adjacent_scaled m l a (r + 1)
  unfold scaledPrefix
  apply (div_le_div_iff₀ (mul_pos (by positivity) hu)
    (mul_pos (by positivity) hv)).2
  rw [hterm]
  have hmul := mul_le_mul_of_nonneg_right hprefix hu.le
  nlinarith only [hmul]

theorem scaledGrowth_pos (l : ℕ) (a : ℝ) (ha : 0 < a) (r : ℕ) :
    0 < scaledGrowth l a r := by
  exact div_pos (mul_pos (by positivity) (denominatorIncrement_pos l a ha r))
    (denominator_pos l a ha.le r)

theorem scaledGrowth_succ_le (l : ℕ) (a : ℝ) (ha : 0 < a)
    (hP : ∀ r : ℕ, 1 ≤ r → 0 ≤ strongIncrementP r l a) (r : ℕ) :
    scaledGrowth l a r ≤ scaledGrowth l a (r + 1) := by
  unfold scaledGrowth
  apply (div_le_div_iff₀ (denominator_pos l a ha.le r)
    (denominator_pos l a ha.le (r + 1))).2
  have hp := hP (r + 1) (by omega)
  unfold strongIncrementP at hp
  unfold denominatorIncrement
  simpa only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_one] using
    (sub_nonneg.mp hp)

theorem crossingStatistic_succ_le (m l : ℕ) (a : ℝ) (ha : 0 < a)
    (hP : ∀ r : ℕ, 1 ≤ r → 0 ≤ strongIncrementP r l a)
    (r : ℕ) (hr : r + 1 < m) :
    crossingStatistic m l a r ≤ crossingStatistic m l a (r + 1) := by
  exact mul_le_mul (scaledPrefix_succ_le m l a ha r hr)
    (scaledGrowth_succ_le l a ha hP r) (scaledGrowth_pos l a ha r).le
    (scaledPrefix_pos m l a ha (r + 1) hr).le

theorem crossingStatistic_eq (m l : ℕ) (a : ℝ) (ha : 0 < a)
    (r : ℕ) (hr : r < m) :
    crossingStatistic m l a r =
      numerator m l a r * denominatorIncrement l a r /
        (denominator l a r * term m l a (r + 1)) := by
  have hu := (term_pos_of_le m l a ha (show r + 1 ≤ m by omega)).ne'
  have hd := (denominator_pos l a ha.le r).ne'
  have hc : ((r : ℝ) + 1) ^ l ≠ 0 := by positivity
  unfold crossingStatistic scaledPrefix scaledGrowth
  field_simp [hu, hd, hc]

theorem ratio_drop_iff_crossingStatistic (m l : ℕ) (a : ℝ) (ha : 0 < a)
    (r : ℕ) (hr : r < m) :
    ratio m l a (r + 1) < ratio m l a r ↔ 1 < crossingStatistic m l a r := by
  have hu := term_pos_of_le m l a ha (show r + 1 ≤ m by omega)
  have hd := denominator_pos l a ha.le r
  have he := denominator_pos l a ha.le (r + 1)
  rw [crossingStatistic_eq m l a ha r hr]
  simp only [ratio]
  rw [numerator_succ, div_lt_div_iff₀ he hd,
    lt_div_iff₀ (mul_pos hd hu)]
  unfold denominatorIncrement
  constructor <;> intro h <;> nlinarith

private theorem sufficient_interval_mono (g : ℕ → ℝ) (hi : ℕ)
    (hstep : ∀ r : ℕ, r < hi → g r ≤ g (r + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ hi) : g i ≤ g j := by
  revert hj
  induction j, hij using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ j hij ih =>
      intro hj
      exact (ih (by omega)).trans (hstep j (by omega))

theorem ratio_unimodal_of_strongIncrementP (m l : ℕ) (a : ℝ) (ha : 0 < a)
    (hP : ∀ r : ℕ, 1 ≤ r → 0 ≤ strongIncrementP r l a) :
    UnimodalThrough (ratio m l a) m := by
  apply unimodal_of_no_recovery (ratio m l a) m
  intro i j hij hjm hdrop
  have hi : i < m := hij.trans hjm
  have hKi : 1 < crossingStatistic m l a i :=
    (ratio_drop_iff_crossingStatistic m l a ha i hi).mp hdrop
  have hKij : crossingStatistic m l a i ≤ crossingStatistic m l a j :=
    sufficient_interval_mono (crossingStatistic m l a) (m - 1)
      (fun r hr => crossingStatistic_succ_le m l a ha hP r (by omega))
      hij.le (by omega)
  exact ((ratio_drop_iff_crossingStatistic m l a ha j hjm).mpr (hKi.trans_le hKij)).le

theorem conjectureA_of_strongIncrementP
    (hP : ∀ l : ℕ, 1 ≤ l → ∀ a : ℝ, 0 < a → ∀ r : ℕ, 1 ≤ r →
      0 ≤ strongIncrementP r l a) : ConjectureA := by
  intro m l _ hl a ha
  exact ratio_unimodal_of_strongIncrementP m l a ha (hP l hl a ha)

end OpenMath.GlasbyA

end

end

section

namespace OpenMath.GlasbyA

open OpenMath.Glasby

theorem byun_poznanovic_conjecture_a : ConjectureA := by
  apply conjectureA_of_strongIncrementP
  intro l hl a ha r hr
  exact strongIncrementP_nonneg r l hr hl a ha.le

end OpenMath.GlasbyA

end

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1.H1 := by
  intro m l a hm hl ha
  obtain ⟨j, hj, h1, h2⟩ :=
    OpenMath.GlasbyA.byun_poznanovic_conjecture_a m l hm hl (a : ℝ) (by exact_mod_cast ha)
  exact ⟨j, hj, h1, h2⟩
