import OMAStatements.S_mo_490214
import Mathlib.NumberTheory.ZetaValues

-- Reduction mo-490214.R1 of MathOverflow 490214: Conjecture about gcd of Faulhaber's Polynomials.
-- Credit: @mwiederrecht
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Algebraic reduction of the Faulhaber polynomial GCD conjecture (MO 490214)

We prove unconditionally:
1. Exact closed forms for `faulhaber 1`, `faulhaber 2`, `faulhaber 3`, `faulhaber 9`, `faulhaber 10`.
2. Universal divisibility lower bounds:
   - `faulhaber 1 ∣ faulhaber k` for all `k ≥ 1` (vanishing at `0` and `-1`),
   - `faulhaber 2 ∣ faulhaber k` for all even `k ≥ 2` (vanishing at `-1/2` by reflection symmetry),
   - `faulhaber 3 ∣ faulhaber k` for all odd `k ≥ 3` (double roots at `0` and `-1` via `B_k = 0`).
3. Nonvanishing of even Bernoulli numbers `bernoulli (2 * r) ≠ 0` (`r ≥ 1`) from `hasSum_zeta_nat`,
   which unconditionally resolves **all** pairs with `m = 2` or `m = 3` (and symmetrically `n = 2` or
   `n = 3`) in both same-parity and mixed-parity regimes.
4. Unconditional resolution of the unique exceptional pair `(9, 10)` (and `(10, 9)`) via explicit
   factorization by `X * (X + 1) * (X ^ 2 + X - 1)` and an explicit Bézout witness `u * Q₉ + v * Q₁₀ = 1`.
5. Symmetry reduction to `m < n`, leaving three clean, independent coprimality hypotheses for the
   reduced Faulhaber quotients with `m ≥ 4`:
   - `H1`: odd–odd pairs (`3 < m < n`),
   - `H2`: even–even pairs (`2 < m < n`),
   - `H3`: mixed-parity pairs (`3 < m < n`, `(m, n) ≠ (9, 10)`).
-/

namespace OMA.R_mo_490214_R1

open Polynomial OMA.S_mo_490214

/-- Odd–odd reduced Faulhaber quotients are coprime for `3 < m < n`. -/
def H1 : Prop :=
  ∀ m n : ℕ, 3 < m → m < n → m % 2 = 1 → n % 2 = 1 →
    IsCoprime (faulhaber m / faulhaber 3) (faulhaber n / faulhaber 3)

/-- Even–even reduced Faulhaber quotients are coprime for `2 < m < n`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 2 < m → m < n → m % 2 = 0 → n % 2 = 0 →
    IsCoprime (faulhaber m / faulhaber 2) (faulhaber n / faulhaber 2)

/-- Mixed-parity reduced Faulhaber quotients are coprime for `3 < m < n`, `(m, n) ≠ (9, 10)`. -/
def H3 : Prop :=
  ∀ m n : ℕ, 3 < m → m < n → m % 2 ≠ n % 2 → ¬ (m = 9 ∧ n = 10) →
    IsCoprime (faulhaber m / faulhaber 1) (faulhaber n / faulhaber 1)

/-! ### Basic Bernoulli number evaluations and nonvanishing -/

lemma bernoulli_eq_bernoulli'_of_ne_one {k : ℕ} (hk : k ≠ 1) :
    _root_.bernoulli k = bernoulli' k := by
  rw [_root_.bernoulli]
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | hodd
  · simp
  · have hgt : 1 < k := by
      rcases hodd with ⟨r, rfl⟩
      omega
    rw [bernoulli'_eq_zero_of_odd hodd hgt, mul_zero]

lemma bernoulli_two_mul_ne_zero {r : ℕ} (hr : r ≠ 0) : _root_.bernoulli (2 * r) ≠ 0 := by
  intro hzero
  have hsum := hasSum_zeta_nat hr
  rw [hzero] at hsum
  simp only [Rat.cast_zero, mul_zero, zero_div] at hsum
  have hle : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ (2 * r) ≤ 0 := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.le_tsum 1 (fun n _ => by positivity)
  norm_num at hle

lemma bernoulli_four : _root_.bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three]
  norm_num [Nat.choose]

lemma bernoulli_five : _root_.bernoulli 5 = 0 :=
  bernoulli_eq_zero_of_odd ⟨2, by omega⟩ (by decide)

lemma bernoulli_six : _root_.bernoulli 6 = 1 / 42 := by
  have h4 : bernoulli' 4 = -1 / 30 :=
    (bernoulli_eq_bernoulli'_of_ne_one (by decide)).symm.trans bernoulli_four
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd ⟨2, by omega⟩ (by decide)
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three, h4, h5]
  norm_num [Nat.choose]

lemma bernoulli_seven : _root_.bernoulli 7 = 0 :=
  bernoulli_eq_zero_of_odd ⟨3, by omega⟩ (by decide)

lemma bernoulli_eight : _root_.bernoulli 8 = -1 / 30 := by
  have h4 : bernoulli' 4 = -1 / 30 :=
    (bernoulli_eq_bernoulli'_of_ne_one (by decide)).symm.trans bernoulli_four
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd ⟨2, by omega⟩ (by decide)
  have h6 : bernoulli' 6 = 1 / 42 :=
    (bernoulli_eq_bernoulli'_of_ne_one (by decide)).symm.trans bernoulli_six
  have h7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd ⟨3, by omega⟩ (by decide)
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three, h4, h5, h6, h7]
  norm_num [Nat.choose]

lemma bernoulli_nine : _root_.bernoulli 9 = 0 :=
  bernoulli_eq_zero_of_odd ⟨4, by omega⟩ (by decide)

lemma bernoulli_ten : _root_.bernoulli 10 = 5 / 66 := by
  have h4 : bernoulli' 4 = -1 / 30 :=
    (bernoulli_eq_bernoulli'_of_ne_one (by decide)).symm.trans bernoulli_four
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd ⟨2, by omega⟩ (by decide)
  have h6 : bernoulli' 6 = 1 / 42 :=
    (bernoulli_eq_bernoulli'_of_ne_one (by decide)).symm.trans bernoulli_six
  have h7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd ⟨3, by omega⟩ (by decide)
  have h8 : bernoulli' 8 = -1 / 30 :=
    (bernoulli_eq_bernoulli'_of_ne_one (by decide)).symm.trans bernoulli_eight
  have h9 : bernoulli' 9 = 0 := bernoulli'_eq_zero_of_odd ⟨4, by omega⟩ (by decide)
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three, h4, h5, h6, h7, h8, h9]
  norm_num [Nat.choose]

lemma bernoulli_eleven : _root_.bernoulli 11 = 0 :=
  bernoulli_eq_zero_of_odd ⟨5, by omega⟩ (by decide)

/-! ### Closed forms for small Faulhaber polynomials -/

lemma cancel_C_mul {c : ℚ} (hc : c ≠ 0) {p q : ℚ[X]} (h : C c * p = C c * q) : p = q := by
  have h1 : C c⁻¹ * (C c * p) = C c⁻¹ * (C c * q) := congrArg (C c⁻¹ * ·) h
  simpa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc] using h1

lemma faulhaber_one : faulhaber 1 = C (1 / 2 : ℚ) * (X * (X + 1)) := by
  unfold faulhaber
  rw [Polynomial.bernoulli_eval_one, Polynomial.bernoulli_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← C_mul_X_pow_eq_monomial]
  norm_num [Nat.choose, bernoulli'_two, _root_.bernoulli_zero, _root_.bernoulli_one,
    _root_.bernoulli_two]
  apply cancel_C_mul (c := 2) (by norm_num)
  have hc : ∀ (a b : ℚ), C a * C b = C (a * b) := fun a b => (map_mul C a b).symm
  simp only [mul_add, mul_sub, mul_neg, ← mul_assoc, hc]
  norm_num
  ring

lemma faulhaber_two : faulhaber 2 = C (1 / 6 : ℚ) * (X * (X + 1) * (2 * X + 1)) := by
  unfold faulhaber
  rw [Polynomial.bernoulli_eval_one, Polynomial.bernoulli_def]
  have h3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, by omega⟩ (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← C_mul_X_pow_eq_monomial]
  norm_num [Nat.choose, bernoulli'_three, _root_.bernoulli_zero, _root_.bernoulli_one,
    _root_.bernoulli_two, h3]
  apply cancel_C_mul (c := 6) (by norm_num)
  have hc : ∀ (a b : ℚ), C a * C b = C (a * b) := fun a b => (map_mul C a b).symm
  simp only [mul_add, mul_neg, ← mul_assoc, hc]
  norm_num
  simp only [map_ofNat]
  ring

lemma faulhaber_three : faulhaber 3 = C (1 / 4 : ℚ) * (X ^ 2 * (X + 1) ^ 2) := by
  unfold faulhaber
  rw [Polynomial.bernoulli_eval_one, Polynomial.bernoulli_def]
  have h3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, by omega⟩ (by decide)
  have h4' : bernoulli' 4 = -1 / 30 :=
    (bernoulli_eq_bernoulli'_of_ne_one (by decide)).symm.trans bernoulli_four
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← C_mul_X_pow_eq_monomial]
  norm_num [Nat.choose, h4', _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two,
    h3, bernoulli_four]
  apply cancel_C_mul (c := 4) (by norm_num)
  have hc : ∀ (a b : ℚ), C a * C b = C (a * b) := fun a b => (map_mul C a b).symm
  simp only [mul_add, mul_neg, ← mul_assoc, hc]
  norm_num
  simp only [map_ofNat]
  ring

lemma faulhaber_one_ne_zero : faulhaber 1 ≠ 0 := by
  intro h
  have h1 := congrArg (fun p => p.eval 1) h
  rw [faulhaber_one] at h1
  norm_num at h1

/-! ### Evaluations, derivatives, and universal divisibility lower bounds -/

lemma faulhaber_eval_zero (k : ℕ) : (faulhaber k).eval 0 = 0 := by
  unfold faulhaber
  simp [Polynomial.eval_comp]

lemma faulhaber_eval_neg_one {k : ℕ} (hk : 1 ≤ k) : (faulhaber k).eval (-1) = 0 := by
  unfold faulhaber
  simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one,
    neg_add_cancel, Polynomial.bernoulli_eval_zero, Polynomial.bernoulli_eval_one]
  rw [bernoulli_eq_bernoulli'_of_ne_one (k := k + 1) (by omega)]
  simp

lemma faulhaber_eval_neg_half_of_even {k : ℕ} (hk : 2 ≤ k) (heven : k % 2 = 0) :
    (faulhaber k).eval (-1 / 2) = 0 := by
  unfold faulhaber
  have hodd : Odd (k + 1) := ⟨k / 2, by omega⟩
  have h1 : (Polynomial.bernoulli (k + 1)).eval 1 = 0 := by
    rw [Polynomial.bernoulli_eval_one]
    exact bernoulli'_eq_zero_of_odd hodd (by omega)
  have hhalf : (Polynomial.bernoulli (k + 1)).eval (1 / 2 : ℚ) = 0 := by
    have hsym := Polynomial.bernoulli_eval_one_sub (k + 1) (1 / 2 : ℚ)
    have h1sub : (1 : ℚ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1sub, hodd.neg_one_pow] at hsym
    linarith
  simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one, h1, sub_zero]
  have hadd : (-1 / 2 : ℚ) + 1 = 1 / 2 := by norm_num
  rw [hadd, hhalf, mul_zero]

lemma faulhaber_eval_neg_half_ne_zero_of_odd {k : ℕ} (hk : 1 ≤ k) (hodd : k % 2 = 1) :
    (faulhaber k).eval (-1 / 2) ≠ 0 := by
  unfold faulhaber
  have hev : k + 1 = 2 * (k / 2 + 1) := by omega
  have hbne : _root_.bernoulli (k + 1) ≠ 0 := by
    rw [hev]
    exact bernoulli_two_mul_ne_zero (by omega)
  have h1 : (Polynomial.bernoulli (k + 1)).eval 1 = _root_.bernoulli (k + 1) := by
    rw [Polynomial.bernoulli_eval_one, bernoulli_eq_bernoulli'_of_ne_one (k := k + 1) (by omega)]
  have hhalf_R : (((Polynomial.bernoulli (k + 1)).eval (1 / 2 : ℚ) : ℚ) : ℝ) =
      (2 / (2 : ℝ) ^ (k + 1) - 1) * (_root_.bernoulli (k + 1) : ℝ) := by
    have hbf := bernoulliFun_eval_half (k + 1)
    rw [bernoulliFun] at hbf
    have hev_map : (((Polynomial.bernoulli (k + 1)).eval (1 / 2 : ℚ) : ℚ) : ℝ) =
        ((Polynomial.bernoulli (k + 1)).map (algebraMap ℚ ℝ)).eval (2⁻¹ : ℝ) := by
      have hm := Polynomial.eval_map_apply (f := algebraMap ℚ ℝ)
        (p := Polynomial.bernoulli (k + 1)) (x := (2⁻¹ : ℚ))
      simpa [one_div] using hm.symm
    rw [hev_map]
    exact hbf
  have hhalf : (Polynomial.bernoulli (k + 1)).eval (1 / 2 : ℚ) =
      (2 / (2 : ℚ) ^ (k + 1) - 1) * _root_.bernoulli (k + 1) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact hhalf_R
  simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one]
  have hadd : (-1 / 2 : ℚ) + 1 = 1 / 2 := by norm_num
  rw [hadd, hhalf, h1]
  have hcoeff : ((k + 1 : ℕ) : ℚ)⁻¹ ≠ 0 := by positivity
  have hpow : (2 : ℚ) / (2 : ℚ) ^ (k + 1) - 2 ≠ 0 := by
    have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ (k + 1) := by
      have h2 : 2 ≤ k + 1 := by omega
      calc (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
        _ ≤ (2 : ℚ) ^ (k + 1) := by exact_mod_cast Nat.pow_le_pow_right (by decide) h2
    have hlt : (2 : ℚ) / (2 : ℚ) ^ (k + 1) ≤ 2 / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4
    linarith
  have hdiff : (2 / (2 : ℚ) ^ (k + 1) - 1) * _root_.bernoulli (k + 1) - _root_.bernoulli (k + 1) =
      (2 / (2 : ℚ) ^ (k + 1) - 2) * _root_.bernoulli (k + 1) := by ring
  rw [hdiff]
  exact mul_ne_zero hcoeff (mul_ne_zero hpow hbne)

lemma derivative_faulhaber (k : ℕ) :
    Polynomial.derivative (faulhaber k) = (Polynomial.bernoulli k).comp (X + 1) := by
  unfold faulhaber
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_comp, Polynomial.derivative_bernoulli_add_one]
  have hd : Polynomial.derivative (X + 1 : ℚ[X]) = 1 := by simp
  rw [hd, one_mul, Polynomial.mul_comp]
  have hcomp : ((↑k + 1 : ℚ[X]).comp (X + 1)) = C (((k + 1 : ℕ) : ℚ)) := by
    simp
  rw [hcomp, ← mul_assoc, ← map_mul]
  have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ hne, map_one, one_mul]

lemma dvd_sq_of_eval_zero {p : ℚ[X]} {a : ℚ} (h0 : p.eval a = 0)
    (h1 : (Polynomial.derivative p).eval a = 0) : (X - C a) ^ 2 ∣ p := by
  have hd1 : X - C a ∣ p := Polynomial.dvd_iff_isRoot.mpr h0
  obtain ⟨q, rfl⟩ := hd1
  have hderiv : Polynomial.derivative ((X - C a) * q) = q + (X - C a) * Polynomial.derivative q := by
    simp [Polynomial.derivative_mul]
  rw [hderiv, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at h1
  obtain ⟨r, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr h1
  refine ⟨r, by ring⟩

lemma faulhaber_one_dvd {k : ℕ} (hk : 1 ≤ k) : faulhaber 1 ∣ faulhaber k := by
  rw [faulhaber_one]
  have hX : X ∣ faulhaber k := by
    simpa using Polynomial.dvd_iff_isRoot.mpr (faulhaber_eval_zero k)
  have hX1 : X + 1 ∣ faulhaber k := by
    have := Polynomial.dvd_iff_isRoot.mpr (faulhaber_eval_neg_one (k := k) hk)
    simpa [sub_neg_eq_add] using this
  have hcop : IsCoprime (X : ℚ[X]) (X + 1) := ⟨-1, 1, by ring⟩
  have hprod : X * (X + 1) ∣ faulhaber k := hcop.mul_dvd hX hX1
  obtain ⟨q, hq⟩ := hprod
  refine ⟨C (2 : ℚ) * q, ?_⟩
  rw [hq]
  have h2 : C (1 / 2 : ℚ) * C (2 : ℚ) = 1 := by rw [← map_mul]; norm_num
  calc X * (X + 1) * q = (C (1 / 2 : ℚ) * C (2 : ℚ)) * (X * (X + 1) * q) := by rw [h2, one_mul]
    _ = C (1 / 2 : ℚ) * (X * (X + 1)) * (C (2 : ℚ) * q) := by ring

lemma faulhaber_two_dvd_of_even {k : ℕ} (hk : 2 ≤ k) (heven : k % 2 = 0) :
    faulhaber 2 ∣ faulhaber k := by
  rw [faulhaber_two]
  have hX : X ∣ faulhaber k := by
    simpa using Polynomial.dvd_iff_isRoot.mpr (faulhaber_eval_zero k)
  have hX1 : X + 1 ∣ faulhaber k := by
    have := Polynomial.dvd_iff_isRoot.mpr (faulhaber_eval_neg_one (k := k) (by omega))
    simpa [sub_neg_eq_add] using this
  have h2X1 : 2 * X + 1 ∣ faulhaber k := by
    have hroot := Polynomial.dvd_iff_isRoot.mpr (faulhaber_eval_neg_half_of_even hk heven)
    obtain ⟨q, hq⟩ := hroot
    refine ⟨C (1 / 2 : ℚ) * q, ?_⟩
    rw [hq]
    have hlin : (2 * X + 1 : ℚ[X]) * C (1 / 2 : ℚ) = X - C (-1 / 2 : ℚ) := by
      apply cancel_C_mul (c := 2) (by norm_num)
      have hc1 : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by rw [← map_mul]; norm_num
      have hc2 : C (2 : ℚ) * C (-1 / 2 : ℚ) = -1 := by rw [← map_mul]; norm_num
      have h2 : C (2 : ℚ) = 2 := by simp only [map_ofNat]
      calc C (2 : ℚ) * ((2 * X + 1) * C (1 / 2 : ℚ))
          = (2 * X + 1) * (C (2 : ℚ) * C (1 / 2 : ℚ)) := by ring
        _ = 2 * X + 1 := by rw [hc1, mul_one]
        _ = C (2 : ℚ) * X - C (2 : ℚ) * C (-1 / 2 : ℚ) := by rw [hc2, h2]; ring
        _ = C (2 : ℚ) * (X - C (-1 / 2 : ℚ)) := by ring
    calc (X - C (-1 / 2 : ℚ)) * q = ((2 * X + 1) * C (1 / 2 : ℚ)) * q := by rw [hlin]
      _ = (2 * X + 1) * (C (1 / 2 : ℚ) * q) := by ring
  have hcop1 : IsCoprime (X : ℚ[X]) (X + 1) := ⟨-1, 1, by ring⟩
  have hcop2 : IsCoprime (X * (X + 1) : ℚ[X]) (2 * X + 1) := ⟨-4, 2 * X + 1, by ring⟩
  have hprod : X * (X + 1) * (2 * X + 1) ∣ faulhaber k :=
    hcop2.mul_dvd (hcop1.mul_dvd hX hX1) h2X1
  obtain ⟨q, hq⟩ := hprod
  refine ⟨C (6 : ℚ) * q, ?_⟩
  rw [hq]
  have h6 : C (1 / 6 : ℚ) * C (6 : ℚ) = 1 := by rw [← map_mul]; norm_num
  calc X * (X + 1) * (2 * X + 1) * q
      = (C (1 / 6 : ℚ) * C (6 : ℚ)) * (X * (X + 1) * (2 * X + 1) * q) := by rw [h6, one_mul]
    _ = C (1 / 6 : ℚ) * (X * (X + 1) * (2 * X + 1)) * (C (6 : ℚ) * q) := by ring

lemma faulhaber_three_dvd_of_odd {k : ℕ} (hk : 3 ≤ k) (hodd : k % 2 = 1) :
    faulhaber 3 ∣ faulhaber k := by
  rw [faulhaber_three]
  have hodd' : Odd k := ⟨k / 2, by omega⟩
  have hd0 : (Polynomial.derivative (faulhaber k)).eval 0 = 0 := by
    rw [derivative_faulhaber]
    simp only [eval_comp, eval_add, eval_X, eval_one, zero_add, Polynomial.bernoulli_eval_one]
    exact bernoulli'_eq_zero_of_odd hodd' (by omega)
  have hd1 : (Polynomial.derivative (faulhaber k)).eval (-1) = 0 := by
    rw [derivative_faulhaber]
    simp only [eval_comp, eval_add, eval_X, eval_one, neg_add_cancel, Polynomial.bernoulli_eval_zero]
    exact bernoulli_eq_zero_of_odd hodd' (by omega)
  have hX2 : X ^ 2 ∣ faulhaber k := by
    simpa using dvd_sq_of_eval_zero (faulhaber_eval_zero k) hd0
  have hX12 : (X + 1) ^ 2 ∣ faulhaber k := by
    have := dvd_sq_of_eval_zero (faulhaber_eval_neg_one (k := k) (by omega)) hd1
    simpa [sub_neg_eq_add] using this
  have hcop : IsCoprime (X ^ 2 : ℚ[X]) ((X + 1) ^ 2) :=
    (show IsCoprime (X : ℚ[X]) (X + 1) from ⟨-1, 1, by ring⟩).pow
  have hprod : X ^ 2 * (X + 1) ^ 2 ∣ faulhaber k := hcop.mul_dvd hX2 hX12
  obtain ⟨q, hq⟩ := hprod
  refine ⟨C (4 : ℚ) * q, ?_⟩
  rw [hq]
  have h4 : C (1 / 4 : ℚ) * C (4 : ℚ) = 1 := by rw [← map_mul]; norm_num
  calc X ^ 2 * (X + 1) ^ 2 * q
      = (C (1 / 4 : ℚ) * C (4 : ℚ)) * (X ^ 2 * (X + 1) ^ 2 * q) := by rw [h4, one_mul]
    _ = C (1 / 4 : ℚ) * (X ^ 2 * (X + 1) ^ 2) * (C (4 : ℚ) * q) := by ring

/-! ### Associated GCD helper from quotient coprimality -/

lemma associated_gcd_of_dvd_and_coprime {a b d : ℚ[X]} (ha : d ∣ a) (hb : d ∣ b)
    (hcop : IsCoprime (a / d) (b / d)) : Associated (gcd a b) d := by
  by_cases hd0 : d = 0
  · subst hd0
    have ha0 : a = 0 := zero_dvd_iff.mp ha
    have hb0 : b = 0 := zero_dvd_iff.mp hb
    subst ha0; subst hb0; simp
  · have hmul_a : d * (a / d) = a := EuclideanDomain.mul_div_cancel' hd0 ha
    have hmul_b : d * (b / d) = b := EuclideanDomain.mul_div_cancel' hd0 hb
    refine associated_of_dvd_dvd ?_ (dvd_gcd ha hb)
    obtain ⟨u, v, huv⟩ := hcop
    have hlin : d = u * a + v * b := by
      calc d = d * 1 := (mul_one d).symm
        _ = d * (u * (a / d) + v * (b / d)) := by rw [huv]
        _ = u * (d * (a / d)) + v * (d * (b / d)) := by ring
        _ = u * a + v * b := by rw [hmul_a, hmul_b]
    rw [hlin]
    exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left a b) u)
      (dvd_mul_of_dvd_right (gcd_dvd_right a b) v)

lemma associated_gcd_of_dvd {a b : ℚ[X]} (h : a ∣ b) : Associated (gcd a b) a :=
  associated_of_dvd_dvd (gcd_dvd_left a b) (dvd_gcd (dvd_refl a) h)

/-! ### Unconditional resolution of base cases `m = 2` and `m = 3` -/

lemma gcd_faulhaber_two_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    Associated (gcd (faulhaber 2) (faulhaber n)) (faulhaber 1) := by
  have hd2 : faulhaber 1 ∣ faulhaber 2 := faulhaber_one_dvd (by decide)
  have hdn : faulhaber 1 ∣ faulhaber n := faulhaber_one_dvd (by omega)
  apply associated_gcd_of_dvd_and_coprime hd2 hdn
  have hq2 : faulhaber 2 / faulhaber 1 = C (1 / 3 : ℚ) * (2 * X + 1) := by
    have hmul : faulhaber 1 * (C (1 / 3 : ℚ) * (2 * X + 1)) = faulhaber 2 := by
      rw [faulhaber_one, faulhaber_two]
      have hc : C (1 / 2 : ℚ) * C (1 / 3 : ℚ) = C (1 / 6 : ℚ) := by rw [← map_mul]; norm_num
      calc C (1 / 2 : ℚ) * (X * (X + 1)) * (C (1 / 3 : ℚ) * (2 * X + 1))
          = (C (1 / 2 : ℚ) * C (1 / 3 : ℚ)) * (X * (X + 1) * (2 * X + 1)) := by ring
        _ = C (1 / 6 : ℚ) * (X * (X + 1) * (2 * X + 1)) := by rw [hc]
    rw [← hmul, mul_div_cancel_left₀ _ faulhaber_one_ne_zero]
  rw [hq2]
  have hne : (faulhaber n / faulhaber 1).eval (-1 / 2) ≠ 0 := by
    intro h0
    have hfn := EuclideanDomain.mul_div_cancel' faulhaber_one_ne_zero hdn
    have hev := congrArg (fun p => p.eval (-1 / 2 : ℚ)) hfn
    rw [eval_mul, h0, mul_zero] at hev
    exact faulhaber_eval_neg_half_ne_zero_of_odd (by omega) hodd hev.symm
  have hcop_lin : IsCoprime (X - C (-1 / 2 : ℚ)) (faulhaber n / faulhaber 1) := by
    have hirr : Irreducible (X - C (-1 / 2 : ℚ)) := Polynomial.irreducible_X_sub_C (-1 / 2 : ℚ)
    exact hirr.coprime_iff_not_dvd.mpr (fun hd => hne (Polynomial.dvd_iff_isRoot.mp hd))
  have hmul_eq : C (1 / 3 : ℚ) * (2 * X + 1) = C (2 / 3 : ℚ) * (X - C (-1 / 2 : ℚ)) := by
    apply cancel_C_mul (c := 3) (by norm_num)
    have hc1 : C (3 : ℚ) * C (1 / 3 : ℚ) = 1 := by rw [← map_mul]; norm_num
    have hc2 : C (3 : ℚ) * C (2 / 3 : ℚ) = 2 := by rw [← map_mul]; norm_num; simp only [map_ofNat]
    have hc3 : (2 : ℚ[X]) * C (-1 / 2 : ℚ) = -1 := by
      rw [show (2 : ℚ[X]) = C (2 : ℚ) by simp only [map_ofNat], ← map_mul]; norm_num
    calc C (3 : ℚ) * (C (1 / 3 : ℚ) * (2 * X + 1))
        = (C (3 : ℚ) * C (1 / 3 : ℚ)) * (2 * X + 1) := by ring
      _ = 2 * X + 1 := by rw [hc1, one_mul]
      _ = 2 * X - 2 * C (-1 / 2 : ℚ) := by rw [hc3]; ring
      _ = 2 * (X - C (-1 / 2 : ℚ)) := by ring
      _ = (C (3 : ℚ) * C (2 / 3 : ℚ)) * (X - C (-1 / 2 : ℚ)) := by rw [hc2]
      _ = C (3 : ℚ) * (C (2 / 3 : ℚ) * (X - C (-1 / 2 : ℚ))) := by ring
  rw [hmul_eq]
  have hunit : IsCoprime (C (2 / 3 : ℚ)) (faulhaber n / faulhaber 1) :=
    ⟨C (3 / 2 : ℚ), 0, by rw [← map_mul]; norm_num⟩
  exact IsCoprime.mul_left hunit hcop_lin

lemma gcd_faulhaber_three_of_even {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    Associated (gcd (faulhaber 3) (faulhaber n)) (faulhaber 1) := by
  have hd3 : faulhaber 1 ∣ faulhaber 3 := faulhaber_one_dvd (by decide)
  have hdn : faulhaber 1 ∣ faulhaber n := faulhaber_one_dvd (by omega)
  apply associated_gcd_of_dvd_and_coprime hd3 hdn
  have hq3 : faulhaber 3 / faulhaber 1 = C (1 / 2 : ℚ) * (X * (X + 1)) := by
    have hmul : faulhaber 1 * (C (1 / 2 : ℚ) * (X * (X + 1))) = faulhaber 3 := by
      rw [faulhaber_one, faulhaber_three]
      have hc : C (1 / 2 : ℚ) * C (1 / 2 : ℚ) = C (1 / 4 : ℚ) := by rw [← map_mul]; norm_num
      calc C (1 / 2 : ℚ) * (X * (X + 1)) * (C (1 / 2 : ℚ) * (X * (X + 1)))
          = (C (1 / 2 : ℚ) * C (1 / 2 : ℚ)) * (X ^ 2 * (X + 1) ^ 2) := by ring
        _ = C (1 / 4 : ℚ) * (X ^ 2 * (X + 1) ^ 2) := by rw [hc]
    rw [← hmul, mul_div_cancel_left₀ _ faulhaber_one_ne_zero]
  rw [hq3]
  have hbne : _root_.bernoulli n ≠ 0 := by
    have hev : n = 2 * (n / 2) := by omega
    rw [hev]
    exact bernoulli_two_mul_ne_zero (by omega)
  have hfn := EuclideanDomain.mul_div_cancel' faulhaber_one_ne_zero hdn
  have hderiv_fn := congrArg Polynomial.derivative hfn
  rw [derivative_faulhaber, Polynomial.derivative_mul] at hderiv_fn
  have hf1_0 : (faulhaber 1).eval 0 = 0 := faulhaber_eval_zero 1
  have hf1_m1 : (faulhaber 1).eval (-1) = 0 := faulhaber_eval_neg_one (k := 1) (by decide)
  have hq_zero : (faulhaber n / faulhaber 1).eval 0 ≠ 0 := by
    intro h0
    have hev := congrArg (fun p => p.eval 0) hderiv_fn
    simp only [eval_add, eval_mul, eval_comp, eval_X, eval_one, zero_add,
      Polynomial.bernoulli_eval_one, hf1_0, h0, mul_zero, zero_mul, add_zero] at hev
    rw [← bernoulli_eq_bernoulli'_of_ne_one (k := n) (by omega)] at hev
    exact hbne hev.symm
  have hq_neg1 : (faulhaber n / faulhaber 1).eval (-1) ≠ 0 := by
    intro h0
    have hev := congrArg (fun p => p.eval (-1)) hderiv_fn
    simp only [eval_add, eval_mul, eval_comp, eval_X, eval_one, neg_add_cancel,
      Polynomial.bernoulli_eval_zero, hf1_m1, h0, mul_zero, zero_mul, add_zero] at hev
    exact hbne hev.symm
  have hcopX : IsCoprime (X : ℚ[X]) (faulhaber n / faulhaber 1) := by
    have hirr : Irreducible (X : ℚ[X]) := by simpa using Polynomial.irreducible_X_sub_C (0 : ℚ)
    exact hirr.coprime_iff_not_dvd.mpr (fun hd => hq_zero (Polynomial.dvd_iff_isRoot.mp
      (show X - C (0 : ℚ) ∣ faulhaber n / faulhaber 1 by simpa using hd)))
  have hcopX1 : IsCoprime (X + 1 : ℚ[X]) (faulhaber n / faulhaber 1) := by
    have hirr : Irreducible (X + 1 : ℚ[X]) := by
      simpa [sub_neg_eq_add] using Polynomial.irreducible_X_sub_C (-1 : ℚ)
    exact hirr.coprime_iff_not_dvd.mpr (fun hd => hq_neg1 (by
      exact Polynomial.dvd_iff_isRoot.mp (show X - C (-1 : ℚ) ∣ faulhaber n / faulhaber 1 by
        simpa [sub_neg_eq_add] using hd)))
  have hunit : IsCoprime (C (1 / 2 : ℚ)) (faulhaber n / faulhaber 1) :=
    ⟨C (2 : ℚ), 0, by rw [← map_mul]; norm_num⟩
  exact IsCoprime.mul_left hunit (hcopX.mul_left hcopX1)

/-! ### Unconditional resolution of the unique exceptional pair `(9, 10)` -/

lemma faulhaber_nine_eq :
    faulhaber 9 =
      (X * (X + 1) * (X ^ 2 + X - 1)) *
        (C (1 / 20 : ℚ) * (2 * X ^ 6 + 6 * X ^ 5 + 3 * X ^ 4 - 4 * X ^ 3 + 3 * X)) := by
  unfold faulhaber
  rw [Polynomial.bernoulli_eval_one, Polynomial.bernoulli_def]
  have h3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, by omega⟩ (by decide)
  have h10' : bernoulli' 10 = 5 / 66 :=
    (bernoulli_eq_bernoulli'_of_ne_one (by decide)).symm.trans bernoulli_ten
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← C_mul_X_pow_eq_monomial]
  norm_num [Nat.choose, h10', _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two,
    h3, bernoulli_four, bernoulli_five, bernoulli_six, bernoulli_seven, bernoulli_eight,
    bernoulli_nine, bernoulli_ten]
  apply cancel_C_mul (c := 20) (by norm_num)
  have hc : ∀ (a b : ℚ), C a * C b = C (a * b) := fun a b => (map_mul C a b).symm
  have h20 : C (20 : ℚ) * ((X * (X + 1) * (X ^ 2 + X - 1)) *
      (C (1 / 20 : ℚ) * (2 * X ^ 6 + 6 * X ^ 5 + 3 * X ^ 4 - 4 * X ^ 3 + 3 * X))) =
      (X * (X + 1) * (X ^ 2 + X - 1)) *
        (2 * X ^ 6 + 6 * X ^ 5 + 3 * X ^ 4 - 4 * X ^ 3 + 3 * X) := by
    have h1 : C (20 : ℚ) * C (1 / 20 : ℚ) = 1 := by rw [← map_mul]; norm_num
    calc C (20 : ℚ) * ((X * (X + 1) * (X ^ 2 + X - 1)) *
          (C (1 / 20 : ℚ) * (2 * X ^ 6 + 6 * X ^ 5 + 3 * X ^ 4 - 4 * X ^ 3 + 3 * X)))
        = (C (20 : ℚ) * C (1 / 20 : ℚ)) * ((X * (X + 1) * (X ^ 2 + X - 1)) *
          (2 * X ^ 6 + 6 * X ^ 5 + 3 * X ^ 4 - 4 * X ^ 3 + 3 * X)) := by ring
      _ = _ := by rw [h1, one_mul]
  rw [h20]
  simp only [mul_add, mul_sub, mul_neg, ← mul_assoc, hc]
  norm_num
  simp only [map_ofNat]
  ring

lemma faulhaber_ten_eq :
    faulhaber 10 =
      (X * (X + 1) * (X ^ 2 + X - 1)) *
        (C (1 / 66 : ℚ) *
          (6 * X ^ 7 + 21 * X ^ 6 + 13 * X ^ 5 - 20 * X ^ 4 - 5 * X ^ 3 + 23 * X ^ 2 - 5)) := by
  unfold faulhaber
  rw [Polynomial.bernoulli_eval_one, Polynomial.bernoulli_def]
  have h3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, by omega⟩ (by decide)
  have h11' : bernoulli' 11 = 0 := bernoulli'_eq_zero_of_odd ⟨5, by omega⟩ (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← C_mul_X_pow_eq_monomial]
  norm_num [Nat.choose, h11', _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two,
    h3, bernoulli_four, bernoulli_five, bernoulli_six, bernoulli_seven, bernoulli_eight,
    bernoulli_nine, bernoulli_ten, bernoulli_eleven]
  apply cancel_C_mul (c := 66) (by norm_num)
  have hc : ∀ (a b : ℚ), C a * C b = C (a * b) := fun a b => (map_mul C a b).symm
  have h66 : C (66 : ℚ) * ((X * (X + 1) * (X ^ 2 + X - 1)) *
      (C (1 / 66 : ℚ) *
        (6 * X ^ 7 + 21 * X ^ 6 + 13 * X ^ 5 - 20 * X ^ 4 - 5 * X ^ 3 + 23 * X ^ 2 - 5))) =
      (X * (X + 1) * (X ^ 2 + X - 1)) *
        (6 * X ^ 7 + 21 * X ^ 6 + 13 * X ^ 5 - 20 * X ^ 4 - 5 * X ^ 3 + 23 * X ^ 2 - 5) := by
    have h1 : C (66 : ℚ) * C (1 / 66 : ℚ) = 1 := by rw [← map_mul]; norm_num
    calc C (66 : ℚ) * ((X * (X + 1) * (X ^ 2 + X - 1)) *
          (C (1 / 66 : ℚ) *
            (6 * X ^ 7 + 21 * X ^ 6 + 13 * X ^ 5 - 20 * X ^ 4 - 5 * X ^ 3 + 23 * X ^ 2 - 5)))
        = (C (66 : ℚ) * C (1 / 66 : ℚ)) * ((X * (X + 1) * (X ^ 2 + X - 1)) *
          (6 * X ^ 7 + 21 * X ^ 6 + 13 * X ^ 5 - 20 * X ^ 4 - 5 * X ^ 3 + 23 * X ^ 2 - 5)) := by ring
      _ = _ := by rw [h1, one_mul]
  rw [h66]
  simp only [mul_add, mul_sub, mul_neg, ← mul_assoc, hc]
  norm_num
  simp only [map_ofNat]
  ring

lemma gcd_faulhaber_nine_ten :
    Associated (gcd (faulhaber 9) (faulhaber 10)) (X * (X + 1) * (X ^ 2 + X - 1)) := by
  let d : ℚ[X] := X * (X + 1) * (X ^ 2 + X - 1)
  let p9 : ℚ[X] := 2 * X ^ 6 + 6 * X ^ 5 + 3 * X ^ 4 - 4 * X ^ 3 + 3 * X
  let p10 : ℚ[X] := 6 * X ^ 7 + 21 * X ^ 6 + 13 * X ^ 5 - 20 * X ^ 4 - 5 * X ^ 3 + 23 * X ^ 2 - 5
  let u0 : ℚ[X] := 10848 * X ^ 6 + 32544 * X ^ 5 + 16904 * X ^ 4 - 20432 * X ^ 3 +
    10972 * X ^ 2 + 26612 * X - 6920
  let v0 : ℚ[X] := -59664 * X ^ 5 - 149160 * X ^ 4 - 68112 * X ^ 3 + 46992 * X ^ 2 -
    68508 * X - 47058
  let u : ℚ[X] := C (1 / 713 : ℚ) * u0
  let v : ℚ[X] := C (1 / 3565 : ℚ) * v0
  have h9 : faulhaber 9 = d * (C (1 / 20 : ℚ) * p9) := faulhaber_nine_eq
  have h10 : faulhaber 10 = d * (C (1 / 66 : ℚ) * p10) := faulhaber_ten_eq
  have hbez : u * (C (1 / 20 : ℚ) * p9) + v * (C (1 / 66 : ℚ) * p10) = 1 := by
    apply cancel_C_mul (c := 470580) (by norm_num)
    have hc1 : C (470580 : ℚ) * C (1 / 713 : ℚ) * C (1 / 20 : ℚ) = 33 := by
      rw [← map_mul, ← map_mul]; norm_num; simp only [map_ofNat]
    have hc2 : C (470580 : ℚ) * C (1 / 3565 : ℚ) * C (1 / 66 : ℚ) = 2 := by
      rw [← map_mul, ← map_mul]; norm_num; simp only [map_ofNat]
    have hc3 : C (470580 : ℚ) * 1 = 470580 := by rw [mul_one]; simp only [map_ofNat]
    have hmul : C (470580 : ℚ) * (u * (C (1 / 20 : ℚ) * p9) + v * (C (1 / 66 : ℚ) * p10)) =
        (C (470580 : ℚ) * C (1 / 713 : ℚ) * C (1 / 20 : ℚ)) * (u0 * p9) +
        (C (470580 : ℚ) * C (1 / 3565 : ℚ) * C (1 / 66 : ℚ)) * (v0 * p10) := by
      dsimp only [u, v]; ring
    rw [hmul, hc1, hc2, hc3]
    dsimp only [u0, v0, p9, p10]
    ring
  refine associated_of_dvd_dvd ?_ (dvd_gcd ⟨C (1 / 20 : ℚ) * p9, h9⟩ ⟨C (1 / 66 : ℚ) * p10, h10⟩)
  change gcd (faulhaber 9) (faulhaber 10) ∣ d
  have hlin : d = u * faulhaber 9 + v * faulhaber 10 := by
    rw [h9, h10]
    calc d = d * 1 := (mul_one d).symm
      _ = d * (u * (C (1 / 20 : ℚ) * p9) + v * (C (1 / 66 : ℚ) * p10)) := by rw [hbez]
      _ = u * (d * (C (1 / 20 : ℚ) * p9)) + v * (d * (C (1 / 66 : ℚ) * p10)) := by ring
  rw [hlin]
  exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left _ _) u)
    (dvd_mul_of_dvd_right (gcd_dvd_right _ _) v)

/-! ### Symmetry and main reduction -/

lemma expectedGcd_symm (m n : ℕ) : expectedGcd m n = expectedGcd n m := by
  unfold expectedGcd
  by_cases h1 : (m = 9 ∧ n = 10) ∨ (m = 10 ∧ n = 9)
  · have h2 : (n = 9 ∧ m = 10) ∨ (n = 10 ∧ m = 9) := by tauto
    rw [if_pos h1, if_pos h2]
  · have h2 : ¬ ((n = 9 ∧ m = 10) ∨ (n = 10 ∧ m = 9)) := by tauto
    rw [if_neg h1, if_neg h2]
    simp only [and_comm]

lemma main_lt (h1 : H1) (h2 : H2) (h3 : H3) {m n : ℕ} (hm : 1 < m) (hmn : m < n) :
    Associated (gcd (faulhaber m) (faulhaber n)) (expectedGcd m n) := by
  by_cases h910 : m = 9 ∧ n = 10
  · obtain ⟨rfl, rfl⟩ := h910
    simpa [expectedGcd] using gcd_faulhaber_nine_ten
  · have hnot910 : ¬ ((m = 9 ∧ n = 10) ∨ (m = 10 ∧ n = 9)) := by omega
    unfold expectedGcd
    rw [if_neg hnot910]
    by_cases hodd : m % 2 = 1 ∧ n % 2 = 1
    · rw [if_pos hodd]
      by_cases hm3 : m = 3
      · subst hm3
        exact associated_gcd_of_dvd (faulhaber_three_dvd_of_odd (by omega) hodd.2)
      · exact associated_gcd_of_dvd_and_coprime
          (faulhaber_three_dvd_of_odd (by omega) hodd.1)
          (faulhaber_three_dvd_of_odd (by omega) hodd.2)
          (h1 m n (by omega) hmn hodd.1 hodd.2)
    · rw [if_neg hodd]
      by_cases heven : m % 2 = 0 ∧ n % 2 = 0
      · rw [if_pos heven]
        by_cases hm2 : m = 2
        · subst hm2
          exact associated_gcd_of_dvd (faulhaber_two_dvd_of_even (by omega) heven.2)
        · exact associated_gcd_of_dvd_and_coprime
            (faulhaber_two_dvd_of_even (by omega) heven.1)
            (faulhaber_two_dvd_of_even (by omega) heven.2)
            (h2 m n (by omega) hmn heven.1 heven.2)
      · rw [if_neg heven]
        have hpar : m % 2 ≠ n % 2 := by omega
        by_cases hm2 : m = 2
        · subst hm2
          exact gcd_faulhaber_two_of_odd (by omega) (by omega)
        · by_cases hm3 : m = 3
          · subst hm3
            exact gcd_faulhaber_three_of_even (by omega) (by omega)
          · exact associated_gcd_of_dvd_and_coprime
              (faulhaber_one_dvd (by omega))
              (faulhaber_one_dvd (by omega))
              (h3 m n (by omega) hmn hpar h910)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_490214.main := by
  intro h1 h2 h3 m n hm hn hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact main_lt h1 h2 h3 hm hlt
  · rw [gcd_comm, expectedGcd_symm]
    exact main_lt h1 h2 h3 hn hgt

end OMA.R_mo_490214_R1
