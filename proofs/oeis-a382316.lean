import OMAStatements.S_oeis_a382316
import Mathlib

/-!
# OEIS A382316: the series with A(x) = A(x^2) + A(x^2)^2*A(x^3)/A(x^6), A(0) = 0, A'(0) = 1 has no negative coefficients

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Write A = x*B with B(0) = 1; the equation becomes B(x) = x*B(x^2) + B(x^2)^2*B(x^3)/B(x^6). Put C(x)
= B(x)/B(x^2), a series with constant term 1. Dividing by B(x^2) gives C(x) = x + B(x^2)*C(x^3),
since B(x^3)/B(x^6) = C(x^3). Iterating B(x) = C(x)*B(x^2) gives, coefficientwise, B(x^2) =
prod_{j>=1} C(x^(2^j)), hence C(x) = x + C(x^3)*prod_{j>=1} C(x^(2^j)). In this identity the
coefficient c_n is a sum of products of coefficients c_i with i <= n/2 (and constant terms 1), so by
strong induction every c_n is nonnegative. Finally B(x) = prod_{j>=0} C(x^(2^j)) has nonnegative
coefficients, and so does A = x*B.
-/

open OMA.S_oeis_a382316

namespace OMA.A382316Proof

open PowerSeries

-- Expansion by at least two uses only earlier coefficients at positive degrees.
lemma expanded_nonneg (F : PowerSeries ℚ) (k n i : ℕ) (hk : 2 ≤ k)
    (hn : 0 < n) (hi : i ≤ n) (hF : ∀ j < n, 0 ≤ coeff j F) :
    0 ≤ coeff i (expand k (by omega) F) := by
  rw [coeff_expand]
  split_ifs
  · apply hF
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).2
    nlinarith
  · exact le_rfl

lemma product_nonneg (F G : PowerSeries ℚ) (n : ℕ)
    (hF : ∀ i ≤ n, 0 ≤ coeff i F) (hG : ∀ i ≤ n, 0 ≤ coeff i G) :
    0 ≤ coeff n (F * G) := by
  rw [coeff_mul]
  apply Finset.sum_nonneg
  rintro ⟨i, j⟩ hij
  have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  exact mul_nonneg (hF i (by omega)) (hG j (by omega))

lemma positive_of_equations (B D : PowerSeries ℚ)
    (hB0 : constantCoeff B = 1) (hD0 : constantCoeff D = 1)
    (hB : B = D * expand 2 (by decide) B)
    (hD : D = X + expand 2 (by decide) B * expand 3 (by decide) D) :
    ∀ n, 0 ≤ coeff n B ∧ 0 ≤ coeff n D := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [coeff_zero_eq_constantCoeff, hB0, hD0]
    have hn' : 0 < n := by omega
    have hB2 : ∀ i ≤ n, 0 ≤ coeff i (expand 2 (by decide) B) := by
      intro i hi
      exact expanded_nonneg B 2 n i (by omega) hn' hi (fun j hj => (ih j hj).1)
    have hD3 : ∀ i ≤ n, 0 ≤ coeff i (expand 3 (by decide) D) := by
      intro i hi
      exact expanded_nonneg D 3 n i (by omega) hn' hi (fun j hj => (ih j hj).2)
    have hDn : 0 ≤ coeff n D := by
      rw [hD, map_add]
      apply add_nonneg
      · simp only [coeff_X]
        split_ifs <;> norm_num
      · exact product_nonneg _ _ n hB2 hD3
    refine ⟨?_, hDn⟩
    rw [hB]
    apply product_nonneg _ _ n _ hB2
    intro i hi
    by_cases hin : i = n
    · simpa [hin] using hDn
    · exact (ih i (by omega)).2

end OMA.A382316Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a382316.main := by
  open PowerSeries in
    intro A h0 h1 heq n
    obtain ⟨B, rfl⟩ := X_dvd_iff.mpr h0
    have hB0 : constantCoeff B = 1 := by
      have hshift : coeff 1 (X * B) = constantCoeff B := by
        simpa only [zero_add, pow_one, coeff_zero_eq_constantCoeff] using
          (coeff_X_pow_mul B 1 0)
      exact hshift.symm.trans h1
    let B2 := expand 2 (by decide) B
    let B3 := expand 3 (by decide) B
    let B6 := expand 6 (by decide) B
    have hB2 : constantCoeff B2 = 1 := by
      simpa [B2] using hB0
    have hB6 : constantCoeff B6 = 1 := by
      simpa [B6] using hB0
    have hB2ne : B2 ≠ 0 := by
      intro h
      simp [h] at hB2
    have hB6ne : B6 ≠ 0 := by
      intro h
      simp [h] at hB6
    simp only [← expand_apply 2 (by decide), ← expand_apply 3 (by decide),
      ← expand_apply 6 (by decide), map_mul, expand_X] at heq
    have hred : B * B6 = X * B2 * B6 + B2 ^ 2 * B3 := by
      apply X_pow_mul_cancel (k := 7)
      calc
        X ^ 7 * (B * B6) = (X * B) * (X ^ 6 * B6) := by ring
        _ = (X ^ 2 * B2) * (X ^ 6 * B6) +
            (X ^ 2 * B2) ^ 2 * (X ^ 3 * B3) := heq
        _ = X ^ 7 * (X * B2 * B6 + B2 ^ 2 * B3) := by ring
    let D := B * B2⁻¹
    have hDB : D * B2 = B := by
      dsimp [D]
      rw [mul_assoc, PowerSeries.inv_mul_cancel B2 (by rw [hB2]; norm_num), mul_one]
    have hD0 : constantCoeff D = 1 := by
      dsimp [D]
      rw [map_mul, constantCoeff_inv, hB0, hB2]
      norm_num
    have hcomp : expand 3 (by decide) B2 = B6 := by
      exact (expand_mul 3 (by decide) 2 (by decide) B).symm
    have hD3 : expand 3 (by decide) D * B6 = B3 := by
      have h := congrArg (expand 3 (by decide)) hDB
      simpa only [map_mul, hcomp] using h
    have hrec : D = X + B2 * expand 3 (by decide) D := by
      apply mul_right_cancel₀ hB2ne
      apply mul_right_cancel₀ hB6ne
      calc
        D * B2 * B6 = B * B6 := by rw [hDB]
        _ = X * B2 * B6 + B2 ^ 2 * B3 := hred
        _ = (X + B2 * expand 3 (by decide) D) * B2 * B6 := by
          rw [← hD3]
          ring
    have hpos := OMA.A382316Proof.positive_of_equations B D hB0 hD0 hDB.symm hrec
    have hshift : coeff n (X * B) = if 1 ≤ n then coeff (n - 1) B else 0 := by
      simpa using (coeff_X_pow_mul' B 1 n)
    rw [hshift]
    split_ifs
    · exact (hpos (n - 1)).1
    · exact le_rfl
