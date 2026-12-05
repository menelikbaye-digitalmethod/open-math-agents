import OMAStatements.S_oeis_a329107

-- Reduction oeis-a329107.R1 of A329107: a(n) = (Sum{k=0..n-1}(840*k+197)(-1)^k*2430^(n-1-k)*Tk(8,1)*Tk(5,-5)^2)/(n*5^(n-1)), where Tk(b,c) denotes the coefficient of x^k
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is Z.-W. Sun's Conjecture 3.11(i) (arXiv 1911.05456, Electron. Res. Arch. 28 (2020)).
-- This file proves the 5-adic part of the integrality: since X^2 + 5X - 5 = X^2 + 5 (X - 1),
-- 5^ceil(k/2) divides T_k(5,-5), so 5^k divides T_k(5,-5)^2 and every term of the numerator has
-- the factor 5^(n-1-k) * 5^k = 5^(n-1). What is left is the divisibility by n (H1, the arithmetic
-- core of the conjecture) and the positivity of the numerator (H2, an analytic estimate: the
-- normalized partial sums are 197, 111.65, 116.37, 116.30, ... and tend to 189 sqrt(15)/(2 pi)).

namespace OMA.R_oeis_a329107_R1

open OMA.S_oeis_a329107 Polynomial

/-- The core divisibility: after the factor `5^(n-1)` is removed (this file proves it divides
the numerator), `n` divides `∑_{k<n} (840k+197) (-1)^k 486^(n-1-k) T_k(8,1) (T_k(5,-5)^2 / 5^k)`.
The division by `5^k` is exact (`five_pow_dvd_T_sq`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (n : ℤ) ∣ ∑ k ∈ Finset.range n,
      (840 * k + 197) * (-1 : ℤ) ^ k * 486 ^ (n - 1 - k) * T k 8 1 * (T k 5 (-5) ^ 2 / 5 ^ k)

/-- The numerator of `a n` is positive for every `n ≥ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    0 < ∑ k ∈ Finset.range n,
      ((840 * k + 197) * (-1 : ℤ) ^ k * 2430 ^ (n - 1 - k) * T k 8 1 * T k 5 (-5) ^ 2 : ℤ)

/-- `5^⌈k/2⌉` divides `T_k(5,-5)`: write `X^2 + 5X - 5 = X^2 + 5 (X - 1)` and expand; the
term `X^(2i) (5 (X - 1))^(k-i)` meets `X^k` only when `2i ≤ k`, and then `k - i ≥ k - k/2`. -/
theorem five_pow_dvd_T (k : ℕ) : (5 : ℤ) ^ (k - k / 2) ∣ T k 5 (-5) := by
  unfold T
  have hP : (X ^ 2 + C (5 : ℤ) * X + C (-5) : ℤ[X]) = X ^ 2 + C 5 * (X - 1) := by
    rw [map_neg]; ring
  rw [hP, add_pow, finsetSum_coeff]
  apply Finset.dvd_sum
  intro i _
  have hterm : (X ^ 2) ^ i * (C (5 : ℤ) * (X - 1)) ^ (k - i) * ((k.choose i : ℕ) : ℤ[X]) =
      X ^ (2 * i) * (C ((5 : ℤ) ^ (k - i)) * ((X - 1) ^ (k - i) * ((k.choose i : ℕ) : ℤ[X]))) := by
    rw [mul_pow, C_pow]; ring
  rw [hterm, coeff_X_pow_mul', coeff_C_mul]
  split_ifs with h
  · exact Dvd.dvd.mul_right (pow_dvd_pow 5 (by omega)) _
  · exact dvd_zero _

/-- `5^k` divides `T_k(5,-5)^2`. -/
theorem five_pow_dvd_T_sq (k : ℕ) : (5 : ℤ) ^ k ∣ T k 5 (-5) ^ 2 := by
  have h := pow_dvd_pow_of_dvd (five_pow_dvd_T k) 2
  rw [← pow_mul] at h
  exact (pow_dvd_pow 5 (by omega)).trans h

/-- The numerator of `a n` is `5^(n-1)` times the sum of `H1`. -/
theorem numerator_eq (n : ℕ) :
    (∑ k ∈ Finset.range n,
      ((840 * k + 197) * (-1 : ℤ) ^ k * 2430 ^ (n - 1 - k) * T k 8 1 * T k 5 (-5) ^ 2 : ℤ)) =
    5 ^ (n - 1) * ∑ k ∈ Finset.range n,
      (840 * k + 197) * (-1 : ℤ) ^ k * 486 ^ (n - 1 - k) * T k 8 1 * (T k 5 (-5) ^ 2 / 5 ^ k) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n - 1 := by have := Finset.mem_range.mp hk; omega
  obtain ⟨q, hq⟩ := five_pow_dvd_T_sq k
  rw [hq, Int.mul_ediv_cancel_left _ (by positivity)]
  have h2430 : (2430 : ℤ) ^ (n - 1 - k) = 486 ^ (n - 1 - k) * 5 ^ (n - 1 - k) := by
    rw [← mul_pow]; norm_num
  have h5 : (5 : ℤ) ^ (n - 1) = 5 ^ (n - 1 - k) * 5 ^ k := by
    rw [← pow_add]; congr 1; omega
  rw [h2430, h5]; ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329107.main := by
  intro h1 h2 n hn
  obtain ⟨q, hq⟩ := h1 n hn
  have hS := numerator_eq n
  rw [hq] at hS
  have hpos := h2 n hn
  rw [hS] at hpos
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hq0 : 0 < q := by
    by_contra hneg
    push Not at hneg
    have h5 : (0 : ℤ) < 5 ^ (n - 1) := by positivity
    nlinarith [mul_nonneg (mul_nonneg h5.le hn0.le) (neg_nonneg.mpr hneg)]
  refine ⟨q.toNat, by omega, ?_⟩
  have hqn : ((q.toNat : ℕ) : ℚ) = (q : ℚ) := by
    have : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg hq0.le
    exact_mod_cast this
  rw [hqn]
  unfold a
  rw [hS]
  have hn0' : (n : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

end OMA.R_oeis_a329107_R1
