import OMAStatements.S_oeis_a000698

open Finset PowerSeries
open scoped PowerSeries

namespace A000698

private abbrev Series := ℤ⟦X⟧

private def d (n : ℕ) : ℤ := Nat.doubleFactorial (2 * n - 1)

private lemma d_zero : d 0 = 1 := rfl
private lemma d_one : d 1 = 1 := rfl

private lemma d_succ (n : ℕ) : d (n + 1) = (2 * (n : ℤ) + 1) * d n := by
  unfold d
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.doubleFactorial_add_one]
  push_cast
  rfl

private noncomputable def B : Series := PowerSeries.mk d

private noncomputable def A (a : ℕ → ℤ) : Series :=
  PowerSeries.mk (fun n => if n = 0 then 0 else a n)

private lemma coeff_B (n : ℕ) : coeff n B = d n := PowerSeries.coeff_mk _ _

private lemma coeff_A_zero (a : ℕ → ℤ) : coeff 0 (A a) = 0 := by simp [A]

private lemma coeff_A_pos (a : ℕ → ℤ) {n : ℕ} (hn : 0 < n) : coeff n (A a) = a n := by
  simp [A, Nat.ne_of_gt hn]

private lemma coeff_X_mul_any (f : Series) (n : ℕ) :
    coeff n (X * f) = if 1 ≤ n then coeff (n-1) f else 0 := by
  simpa only [pow_one] using PowerSeries.coeff_X_pow_mul' f 1 n

private lemma coeff_mul_range (n : ℕ) (f g : Series) :
    coeff n (f * g) = ∑ k ∈ range (n + 1), coeff k f * coeff (n - k) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma sum_endpoints (n : ℕ) (hn : 0 < n) (f : ℕ → ℤ) :
    (∑ k ∈ range (n + 1), f k) = f 0 + (∑ k ∈ Ico 1 n, f k) + f n := by
  rw [sum_range_succ, range_eq_Ico, sum_eq_sum_Ico_succ_bot hn]

private theorem invert_series (a : ℕ → ℤ) (ha : OMA.S_oeis_a000698.IsA000698 a) :
    B * (1 - A a) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_range, coeff_B]
  cases n with
  | zero => simp [coeff_B, coeff_A_zero, d_zero]
  | succ n =>
    have hpos : 0 < n+1 := by omega
    rw [sum_endpoints (n+1) hpos]
    simp only [coeff_B, coeff_A_zero, Nat.sub_self, mul_zero, add_zero, Nat.sub_zero,
      d_zero, one_mul, coeff_A_pos a hpos, PowerSeries.coeff_one, Nat.succ_ne_zero, if_false]
    have hs : (∑ k ∈ Ico 1 (n+1), d k * coeff (n+1-k) (A a)) =
        ∑ k ∈ Ico 1 (n+1), d k * a (n+1-k) := by
      apply sum_congr rfl
      intro k hk
      rw [coeff_A_pos a (by have := (mem_Ico.mp hk).2; omega)]
    rw [hs]
    have hr := ha.2 (n+1) hpos
    change a (n+1) = d (n+1) - ∑ k ∈ Ico 1 (n+1), d k * a (n+1-k) at hr
    linarith

/-- The odd-double-factorial series satisfies its first-order formal differential equation. -/
private theorem factorial_derivative :
    B - 1 = X * B + C 2 * (X ^ 2 * derivative ℤ B) := by
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_mul_any, PowerSeries.coeff_X_pow_mul']
  obtain _ | _ | n := n
  · simp [coeff_B, d_zero]
  · simp [coeff_B, d_one, d_zero]
  · simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, if_false, sub_zero,
      show 1 ≤ n.succ.succ by omega, show 2 ≤ n.succ.succ by omega, if_true,
      show n.succ.succ - 1 = n+1 by omega, show n.succ.succ - 2 = n by omega,
      coeff_derivative, coeff_B, d_succ (n+1)]
    push_cast
    ring

private theorem riccati (F : Series) (hInv : B * (1 - F) = 1) :
    F = F * F + X - X * F + C 2 * (X ^ 2 * derivative ℤ F) := by
  have hdiff := congrArg (fun f : Series => derivative ℤ f) hInv
  simp only [Derivation.leibniz, map_sub, derivative_one, zero_sub, smul_eq_mul, mul_neg] at hdiff
  -- Eliminate B and its derivative using the inverse identity and its derivative.
  linear_combination (1 - F)^2 * factorial_derivative +
    C 2 * X^2 * (1 - F) * hdiff -
    ((1 - X) * (1 - F) - C 2 * X^2 * derivative ℤ F) * hInv

private lemma coeff_square (a : ℕ → ℤ) (n : ℕ) :
    coeff (n+1) (A a * A a) = ∑ k ∈ Icc 1 n, a k * a (n+1-k) := by
  rw [coeff_mul_range, sum_endpoints (n+1) (by omega)]
  simp only [coeff_A_zero, zero_mul, zero_add, Nat.sub_self, mul_zero, add_zero]
  have hI : Ico 1 (n+1) = Icc 1 n := by
    ext k
    simp only [mem_Ico, mem_Icc]
    omega
  rw [hI]
  apply sum_congr rfl
  intro k hk
  have hm := mem_Icc.mp hk
  rw [coeff_A_pos a (by omega : 0 < k), coeff_A_pos a (by omega : 0 < n+1-k)]

end A000698

open A000698

theorem OMA.solution : type_of% @OMA.S_oeis_a000698.main := by
  intro a ha
  refine ⟨?_, ?_⟩
  · simpa using ha.2 1 (by decide)
  · intro n hn
    have h := congrArg (fun f : Series => coeff (n+1) f) (riccati (A a) (invert_series a ha))
    have hX : n+1 ≠ 1 := by omega
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m+1 := ⟨n-1, by omega⟩
    simp only [map_add, map_sub, coeff_square, PowerSeries.coeff_X, hX, if_false, add_zero,
      coeff_X_mul_any, show 1 ≤ m+1+1 by omega, if_true, show m+2-1 = m+1 by omega,
      coeff_A_pos a (by omega : 0 < m+1+1), coeff_A_pos a (by omega : 0 < m+1),
      coeff_C_mul, show m+1+1 = m+2 by omega, PowerSeries.coeff_X_pow_mul,
      PowerSeries.coeff_derivative] at h
    push_cast at h ⊢
    linear_combination h
