import OMAStatements.S_mse_5133875

/-!
# Fourier tail and exponential separation for MSE 5133875

Put `m = n+1`, `s = 1+4π²`, and `L = 2n!(e-1)^m/s^m`. The first step is
an estimate with no sign or Diophantine restriction. To see its origin,
expand `(t+1)^n` in the Newton basis and sum against `exp (-(t+1))`:
`Q/(e-1)^m = ∑_{t≥1} t^n exp(-t) - n!`. Periodizing `x^n exp(-x)` on
`x>0` (zero on the other half-line) gives Fourier coefficients
`n!/(1+2πij)^m`. The zero mode cancels. By the binomial theorem `P` is
the real part of `(1+2πi)^m`, so the two first modes give `L*P`.
The remaining modes, after division by L, have absolute sum bounded by
`(π+1/(4π))^m * (1+2/(m-1))`, by integral comparison for the tail of
`∑ j^(-m)` starting at j=2. This is at most `2*(7/2)^m` when n≥2.

The second step concerns only the explicit binomial polynomial in π.
It asks for an exponential separation from zero, *not* a uniform angular
gap: writing `θ = arctan (2π)` it would suffice to separate `mθ` from
odd multiples of `π/2` on scale `(4/√s)^m`. This is a sufficient
Diophantine input, not a consequence of equidistribution, nor something
claimed to follow from a bounded computation. The comparison below
uses only positive normalization and the two different exponential rates.

Original question: https://math.stackexchange.com/questions/5133875
-/
namespace OMA.R_mse_5133875_R1
open OMA.S_mse_5133875

private lemma tail_scale (m : ℕ) (hm : 6 ≤ m) : 2 * (7/2 : ℝ)^m ≤ 4^m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, pow_add, ← mul_assoc]
  apply mul_le_mul
  · norm_num
  · exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · positivity
  · positivity

/-- Off-frequency tail estimate after normalization by the first Fourier pair. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n →
  let L := 2 * (n.factorial : ℝ) * (Real.exp 1 - 1) ^ (n+1) /
    (1 + 4 * Real.pi ^ 2) ^ (n+1)
  |Q n / L - P n| ≤ 2 * (7/2 : ℝ) ^ (n+1)

/-- Exponential separation for the real part of `(1+2πi)^(n+1)`.
No estimate for Q is assumed here. -/
def H2 : Prop := ∃ N : ℕ, ∀ n ≥ N, (4 : ℝ) ^ (n+1) < |P n|

theorem main : H1 → H2 → type_of% @OMA.S_mse_5133875.main := by
  intro h₁ h₂
  obtain ⟨N,hN⟩ := h₂
  refine ⟨max N 6, fun n hn => ?_⟩
  have hn' : 6 ≤ n := (le_max_right _ _).trans hn
  let L := 2 * (n.factorial : ℝ) * (Real.exp 1 - 1) ^ (n+1) /
    (1 + 4 * Real.pi ^ 2) ^ (n+1)
  have he : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have hL : 0 < L := by dsimp [L]; positivity
  have h : |Q n / L - P n| < |P n| :=
    ((h₁ n (by omega)).trans (tail_scale (n+1) (by omega))).trans_lt
      (hN n ((le_max_left _ _).trans hn))
  rcases lt_or_ge (P n) 0 with hp | hp
  · rw [abs_of_neg hp, abs_lt] at h
    have hq : Q n / L < 0 := by linarith [h.2]
    have hq' : Q n < 0 := by
      by_contra! hh
      exact (not_lt_of_ge (div_nonneg hh hL.le)) hq
    rw [sign_neg hp, sign_neg hq']
  · rw [abs_of_nonneg hp, abs_lt] at h
    have hq : 0 < Q n / L := by linarith [h.1]
    have hq' : 0 < Q n := (div_pos_iff_of_pos_right hL).mp hq
    have hpos : 0 < P n := by linarith [h.1,h.2]
    rw [sign_pos hpos, sign_pos hq']

end OMA.R_mse_5133875_R1
