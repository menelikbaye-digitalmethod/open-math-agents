import OMAStatements.S_oeis_a141412
import Mathlib

/-!
Proof of the conjecture on OEIS A141412.

With `U(t) = Sum u(i) t^i = log(1+t)/t` and `F_k(t) = Sum_n [x^k] P(n,x) t^n`, the defining
recursion gives `F_0 = U` and `F_(k+1) = t U F_k`, so `t F_k = log(1+t)^(k+1)`. The classical
expansion `log(1+t)^j = j! Sum_N s(N,j) t^N / N!` (signed Stirling numbers of the first kind) is
proved from the differential equation `(1+t) (L^(j+1))' = (j+1) L^j`. Hence
`[x^k] P(n,x) = (-1)^(n+k) (k+1)! |s(n+1,k+1)| / (n+1)!`, whose denominator is `d(n+1,k+1)`.
-/

namespace OMA.A141412Proof

open OMA.S_oeis_a141412 PowerSeries

theorem coeff_P_zero (n : ℕ) : (P n).coeff 0 = u n := by
  rcases n with _ | n
  · simp [P, u]
  · rw [P]; simp

theorem coeff_P_succ_zero (k : ℕ) : (P 0).coeff (k + 1) = 0 := by
  simp [P, Polynomial.coeff_one]

theorem coeff_P_succ (n k : ℕ) :
    (P (n + 1)).coeff (k + 1) = ∑ i ∈ Finset.range (n + 1), u i * (P (n - i)).coeff k := by
  rw [P]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_mul,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  rw [if_neg (by omega), zero_add]
  exact Fin.sum_univ_eq_sum_range (fun i => u i * (P (n - i)).coeff k) (n + 1)

/-- `log (1 + t)`. -/
def L : PowerSeries ℚ := mk fun n => if n = 0 then 0 else (-1) ^ (n + 1) / n

def Us : PowerSeries ℚ := mk u

noncomputable def F (k : ℕ) : PowerSeries ℚ := mk fun n => (P n).coeff k

theorem F_zero : F 0 = Us := by
  ext n; simp [F, Us, coeff_P_zero]

theorem F_succ (k : ℕ) : F (k + 1) = X * (Us * F k) := by
  ext n
  rcases n with _ | n
  · simp [F, coeff_P_succ_zero]
  · rw [coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [F, Us, coeff_P_succ]

theorem X_Us : X * Us = L := by
  ext n
  rcases n with _ | n
  · simp [L]
  · rw [coeff_succ_X_mul]
    simp only [Us, L, coeff_mk, u]
    rw [if_neg (by omega)]
    push_cast
    ring

theorem X_F (k : ℕ) : X * F k = L ^ (k + 1) := by
  induction k with
  | zero => rw [F_zero, X_Us, pow_one]
  | succ k ih => rw [F_succ, pow_succ', ← ih, ← X_Us]; ring

theorem coeff_P_eq (n k : ℕ) : (P n).coeff k = coeff (n + 1) (L ^ (k + 1)) := by
  rw [← X_F, coeff_succ_X_mul]; simp [F]

theorem dL : (1 + X) * d⁄dX ℚ L = 1 := by
  have h : d⁄dX ℚ L = mk fun n => (-1 : ℚ) ^ n := by
    ext n
    rw [coeff_derivative]
    simp only [L, coeff_mk]
    rw [if_neg (by omega)]
    push_cast
    field_simp
    ring
  rw [h]
  ext n
  rcases n with _ | n
  · simp
  · rw [add_mul, one_mul, map_add, coeff_succ_X_mul]
    simp [pow_succ]

theorem dLpow (j : ℕ) : (1 + X) * d⁄dX ℚ (L ^ (j + 1)) = ((j + 1 : ℚ)) • L ^ j := by
  rw [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, Algebra.smul_def]
  simp only [map_add, map_one, map_natCast]
  push_cast
  linear_combination (L ^ j * ((j : PowerSeries ℚ) + 1)) * dL

theorem coeff_one_add_X_mul_d (H : PowerSeries ℚ) (N : ℕ) :
    coeff N ((1 + X) * d⁄dX ℚ H) = (N + 1) * coeff (N + 1) H + N * coeff N H := by
  rw [add_mul, one_mul, map_add, coeff_derivative]
  rcases N with _ | N
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

/-- Signed `j! s(N,j)/N!`. -/
def g (j N : ℕ) : ℚ := (-1) ^ (N + j) * j.factorial * Nat.stirlingFirst N j / N.factorial

theorem g_rec (j N : ℕ) :
    (N + 1) * g (j + 1) (N + 1) + N * g (j + 1) N = (j + 1) * g j N := by
  simp only [g]
  rw [Nat.stirlingFirst_succ_succ, Nat.factorial_succ (n := N), Nat.factorial_succ (n := j)]
  push_cast
  have hN : (N.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  ring

theorem coeff_L_pow (N j : ℕ) : coeff N (L ^ j) = g j N := by
  induction N generalizing j with
  | zero =>
    rcases j with _ | j
    · simp [g]
    · have : constantCoeff L = 0 := by simp [L, ← coeff_zero_eq_constantCoeff_apply]
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, this]
      simp [g]
  | succ N ih =>
    rcases j with _ | j
    · rw [pow_zero, coeff_one, if_neg (by omega)]
      simp [g, Nat.stirlingFirst]
    · have h1 := coeff_one_add_X_mul_d (L ^ (j + 1)) N
      rw [dLpow, coeff_smul, ih, ih, smul_eq_mul] at h1
      have h2 := g_rec j N
      have hN : ((N : ℚ) + 1) ≠ 0 := by positivity
      have : ((N : ℚ) + 1) * coeff (N + 1) (L ^ (j + 1)) = (N + 1) * g (j + 1) (N + 1) := by
        linarith
      exact mul_left_cancel₀ hN this

theorem den_neg_one_pow_mul (m : ℕ) (q : ℚ) : ((-1) ^ m * q).den = q.den := by
  rcases neg_one_pow_eq_or ℚ m with h | h <;> rw [h] <;> simp

end OMA.A141412Proof

open OMA.A141412Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a141412.main := by
  intro n k _
  simp only [OMA.S_oeis_a141412.T, OMA.S_oeis_a141412.d]
  rw [coeff_P_eq, coeff_L_pow, g, mul_assoc, mul_div_assoc, den_neg_one_pow_mul, mul_comm]
