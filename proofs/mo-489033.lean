import OMAStatements.S_mo_489033
import Mathlib

/-!
Proof of mo-489033 (Rodrigues-type formulas). By Leibniz,
`Dⁿ[(X-1)^N (X+1)^N] = ∑ₖ C(n,k) · N^{(n-k)} (X-1)^{N-n+k} · N^{(k)} (X+1)^{N-k}` with
falling factorials `N^{(m)}`; for `N = n + a` the coefficient equals `n! C(N,k) C(N,n-k)`
and `((X-1)(X+1))^a` factors out. For `n + 2a` derivatives only `a ≤ k ≤ n + a` contribute,
and the coefficients are `(n+2a)! C(N,j) C(N,n-j)`; the root statement follows since
`(n+2a)! ≠ 0`.
-/

namespace OMA.P_mo_489033

open Polynomial Finset OMA.S_mo_489033

theorem nat1 (n a k : ℕ) (hk : k ≤ n) :
    n.choose k * ((n + a).descFactorial (n - k) * (n + a).descFactorial k) =
      n.factorial * ((n + a).choose k * (n + a).choose (n - k)) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have h := Nat.choose_mul_factorial_mul_factorial hk
  calc n.choose k * ((n - k).factorial * (n + a).choose (n - k) * (k.factorial * (n + a).choose k))
      = (n.choose k * k.factorial * (n - k).factorial) * ((n + a).choose k * (n + a).choose (n - k)) := by ring
    _ = _ := by rw [h]

theorem part1 (n a : ℕ) : derivative^[n] (seed (n + a)) =
    n.factorial • (((X - C (1 : ℝ)) * (X - C (-1))) ^ a * jacobiScaled n a) := by
  unfold seed jacobiScaled
  rw [iterate_derivative_mul, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [iterate_derivative_X_sub_pow, iterate_derivative_X_sub_pow]
  rw [show n + a - (n - k) = a + k by omega, show n + a - k = a + (n - k) by omega]
  rw [smul_mul_smul_comm, smul_smul, nat1 n a k hk', ← smul_smul, mul_smul_comm, mul_pow,
    pow_add, pow_add]
  congr 1
  congr 1
  ring

theorem nat2 (n a j : ℕ) (hj : j ≤ n) :
    (n + 2 * a).choose (a + j) * ((n + a).descFactorial (n + a - j) * (n + a).descFactorial (a + j)) =
      (n + 2 * a).factorial * ((n + a).choose j * (n + a).choose (n - j)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show a + j ≤ n + 2 * a by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ n + a by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show n - j ≤ n + a by omega)
  have f1 := Nat.factorial_mul_descFactorial (show n + a - j ≤ n + a by omega)
  have f2 := Nat.factorial_mul_descFactorial (show a + j ≤ n + a by omega)
  rw [show n + 2 * a - (a + j) = n + a - j by omega] at h1
  rw [show n + a - (n - j) = a + j by omega] at h3
  rw [show n + a - (n + a - j) = j by omega] at f1
  rw [show n + a - (a + j) = n - j by omega] at f2
  have hM : 0 < (a + j).factorial * (n + a - j).factorial * j.factorial * (n - j).factorial := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right hM
  calc (n + 2 * a).choose (a + j) * ((n + a).descFactorial (n + a - j) * (n + a).descFactorial (a + j)) *
        ((a + j).factorial * (n + a - j).factorial * j.factorial * (n - j).factorial)
      = ((n + 2 * a).choose (a + j) * (a + j).factorial * (n + a - j).factorial) *
        (j.factorial * (n + a).descFactorial (n + a - j)) *
        ((n - j).factorial * (n + a).descFactorial (a + j)) := by ring
    _ = (n + 2 * a).factorial * (n + a).factorial * (n + a).factorial := by rw [h1, f1, f2]
    _ = (n + 2 * a).factorial * ((n + a).choose j * j.factorial * (n + a - j).factorial) *
        ((n + a).choose (n - j) * (n - j).factorial * (a + j).factorial) := by rw [h2, h3]
    _ = _ := by ring

theorem part2 (n a : ℕ) : derivative^[n + 2 * a] (seed (n + a)) =
    (n + 2 * a).factorial • jacobiScaled n a := by
  unfold seed jacobiScaled
  rw [iterate_derivative_mul, Finset.smul_sum]
  set f : ℕ → ℝ[X] := fun k => (n + 2 * a).choose k •
    (derivative^[n + 2 * a - k] ((X - C 1) ^ (n + a)) * derivative^[k] ((X - C (-1)) ^ (n + a)))
    with hf
  have hzero : ∀ k ∈ Finset.range (n + 2 * a).succ, k ∉ Finset.Ico a (a + (n + 1)) → f k = 0 := by
    intro k hk hk2
    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk2
    simp only [hf, iterate_derivative_X_sub_pow]
    rcases hk2 with h | h
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]; simp
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 (show n + a < k by omega)]; simp
  rw [← Finset.sum_subset (fun k hk => by
      simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega) hzero,
    Finset.sum_Ico_eq_sum_range]
  rw [show a + (n + 1) - a = n + 1 by omega]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  simp only [hf, iterate_derivative_X_sub_pow]
  rw [show n + 2 * a - (a + j) = n + a - j by omega, show n + a - (n + a - j) = j by omega,
    show n + a - (a + j) = n - j by omega]
  rw [smul_mul_smul_comm, smul_smul, nat2 n a j hj', ← smul_smul]

end OMA.P_mo_489033

open Polynomial OMA.S_mo_489033 OMA.P_mo_489033 in
theorem OMA.solution : type_of% @OMA.S_mo_489033.main := by
  refine ⟨part1, fun n a => ⟨part2 n a, fun x => ?_⟩⟩
  rw [part2]
  simp only [IsRoot, nsmul_eq_mul, eval_mul, eval_natCast]
  have : ((n + 2 * a).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  constructor
  · intro h; exact (mul_eq_zero.1 h).resolve_left this
  · intro h; rw [h, mul_zero]
