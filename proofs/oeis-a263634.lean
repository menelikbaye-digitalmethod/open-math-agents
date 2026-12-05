import OMAStatements.S_oeis_a263634

/-! Proof of Kurkov's recurrence for the logarithmic polynomials (A263634); known result
(Luschny, Nov 2026), formalized here. With G_k = F^(k) / F one has G_k' = G_(k+1) - G_k G_1, and
h_k(m) = m! [t^m] G_k satisfies h_k(0) = x_k and
h_k(m+1) = h_(k+1)(m) - Sum_i binomial(m,i) h_k(i) h_1(m-i), which is Kurkov's recurrence for
R(m+1,k). Since L_(m+1) = h_1(m), the row polynomials are R(n,1). -/

namespace OMA.S_oeis_a263634

open PowerSeries

open Finset

/-- Coefficient ring. -/
abbrev A := MvPolynomial ℕ ℚ

noncomputable def Fi : PowerSeries A := F.invOfUnit 1

lemma FFi : F * Fi = 1 := PowerSeries.mul_invOfUnit _ _ (by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [F])

lemma Fi0 : coeff 0 Fi = 1 := by
  rw [Fi, coeff_zero_eq_constantCoeff_apply, constantCoeff_invOfUnit]; simp

noncomputable def G (k : ℕ) : PowerSeries A := (d⁄dX A)^[k] F * Fi

noncomputable def h (k m : ℕ) : A := (m.factorial : ℚ) • coeff m (G k)

lemma dFi : d⁄dX A Fi = -(d⁄dX A F * Fi) * Fi := by
  have h1 := congrArg (d⁄dX A) FFi
  rw [Derivation.leibniz, derivative_one, smul_eq_mul, smul_eq_mul] at h1
  have h2 : Fi * (F * d⁄dX A Fi + Fi * d⁄dX A F) = 0 := by rw [h1, mul_zero]
  have h3 : d⁄dX A Fi = Fi * F * d⁄dX A Fi := by rw [mul_comm Fi F, FFi, one_mul]
  rw [h3]
  linear_combination h2

lemma dG (k : ℕ) : d⁄dX A (G k) = G (k + 1) - G k * G 1 := by
  simp only [G, Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, dFi]
  ring

lemma coeff_mul_fact (P Q : PowerSeries A) (n : ℕ) :
    (n.factorial : ℚ) • coeff n (P * Q) = ∑ i ∈ range (n + 1),
      (n.choose i : ℚ) • (((i.factorial : ℚ) • coeff i P) * (((n - i).factorial : ℚ) • coeff (n - i) Q)) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [smul_mul_smul_comm, smul_smul]
  congr 1
  rw [← Nat.choose_mul_factorial_mul_factorial hi']
  push_cast
  ring

lemma h_succ (k n : ℕ) :
    h k (n + 1) = h (k + 1) n - ∑ i ∈ range (n + 1), (n.choose i : ℚ) • (h k i * h 1 (n - i)) := by
  have e : h k (n + 1) = (n.factorial : ℚ) • coeff n (d⁄dX A (G k)) := by
    simp [h, coeff_derivative, Nat.factorial_succ, Algebra.smul_def]
    ring
  rw [e, dG, map_sub, smul_sub, coeff_mul_fact]
  rfl

lemma h_zero (k : ℕ) (hk : 1 ≤ k) : h k 0 = MvPolynomial.X k := by
  rw [h, G, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [range_one, sum_singleton, Nat.sub_self, Fi0, mul_one, Nat.factorial_zero,
    Nat.cast_one, one_smul]
  rw [coeff_iterate_derivative]
  simp only [zero_add, F, coeff_mk, if_neg (show k ≠ 0 by omega)]
  rw [Nat.one_ascFactorial, mul_smul_comm,
    show ((k.factorial : ℕ) : A) * MvPolynomial.X k = (k.factorial : ℚ) • MvPolynomial.X k by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul],
    smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

lemma Rh : ∀ n k, 1 ≤ k → R (n + 1) k = h k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    rcases n with _ | n
    · rw [h_zero k hk]; simp [R]
    · rw [R, h_succ, Fin.sum_univ_eq_sum_range
        (fun j => (n.choose j : ℚ) • (R (j + 1) k * R (n + 1 - j) 1)), ih n (by omega) (k + 1) (by omega)]
      congr 1
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [ih j (by omega) k hk, show n + 1 - j = (n - j) + 1 by omega, ih (n - j) (by omega) 1 le_rfl]

theorem solution_main : ∀ n : ℕ, L n = R (n + 1) 1 := by
  intro n
  rw [Rh n 1 le_rfl, h, L, G]
  rfl

end OMA.S_oeis_a263634

theorem OMA.solution : type_of% @OMA.S_oeis_a263634.main := OMA.S_oeis_a263634.solution_main
