import OMAStatements.S_oeis_a370380

/-! Proof of Kurkov's conjecture A370380: A(n,0) = A003319(n+2).
With F = Sum k! x^k and H = 1/F, differentiating F*H = 1 and using x^2 F' = F - 1 - x F gives
x^2 F H' = H + x - 1. Column k of the array has the closed form
A(n,k) = (u(n+k) - Sum_{i<k} i! (k-i) u(n+k-1-i)) / (k+1)!, with u(m) = -[x^(m+2)] H = A003319(m+2):
it satisfies the array recurrence for any u, and row 0 equals 1 by the two series identities. -/

namespace OMA.S_oeis_a370380

open PowerSeries

open Finset

noncomputable def F : ℚ⟦X⟧ := PowerSeries.mk fun k => (k.factorial : ℚ)
noncomputable def h (n : ℕ) : ℚ := coeff n F⁻¹

lemma FH : F * F⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [F])

lemma conv (N : ℕ) :
    ∑ j ∈ range (N + 1), (j.factorial : ℚ) * h (N - j) = if N = 0 then 1 else 0 := by
  have := congrArg (coeff N) FH
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
  simpa [F, h, coeff_one] using this

lemma h0 : h 0 = 1 := by simpa using conv 0

lemma h1 : h 1 = -1 := by
  have := conv 1
  simp [sum_range_succ, h0] at this
  linarith

lemma keyF : X ^ 2 * d⁄dX ℚ F = F - 1 - X * F := by
  ext n
  rcases n with _ | _ | n
  · simp [coeff_X_pow_mul', F]
  · simp [coeff_X_pow_mul', F, coeff_one]
  · rw [coeff_X_pow_mul', if_pos (by omega)]
    simp only [map_sub, coeff_succ_X_mul, coeff_derivative, F, coeff_mk, coeff_one]
    simp [Nat.factorial_succ]
    ring

lemma key2 : X ^ 2 * (F * d⁄dX ℚ F⁻¹) = F⁻¹ + X - 1 := by
  have dFH : d⁄dX ℚ F * F⁻¹ + F * d⁄dX ℚ F⁻¹ = 0 := by
    have := congrArg (d⁄dX ℚ) FH
    rw [Derivation.leibniz, derivative_one] at this
    simp only [smul_eq_mul] at this
    linear_combination this
  linear_combination X ^ 2 * dFH - F⁻¹ * keyF + (X - 1) * FH

lemma star (m : ℕ) :
    h (m + 2) = ∑ k ∈ range (m + 1), (k.factorial : ℚ) * (h (m - k + 1) * ((m - k : ℕ) + 1)) := by
  have := congrArg (coeff (m + 2)) key2
  rw [coeff_X_pow_mul', if_pos (by omega), coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    at this
  simp only [Nat.add_sub_cancel, coeff_derivative, F, coeff_mk] at this
  simp [coeff_X, coeff_one] at this
  simp only [h, F]
  rw [← this]


/-- Numerator of the closed form of column `k`, for an arbitrary sequence `u`. -/
noncomputable def Num (u : ℕ → ℚ) (n k : ℕ) : ℚ :=
  u (n + k) - ∑ i ∈ range k, (i.factorial : ℚ) * ((k : ℚ) - i) * u (n + k - 1 - i)

noncomputable def S (u : ℕ → ℚ) (n k : ℕ) : ℚ :=
  ∑ i ∈ range (k + 1), (i.factorial : ℚ) * u (n + k - i)

noncomputable def B (u : ℕ → ℚ) (n k : ℕ) : ℚ := Num u n k / ((k + 1).factorial : ℚ)

lemma S_succ (u : ℕ → ℚ) (n k : ℕ) :
    S u n (k + 1) = (k + 2) * S u n k + Num u n (k + 1) := by
  unfold S Num
  rw [sum_range_succ' _ (k + 1)]
  have e1 : ∀ i ∈ range (k + 1), ((i + 1).factorial : ℚ) * u (n + (k + 1) - (i + 1))
      = (k + 2) * ((i.factorial : ℚ) * u (n + k - i))
        - (i.factorial : ℚ) * (((k + 1 : ℕ) : ℚ) - i) * u (n + (k + 1) - 1 - i) := by
    intro i hi
    have a1 : n + (k + 1) - (i + 1) = n + k - i := by omega
    have a2 : n + (k + 1) - 1 - i = n + k - i := by omega
    rw [a1, a2, Nat.factorial_succ]
    push_cast
    ring
  rw [sum_congr rfl e1, sum_sub_distrib, ← mul_sum]
  simp
  ring

lemma sumB (u : ℕ → ℚ) (n k : ℕ) :
    ∑ j ∈ range (k + 1), B u n j = S u n k / ((k + 1).factorial : ℚ) := by
  induction k with
  | zero => simp [B, S, Num]
  | succ k ih =>
    rw [sum_range_succ, ih, S_succ, B]
    rw [Nat.factorial_succ (k + 1)]
    push_cast
    field_simp
    ring

lemma Num_succ (u : ℕ → ℚ) (n k : ℕ) : Num u (n + 1) k = Num u n (k + 1) + S u n k := by
  unfold Num S
  rw [sum_range_succ _ k, sum_range_succ _ k]
  have e : ∀ i ∈ range k, (i.factorial : ℚ) * (((k + 1 : ℕ) : ℚ) - i) * u (n + (k + 1) - 1 - i)
      = (i.factorial : ℚ) * ((k : ℚ) - i) * u (n + 1 + k - 1 - i)
        + (i.factorial : ℚ) * u (n + k - i) := by
    intro i hi
    have a1 : n + (k + 1) - 1 - i = n + k - i := by omega
    have a2 : n + 1 + k - 1 - i = n + k - i := by omega
    rw [a1, a2]; push_cast; ring
  rw [sum_congr rfl e, sum_add_distrib]
  have a3 : n + (k + 1) - 1 - k = n := by omega
  have a4 : n + k - k = n := by omega
  rw [a3, a4]
  have a5 : n + 1 + k = n + (k + 1) := by omega
  rw [a5]
  push_cast
  ring

lemma B_succ (u : ℕ → ℚ) (n k : ℕ) :
    B u (n + 1) k = (k + 2) * B u n (k + 1) + ∑ j ∈ range (k + 1), B u n j := by
  rw [sumB, B, B, Num_succ, Nat.factorial_succ (k + 1)]
  push_cast
  field_simp
  ring

noncomputable def u (m : ℕ) : ℚ := -h (m + 2)

lemma B0 (k : ℕ) : B u 0 k = 1 := by
  have hs := star k
  rw [sum_range_succ, Nat.sub_self, h1] at hs
  have hc := conv (k + 1)
  rw [if_neg (by omega), sum_range_succ, sum_range_succ, Nat.sub_self, h0,
    show k + 1 - k = 1 by omega, h1] at hc
  have e1 : ∀ i ∈ range k, (i.factorial : ℚ) * ((k : ℚ) - i) * u (0 + k - 1 - i)
      = - ((i.factorial : ℚ) * (h (k - i + 1) * ((k - i : ℕ) + 1)))
        + (i.factorial : ℚ) * h (k + 1 - i) := by
    intro i hi
    have hi' := mem_range.mp hi
    have a1 : 0 + k - 1 - i + 2 = k - i + 1 := by omega
    have a2 : k + 1 - i = k - i + 1 := by omega
    rw [u, a1, a2, Nat.cast_sub hi'.le]
    ring
  rw [B, Num, sum_congr rfl e1, sum_add_distrib, sum_neg_distrib, u, zero_add, hs]
  rw [div_eq_one_iff_eq (by positivity), Nat.factorial_succ]
  push_cast
  simp at hc ⊢
  have hf : ((k + 1).factorial : ℚ) = (k + 1) * k.factorial := by
    push_cast [Nat.factorial_succ]; ring
  linear_combination (-1) * hc + hf

lemma AB (n k : ℕ) : (A n k : ℚ) = B u n k := by
  induction n generalizing k with
  | zero => simp [A, B0]
  | succ n ih =>
    rw [B_succ, A]
    push_cast
    rw [ih]
    simp [ih]

theorem solution_main : ∀ n : ℕ, (A n 0 : ℚ) = A003319 (n + 2) := by
  intro n
  rw [AB, B, Num]
  have h2 : coeff (n + 2) (2 : ℚ⟦X⟧) = 0 := by
    rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm, coeff_C]
    simp
  simp [u, h, A003319, F, h2]

end OMA.S_oeis_a370380

theorem OMA.solution : type_of% @OMA.S_oeis_a370380.main := OMA.S_oeis_a370380.solution_main
