import OMAStatements.S_oeis_a267235

-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Credit: ＠zanperko (Žan Perko), shorter proof

open Finset PowerSeries

set_option maxRecDepth 20000 in
open OMA.S_oeis_a267235 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267235.main := by
  have F : ∀ m, ∑ x ∈ range (m+1), (x:ℚ) = m*(m+1)/2 ∧ ∑ x ∈ range (m+1), (x:ℚ)*x = m*(m+1)*(2*m+1)/6 ∧
      ∑ x ∈ range (m+1), (x:ℚ)*(x*x) = (m*(m+1)/2)^2 ∧
      ∑ x ∈ range (m+1), (x:ℚ)*(x*(x*x)) = m*(m+1)*(2*m+1)*(3*m^2+3*m-1)/30 := by
    intro m; induction m <;> simp_all [sum_range_succ] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have H : ∀ n, (a n : ℚ) = (60*n^6+197*n^5+180*n^4+45*n^3-2*n)/60 := by
    intro n
    have R : ∀ v c, v ∈ range (n+1) → ∑ x ∈ range (n+1), (if x < v then c else 0 : ℚ) = v * c := by
      intro v c h; simp at h; simp [← sum_filter, show (range (n+1)).filter (· < v) = range v by ext; simp; omega]
    have G : ∀ x (A B : ℕ → ℚ), x ∈ range (n+1) → ∑ y ∈ range (n+1), (if x = y then A y else B y) =
        A x - B x + ∑ y ∈ range (n+1), B y := by
      intro x A B h; rw [sum_ite, filter_eq, filter_ne, if_pos h, sum_singleton, sum_erase_eq_sub h]; ring
    have E : ∀ p q r s t u : ℕ, (if ok p q r s t u then 1 else 0 : ℕ) =
      if p = q then (if r < q ∧ s < q ∧ t < q ∧ u < q then 1 else 0) else
      if q = r then (if s < r ∧ t < r ∧ u < r then 1 else 0) else
      if r = s then (if t < s ∧ u < s then 1 else 0) else if s = t then (if u < t then 1 else 0) else 1 := by
      intros; split_ifs <;> simp only [ok] at * <;> omega
    simp only [a, card_filter, sum_product, E]
    push_cast
    simp (disch := assumption) only [ite_and, sum_ite_irrel, R, G, sum_add_distrib, sum_sub_distrib, sum_const,
      card_range, smul_zero, mul_one, nsmul_eq_mul]
    simp only [F n]
    push_cast
    ring
  refine ⟨fun n h => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h; qify; simp [H]; ring, ?_⟩
  rw [show ((1 - X)^7 : ℚ⟦X⟧) = 1 - C 7 * X^1 + C 21 * X^2 - C 35 * X^3 + C 35 * X^4 - C 21 * X^5 + C 7 * X^6 - X^7 by
      simp only [map_ofNat]; ring,
    show (X * (8 + 167 * X + 397 * X ^ 2 + 147 * X ^ 3 + X ^ 4) : ℚ⟦X⟧) =
      C 8 * X^1 + C 167 * X^2 + C 397 * X^3 + C 147 * X^4 + X^5 by simp only [map_ofNat]; ring]
  ext n
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow',
    coeff_mk, coeff_X_pow]
  rcases n with _|_|_|_|_|_|_|m <;> simp [H] <;> ring
