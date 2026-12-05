import OMAStatements.S_oeis_a192238

/-!
Proof. With n = k + 4 one has p (k+3) = (X + k + 3) (X + k + 2) p (k+1) and
p (k+2) = (X + k + 2) p (k+1), so the combination of the three polynomials in the recurrence is
exactly (X^2 - X - 1) * p (k+1); reduction modulo X^2 - X - 1 is linear and kills it.
-/

open Polynomial OMA.S_oeis_a192238

theorem OMA.solution : type_of% @OMA.S_oeis_a192238.main := by
  rintro (_|_|_|_|k) _ <;> try omega
  have h n : a n = lcoeff ℤ 0 (modByMonicHom _ (p (n - 1))) := rfl
  simp only [h, ← smul_eq_mul, ← map_smul, ← map_add]
  convert map_zero (lcoeff ℤ 0) using 2
  exact (modByMonic_eq_zero_iff_dvd (by monicity!)).2
    ⟨p (k + 1), by simp [p, smul_eq_C_mul]; ring⟩
