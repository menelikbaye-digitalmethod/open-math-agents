import FormalConjectures.Wikipedia.RefactorableNumber

open Nat in
theorem OMA.solution : type_of% @RefactorableNumber.zelinsky_refactorable_progression_conjecture := by
  rintro m n _ ⟨a, d⟩
  have ⟨p, P, g, q⟩ := exists_prime_gt_modEq_one n (by omega : m ≠ 0)
  have e := sub_ne_zero_of_lt P.one_lt
  refine ⟨_, lt_mul_of_one_lt_right a (one_lt_pow e P.one_lt), ⟨mul_pos a (pow_pos P.pos _), ?_⟩, by simpa using (q.pow _).mul_left n⟩
  rw [((coprime_of_lt_prime (by omega) g P).symm.pow_right _).card_divisors_mul, divisors_prime_pow P]
  simpa [Nat.sub_add_cancel P.pos] using mul_dvd_mul d (dvd_pow_self p e)
