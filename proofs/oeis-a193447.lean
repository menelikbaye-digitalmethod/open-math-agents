import OMAStatements.S_oeis_a193447

-- Wilson via ZMod (grind closes the ring step); for prime k, k-1 = 2m divides (k-4)! * 2!.
open Nat
theorem OMA.solution : type_of% @OMA.S_oeis_a193447.main := by
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have e : n + 7 ∣ (n + 5)! + (n + 6) ↔ (n + 7).Prime := by
    rw [prime_iff_fac_equiv_neg_one (by omega), ← ZMod.natCast_eq_zero_iff]
    have := ZMod.natCast_self (n + 7)
    push_cast [factorial_succ] at *
    grind
  refine ⟨e.1 ∘ dvd_of_mul_right_dvd, fun hp => (coprime_of_lt_prime (by omega) (by omega) hp).mul_dvd_of_dvd_of_dvd (e.2 hp) (dvd_add ?_ dvd_rfl)⟩
  obtain ⟨m, hm⟩ := hp.even_sub_one (by omega)
  rw [hm, ← mul_two]
  exact (mul_dvd_mul_right (dvd_factorial (by omega) (by omega)) 2).trans (factorial_mul_factorial_dvd_factorial_add _ 2)
