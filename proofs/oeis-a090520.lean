import OMAStatements.S_oeis_a090520

-- Problem: A090520: Primes arising in A090519, or 0 if A090519(n)= 0.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! By Bertrand's postulate there is a prime p with M/4 < p <= 2 (M/4), so M/p is 2 or 3, a
prime, for every M >= 4 (the argument of the merged proof proofs/oeis-a090519.lean on main). So a
prime p with floor(10^n / p) prime exists for n >= 1, A090519(n) is the least one, and the prime
floor(10^n / A090519(n)) is not 0. -/

namespace OMA.P_oeis_a090520

theorem prime_quotient (M : ℕ) (hM : 4 ≤ M) : ∃ p : ℕ, p.Prime ∧ (M / p).Prime := by
  obtain ⟨p, hp, hlow, hhigh⟩ := Nat.exists_prime_lt_and_le_two_mul (M / 4) (by omega)
  have hlo : 2 ≤ M / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
  have hhi : M / p < 4 := (Nat.div_lt_iff_lt_mul hp.pos).2 (by omega)
  refine ⟨p, hp, ?_⟩
  interval_cases h : M / p <;> decide

end OMA.P_oeis_a090520

open OMA.S_oeis_a090520 in
theorem OMA.solution : type_of% @OMA.S_oeis_a090520.main := by
  classical
  intro n hn
  have h10 : 10 ^ 1 ≤ 10 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hex : ∃ p : ℕ, p.Prime ∧ (10 ^ n / p).Prime :=
    OMA.P_oeis_a090520.prime_quotient (10 ^ n) (by omega)
  have hA : A090519 n = Nat.find hex := by
    unfold A090519
    rw [dif_pos hex]
  have hspec := Nat.find_spec hex
  unfold a
  rw [if_pos hex, hA]
  exact hspec.2.ne_zero
