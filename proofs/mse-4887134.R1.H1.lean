import OMAReductions.R_mse_4887134_R1

-- Fermat's little theorem via Euler's theorem: 2 is coprime to the odd prime 3 * 2 ^ k + 1,
-- whose totient is 3 * 2 ^ k.

theorem OMA.solution : OMA.R_mse_4887134_R1.H1 := by
  intro k _ hp
  have h2 : Nat.Coprime 2 (3 * 2 ^ k + 1) := by
    rw [Nat.coprime_primes Nat.prime_two hp]
    have := Nat.two_pow_pos k
    omega
  have h := Nat.ModEq.pow_totient h2
  rwa [Nat.totient_prime hp, Nat.add_sub_cancel] at h
