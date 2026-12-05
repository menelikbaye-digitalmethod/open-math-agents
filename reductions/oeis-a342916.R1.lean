import OMAStatements.S_oeis_a342916

/-!
# Reduction R1 for oeis-a342916

Proved here: `n = 1` is impossible (`ψ 1 = 1`), and for a prime power `n = p ^ k` we have
`ψ n = p ^ (k - 1) (p + 1)` with `p ^ k + 1` coprime to `p`, so `n + 1 ∣ ψ n` forces
`p ^ k + 1 ≤ p + 1`, i.e. `k = 1`. What remains are the `n` with at least two distinct
prime factors, split into the squarefree case `H1` and the non-squarefree case `H2`.
-/

namespace OMA.R_oeis_a342916_R1

open OMA.S_oeis_a342916

/-- Squarefree `n` with at least two prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ IsPrimePow n → Squarefree n → ¬ n + 1 ∣ psi n

/-- Non-squarefree `n` that are not prime powers. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ IsPrimePow n → ¬ Squarefree n → ¬ n + 1 ∣ psi n

theorem psi_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    psi (p ^ k) = p ^ (k - 1) * (p + 1) := by
  unfold psi
  rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton, hp.factorization_pow,
    Finsupp.single_eq_same]

theorem prime_pow_case (p k : ℕ) (hp : p.Prime) (hk : 0 < k) (hd : p ^ k + 1 ∣ psi (p ^ k)) :
    k = 1 := by
  rw [psi_prime_pow p k hp hk] at hd
  have hcop : Nat.Coprime (p ^ k + 1) (p ^ (k - 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm]
    have he : p ^ k + 1 = 1 + p ^ (k - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel hk, add_comm]
    rw [he, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right p
  rw [mul_comm] at hd
  have h2 := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right hd)
  have h3 : p ^ k ≤ p ^ 1 := by rw [pow_one]; omega
  have := (Nat.pow_le_pow_iff_right hp.one_lt).mp h3
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342916.main := by
  intro h1 h2 n hn hd
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  · by_cases hpp : IsPrimePow n
    · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      have := prime_pow_case p k hp hk hd
      subst this
      rwa [pow_one]
    · by_cases hsq : Squarefree n
      · exact absurd hd (h1 n hn1 hpp hsq)
      · exact absurd hd (h2 n hn1 hpp hsq)
  · exfalso
    have : n = 1 := by omega
    subst this
    unfold psi at hd
    simp at hd

end OMA.R_oeis_a342916_R1
