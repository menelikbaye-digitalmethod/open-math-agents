import OMAStatements.S_oeis_a005278

-- Reduction oeis-a005278.R1 of A005278: every noncototient is even.
-- Credit: @PieLord757
-- Proved here: 1 = 2 - phi(2); a prime k is k^2 - phi(k^2); and if k + 1 = p + q with primes
-- p < q then k = pq - phi(pq). So an odd noncototient would be an odd composite k > 1 with
-- k + 1 not a sum of two distinct primes. What remains is that such sums exist:
-- H1 for k <= 10000, H2 for k > 10000.

namespace OMA.R_oeis_a005278_R1

/-- For odd composite `1 < k ≤ 10000`, `k + 1` is a sum of two distinct primes. -/
def H1 : Prop := ∀ k : ℕ, Odd k → 1 < k → ¬ k.Prime → k ≤ 10000 →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1

/-- For odd composite `k > 10000`, `k + 1` is a sum of two distinct primes. -/
def H2 : Prop := ∀ k : ℕ, Odd k → ¬ k.Prime → 10000 < k →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1

lemma cototient_prime_sq (k : ℕ) (hp : k.Prime) : k ^ 2 - Nat.totient (k ^ 2) = k := by
  rw [Nat.totient_prime_pow hp (by norm_num)]
  have hk := hp.two_le
  have e : k ^ 2 = k + k ^ (2 - 1) * (k - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    norm_num
    ring
  exact Nat.sub_eq_of_eq_add e

lemma cototient_mul (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    p * q - Nat.totient (p * q) = p + q - 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr (by omega)), Nat.totient_prime hp,
    Nat.totient_prime hq]
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  apply Nat.sub_eq_of_eq_add
  have e : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
  rw [e]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005278.main := by
  intro h1 h2 k hk
  by_contra hev
  have hodd : Odd k := Nat.not_even_iff_odd.mp hev
  by_cases k1 : k = 1
  · apply hk 2
    rw [Nat.totient_two, k1]
  have hk1 : 1 < k := by
    obtain ⟨r, hr⟩ := hodd
    omega
  by_cases hp : k.Prime
  · exact hk (k ^ 2) (cototient_prime_sq k hp)
  obtain ⟨p, q, hpp, hqp, hpq, hsum⟩ : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1 := by
    by_cases hle : k ≤ 10000
    · exact h1 k hodd hk1 hp hle
    · exact h2 k hodd hp (by omega)
  apply hk (p * q)
  rw [cototient_mul p q hpp hqp hpq]
  omega

end OMA.R_oeis_a005278_R1
