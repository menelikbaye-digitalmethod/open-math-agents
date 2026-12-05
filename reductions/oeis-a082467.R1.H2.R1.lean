import OMAReductions.R_oeis_a082467_R1

-- Reduction oeis-a082467.R1.H2.R1 of step oeis-a082467.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a082467_R1_H2_R1

/-- Goldbach for composite midpoints when the prime 3 gives no partition. -/
def H1 : Prop :=
  ∀ n : ℕ, 1003 < n → ¬ Nat.Prime n → ¬ Nat.Prime (2 * n - 3) →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n

/-- Prime midpoints in a three-term prime progression of positive step divisible by 6. -/
def H2 : Prop :=
  ∀ n : ℕ, 1003 < n → Nat.Prime n → ¬ Nat.Prime (2 * n - 3) →
    ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t)

private theorem offsets_of_ordered_primes {n p q : ℕ} (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hpq : p < q) (hsum : p + q = 2 * n) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (n - k) ∧ Nat.Prime (n + k) := by
  have hp_pos : 0 < p := hp.pos
  have hleft : n - (n - p) = p := by omega
  have hright : n + (n - p) = q := by omega
  exact ⟨n - p, by omega, by omega, hleft.symm ▸ hp, hright.symm ▸ hq⟩

theorem main : H1 → H2 → OMA.R_oeis_a082467_R1.H2 := by
  intro hComposite hPrime n _ hn
  by_cases hThree : Nat.Prime (2 * n - 3)
  · exact offsets_of_ordered_primes Nat.prime_three hThree (by omega) (by omega)
  by_cases hnPrime : Nat.Prime n
  · obtain ⟨t, ht, htlt, hleft, hright⟩ := hPrime n hn hnPrime hThree
    exact ⟨6 * t, by omega, htlt, hleft, hright⟩
  · obtain ⟨p, q, hp, hq, hsum⟩ := hComposite n hn hnPrime hThree
    have hne : p ≠ q := by
      intro heq
      have hp_eq : p = n := by omega
      exact hnPrime (hp_eq ▸ hp)
    rcases lt_or_gt_of_ne hne with hpq | hqp
    · exact offsets_of_ordered_primes hp hq hpq hsum
    · exact offsets_of_ordered_primes hq hp hqp (by omega)

end OMA.R_oeis_a082467_R1_H2_R1
