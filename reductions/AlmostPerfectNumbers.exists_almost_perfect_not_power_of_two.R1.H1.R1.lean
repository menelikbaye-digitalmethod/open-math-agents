import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1

-- Reduction AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R1 of step
-- AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1
-- Credit: @journeyseeker29-dotcom

/-! Proved here: in `1 + (2 ^ (a + 1) - 1) σ(m) = 2 ^ (a + 1) m` the left side minus one is odd,
so `σ(m)` is odd, and an odd `m` with odd `σ(m)` is a perfect square (for an odd prime `p`,
`σ(p ^ k) = 1 + p + ... + p ^ k` is a sum of `k + 1` odd numbers, odd exactly when `k` is even;
`σ` is multiplicative). This is the classical fact that the odd part of an almost perfect
number `2 ^ a m` must be a square. The remaining cases, with `m` an odd square, are split
into `a = 1` and `a ≥ 2`. -/

namespace OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1

open scoped ArithmeticFunction.sigma

/-- `a = 1`, `m` an odd square greater than one. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 1 < m → IsSquare m → ¬ (1 + (2 ^ 2 - 1) * σ 1 m = 2 * (2 ^ 1 * m))

/-- `a ≥ 2`, `m` an odd square greater than one. -/
def H2 : Prop :=
  ∀ a m : ℕ, 2 ≤ a → Odd m → 1 < m → IsSquare m →
    ¬ (1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m))

lemma sum_pow_mod_two (p k : ℕ) (hp : p % 2 = 1) :
    (∑ i ∈ Finset.range (k + 1), p ^ i) % 2 = (k + 1) % 2 := by
  rw [Finset.sum_nat_mod]
  have h : ∀ i ∈ Finset.range (k + 1), p ^ i % 2 = 1 := fun i _ => by
    rw [Nat.pow_mod, hp]; simp
  rw [Finset.sum_congr rfl h]
  simp

lemma isSquare_of_odd_sigma (m : ℕ) : Odd m → Odd (σ 1 m) → IsSquare m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hm hs
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at hs
    have hpo : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h | h
      · have h0 : p ^ k % 2 = 0 := by rw [Nat.pow_mod, h, zero_pow hk.ne']; rfl
        have h1 := Nat.odd_iff.mp hm
        omega
      · exact h
    have h := sum_pow_mod_two p k hpo
    have hs' := Nat.odd_iff.mp hs
    have hk2 : k % 2 = 0 := by omega
    exact ⟨p ^ (k / 2), by rw [← pow_add]; congr 1; omega⟩
  | zero => intro h; exact absurd h (by decide)
  | one => intro _ _; exact ⟨1, rfl⟩
  | coprime a b _ _ hab iha ihb =>
    intro hm hs
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab] at hs
    obtain ⟨hsa, hsb⟩ := Nat.odd_mul.mp hs
    obtain ⟨hma, hmb⟩ := Nat.odd_mul.mp hm
    exact (iha hma hsa).mul (ihb hmb hsb)

theorem main : H1 → H2 →
    OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1.H1 := by
  intro h1 h2 a m ha hm hm1 heq
  have hodd : Odd ((2 ^ (a + 1) - 1) * σ 1 m) := by
    rw [Nat.odd_iff]; omega
  have hsq := isSquare_of_odd_sigma m hm (Nat.odd_mul.mp hodd).2
  rcases Nat.lt_or_ge a 2 with h | h
  · have ha1 : a = 1 := by omega
    subst ha1
    exact h1 m hm hm1 hsq heq
  · exact h2 a m h hm hm1 hsq heq

end OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1
