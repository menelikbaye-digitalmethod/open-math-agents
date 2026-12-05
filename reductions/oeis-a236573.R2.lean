import OMAStatements.S_oeis_a236573

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a236573_R2

open OMA.S_oeis_a236573

/-- The finite prefix, including the four observed exceptions to the constraint `q ≤ n`. -/
def H1 : Prop := ∀ n : ℕ, 712 < n → n ≤ 2453 → ∃ k m : ℕ, Counted n k m

/-- A mixed Goldbach problem with the summands in two fixed prime sets.
The larger summand `p` is a prime such that `prime (p + 2) + 2` is prime. The smaller
summand `q` is a prime in the image of `m ↦ 2*m + 1 - φ(m)` on positive integers. -/
def H2 : Prop := ∀ n : ℕ, 2453 < n → ∃ p q m : ℕ,
  p.Prime ∧ (prime (p + 2) + 2).Prime ∧ q.Prime ∧
    0 < m ∧ q + Nat.totient m = 2 * m + 1 ∧ p + q = 2 * n ∧ q ≤ n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236573.main := by
  intro h₁ h₂ n hn
  by_cases hsmall : n ≤ 2453
  · exact h₁ n hn hsmall
  obtain ⟨p, q, m, hp, hindex, hq, hm, himage, hsum, hsmallq⟩ := h₂ n (by omega)
  have hphi := Nat.totient_le m
  have hmn : m < n := by omega
  have hp' : 2 * (n - m) + Nat.totient m - 1 = p := by omega
  have hq' : 2 * n - p = q := by omega
  refine ⟨n - m, m, by omega, hm, by omega, ?_⟩
  dsimp only
  rw [hp', hq']
  exact ⟨hp, hindex, hq⟩

end OMA.R_oeis_a236573_R2
