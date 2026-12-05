import OMAReductions.R_oeis_a004432_R2

-- Credit: @MattGaiser

namespace OMA.R_oeis_a004432_R2_H4_R1

/-- A splitting prime below 132 for at least 5 odd prime factors below the 32-bit bound. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n < 2 ^ 32 → 5 ≤ (n.primeFactors.erase 2).card →
    (∀ p ∈ n.primeFactors.erase 2, p % 8 = 1 ∨ p % 8 = 3) →
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 131 ∧ ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (n : ZMod p) = 0

/-- A splitting prime below 132 for at least 6 odd prime factors below the 34-bit bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n < 2 ^ 34 → 6 ≤ (n.primeFactors.erase 2).card →
    (∀ p ∈ n.primeFactors.erase 2, p % 8 = 1 ∨ p % 8 = 3) →
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 131 ∧ ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (n : ZMod p) = 0

/-- A splitting prime below 132 for at least 7 odd prime factors below the 36-bit bound. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → n < 2 ^ 36 → 7 ≤ (n.primeFactors.erase 2).card →
    (∀ p ∈ n.primeFactors.erase 2, p % 8 = 1 ∨ p % 8 = 3) →
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 131 ∧ ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (n : ZMod p) = 0

/-- A splitting prime below 132 for at least 8 odd prime factors below the 39-bit bound. -/
def H4 : Prop :=
  ∀ n : ℕ, 0 < n → n < 2 ^ 39 → 8 ≤ (n.primeFactors.erase 2).card →
    (∀ p ∈ n.primeFactors.erase 2, p % 8 = 1 ∨ p % 8 = 3) →
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 131 ∧ ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (n : ZMod p) = 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a004432_R2.H4 := by
  intro five six seven eight n hl hu hf
  let k := (n.primeFactors.erase 2).card
  change 2 ^ (22 + 2 * k) ≤ n ∨ _
  by_cases bound : 2 ^ (22 + 2 * k) ≤ n
  · exact Or.inl bound
  right
  have hn : 0 < n := by omega
  have hk : 5 ≤ k := by
    by_contra! few
    have hpow : 2 ^ (22 + 2 * k) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
    exact bound (hpow.trans hl)
  have hlt := Nat.lt_of_not_ge bound
  rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ 8 ≤ k by omega) with h | h | h | h
  · rw [h] at hlt
    exact five n hn hlt hk hf
  · rw [h] at hlt
    exact six n hn hlt (by change 6 ≤ k; omega) hf
  · rw [h] at hlt
    exact seven n hn hlt (by change 7 ≤ k; omega) hf
  · exact eight n hn hu h hf

end OMA.R_oeis_a004432_R2_H4_R1
