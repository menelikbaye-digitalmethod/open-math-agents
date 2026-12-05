import OMAReductions.R_mo_301581_R1

-- Reduction mo-301581.R1.H2.R1 of step mo-301581.R1.H2
-- Credit: @journeyseeker29-dotcom
--
-- Split of H2 at n = 10000: H1 is the bounded range n ≤ 10000 (a finite check),
-- H2 is the tail n > 10000.

namespace OMA.R_mo_301581_R1_H2_R1


open OMA.R_mo_301581_R1

/-- H2 on the bounded range `n ≤ 10000`. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 10000 → 1 < n → ¬ (∃ s : ℕ, 2 ≤ s ∧ s ≤ 4 ∧ s ≤ n ∧ (∀ q ∈ (n - s).primeFactors, q % 4 = 3 → Even (padicValNat q (n - s)))) → ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + Nat.centralBinom c + Nat.centralBinom d

/-- H2 on the tail `n > 10000`. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → 1 < n → ¬ (∃ s : ℕ, 2 ≤ s ∧ s ≤ 4 ∧ s ≤ n ∧ (∀ q ∈ (n - s).primeFactors, q % 4 = 3 → Even (padicValNat q (n - s)))) → ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + Nat.centralBinom c + Nat.centralBinom d

theorem main : H1 → H2 → OMA.R_mo_301581_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 10000
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_mo_301581_R1_H2_R1
