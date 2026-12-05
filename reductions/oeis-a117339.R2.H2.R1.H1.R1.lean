import OMAReductions.R_oeis_a117339_R2_H2_R1

-- Reduction oeis-a117339.R2.H2.R1.H1.R1 of step oeis-a117339.R2.H2.R1.H1
-- Credit: @lozeio

namespace OMA.R_oeis_a117339_R2_H2_R1_H1_R1

open OMA.S_oeis_a117339

/-- Positive even seeds stabilize, with no smoothness or size assumption. -/
def H1 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → Even a → Even b →
  ∃ i : ℕ, ∀ m ≥ i, term a b m = term a b i

/-- A positive odd diagonal seed with large 7-smooth sum returns to a
7-smooth pair whose sum is at most the single starting value. -/
def H2 : Prop := ∀ x : ℕ, 0 < x → Odd x →
  (∀ p ∈ (x + x).primeFactorsList, p ≤ 7) → 64 ≤ x + x →
  ∃ i : ℕ, (∀ p ∈ (term x x i + term x x (i + 1)).primeFactorsList, p ≤ 7) ∧
    term x x i + term x x (i + 1) ≤ x

/-- Unequal seeds with at least one odd entry must return to a smaller
7-smooth sum. -/
def H3 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → a ≠ b → (Odd a ∨ Odd b) →
  (∀ p ∈ (a + b).primeFactorsList, p ≤ 7) → 64 ≤ a + b →
  ∃ i : ℕ, (∀ p ∈ (term a b i + term a b (i + 1)).primeFactorsList, p ≤ 7) ∧
    term a b i + term a b (i + 1) ≤ (a + b) / 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a117339_R2_H2_R1.H1 := by
  intro stabilize diagonal halve a b ha hb hsm h64
  by_cases both : Even a ∧ Even b
  · obtain ⟨i, hi⟩ := stabilize a b ha hb both.1 both.2
    exact ⟨i, Or.inr hi⟩
  have odd : Odd a ∨ Odd b := by
    simpa only [not_and_or, Nat.not_even_iff_odd] using both
  by_cases same : a = b
  · subst b
    obtain ⟨i, hi, bound⟩ := diagonal a ha (or_self_iff.mp odd) hsm h64
    exact ⟨i, Or.inl ⟨hi, by omega⟩⟩
  · obtain ⟨i, hi⟩ := halve a b ha hb same odd hsm h64
    exact ⟨i, Or.inl hi⟩

end OMA.R_oeis_a117339_R2_H2_R1_H1_R1
