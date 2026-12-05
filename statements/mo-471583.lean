import Mathlib

/-!
# Does the product bound imply the abc conjecture?

Source: https://mathoverflow.net/questions/471583
-/

namespace OMA.S_mo_471583

/-- The product of the distinct prime factors of a natural number. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- An abc triple consists of pairwise coprime positive integers with (a + b = c). -/
def IsABCTriple (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧
    a.Coprime b ∧ a.Coprime c ∧ b.Coprime c

/-- For each positive ε, the constant is uniform over all abc triples. -/
def ProductBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ a b c : ℕ, IsABCTriple a b c →
      ((a * b * c : ℕ) : ℝ) < C * (radical (a * b * c) : ℝ) ^ (3 * (1 + ε))

def ABCBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ a b c : ℕ, IsABCTriple a b c →
      (c : ℝ) < C * (radical (a * b * c) : ℝ) ^ (1 + ε)

theorem main : ProductBound → ABCBound := by
  sorry

end OMA.S_mo_471583
