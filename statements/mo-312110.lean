import Mathlib

namespace OMA.S_mo_312110

/-- A Freiman-type of question for sets with small doubling costant.
Source: https://mathoverflow.net/questions/312110 -/
def triples (n : ℕ) (L : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (L.product (L.product L)).filter (fun p =>
    p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
      (p.1 + p.2.1 = p.2.2 ∨ n - (p.1 + p.2.1) = p.2.2))

/-- Arithmetic structure forced by the triple count: the ordinary (integer,
not modular) additive energy is of cubic order with an absolute constant
independent of the original density. -/
theorem main : ∀ (c : ℝ) (n ℓ : ℕ) (L : Finset ℕ),
    0 < c → 0 < n → 0 < ℓ → L ⊆ Finset.Icc 1 ((n - 1) / 2) →
    L.card = ℓ → (ℓ : ℝ) ≥ c * n → ℓ * (ℓ - 1) < 4 * (triples n L).card →
    ℓ ^ 3 < 32 * L.addEnergy L := by sorry
end OMA.S_mo_312110
