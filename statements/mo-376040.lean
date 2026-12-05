import Mathlib

/-!
# Density of ratios of multiplicative orders

Source: https://mathoverflow.net/questions/376040
Author: Superguy

The tolerance is an arbitrary positive real number. The prime is
required to be coprime to both bases so that both orders are defined
in the usual multiplicative groups modulo that prime.
-/

namespace OMA.S_mo_376040

theorem main :
    ∀ a b : ℕ, 1 < a → 1 < b → Nat.Coprime a b →
      ∀ c ε : ℝ, 0 < c → 0 < ε →
        ∃ p : ℕ, Nat.Prime p ∧ ¬ p ∣ a ∧ ¬ p ∣ b ∧
          |(orderOf (a : ZMod p) : ℝ) / (orderOf (b : ZMod p) : ℝ) - c| < ε := by
  sorry

end OMA.S_mo_376040
