import Mathlib

/-!
# The full ordered product under the reversal map

Daniel Kaplan and Travis Schedler, *Multiplicative preprojective algebras are
2-Calabi-Yau*, Corollary 2.5.
https://arxiv.org/abs/1905.12025

The ordered list consists of the signed units g_a raised to the powers ε(a).
Equation (2.4) says the reversal map θ conjugates each unit by the product of
the preceding units. The map sends the full reversed product to the original
product in the quotient algebra. Both maps act on the groups of units of
the localization and the quotient, respectively.
-/

namespace OMA.S_arxiv_1905_12025

theorem main : ∀ {G H : Type} [Group G] [Group H]
    (factors : List G) (π θ : G →* H),
    (∀ (left right : List G) (g : G), factors = left ++ g :: right →
      θ g = π left.prod * π g * (π left.prod)⁻¹) →
    θ factors.reverse.prod = π factors.prod := by
  sorry

end OMA.S_arxiv_1905_12025
