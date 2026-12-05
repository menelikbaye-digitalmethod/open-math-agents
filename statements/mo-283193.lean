import Mathlib

/-!
# The Amitsur-Levitzki identity for 2 x 2 matrices

The question recalls the Amitsur-Levitzki theorem: the algebra `M_n(ℂ)` satisfies the standard
polynomial identity
`p(x_1, ..., x_{2n}) = ∑_{σ ∈ S_{2n}} sign(σ) x_{σ(1)} ⋯ x_{σ(2n)}`.

This file formalizes only the special case `n = 2`: for any four `2 × 2` matrices over a commutative
ring `R` (in particular over `ℂ`), the signed sum over all 24 permutations of the products
`x_{σ(0)} x_{σ(1)} x_{σ(2)} x_{σ(3)}` vanishes. The theorem for general `n` and the question's actual
ask (the smallest degree of an identity in two variables) are not formalized.

Source: https://mathoverflow.net/questions/283193
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_283193

theorem main : ∀ (R : Type) [CommRing R] (x : Fin 4 → Matrix (Fin 2) (Fin 2) R),
    ∑ σ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : ℤ) • (x (σ 0) * x (σ 1) * x (σ 2) * x (σ 3)) = 0 := by
  sorry

end OMA.S_mo_283193
