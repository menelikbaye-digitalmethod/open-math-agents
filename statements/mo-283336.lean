import Mathlib

/-!
# An infinite chain of proper retracts starting from a finitely presented group

Source: https://mathoverflow.net/questions/283336
Credit: @petepp2

`H` is a retract of `G` if there are homomorphisms `g : G → H`, `f : H → G` with `g ∘ f = id`;
the retract is proper if the retraction `g` is not injective. Is there an infinite sequence of
groups `(Hᵢ)` with `H₁` finitely presented and `Hᵢ₊₁` a proper retract of `Hᵢ` for all `i`?

We state the positive answer (indices start at `0`).
-/

namespace OMA.S_mo_283336

/-- MathOverflow 283336: there is an infinite chain of proper retracts starting from a finitely
presented group. -/
theorem main : ∃ (H : ℕ → Type) (_ : ∀ i, Group (H i)), Group.IsFinitelyPresented (H 0) ∧
    ∀ i, ∃ (g : H i →* H (i + 1)) (f : H (i + 1) →* H i),
      g.comp f = MonoidHom.id (H (i + 1)) ∧ ¬ Function.Injective g := by
  sorry

end OMA.S_mo_283336
