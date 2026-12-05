import Mathlib

/-!
# Is a circle action on `M_n` necessarily inner?

Source: https://mathoverflow.net/questions/136770
Credit: @futurum-dev

Question (MathOverflow 136770). An action `α` of a locally compact topological group `G` on a
unital `C*`-algebra `A` is called inner if there exists a continuous group homomorphism
`u : G → U(A)` such that `α_g(a) = u_g a u_g*` for all `g ∈ G` and all `a ∈ A`. Given a
continuous action `α : S¹ → Aut(M_n(ℂ))`, does it follow that `α` is inner?

`main` states the positive answer: for every `n : ℕ` and every continuous action
`α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)` (meaning that
`ζ ↦ α ζ A` is continuous for every matrix `A`), there exists a continuous group homomorphism
`u : Circle →* Matrix.unitaryGroup (Fin n) ℂ` such that `α ζ A = u ζ * A * star (u ζ)` for
all `ζ : Circle` and `A : Matrix (Fin n) (Fin n) ℂ`.
-/

namespace OMA.S_mo_136770

theorem main :
    ∀ (n : ℕ)
      (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)),
      (∀ A : Matrix (Fin n) (Fin n) ℂ, Continuous fun ζ : Circle => α ζ A) →
      ∃ u : Circle →* Matrix.unitaryGroup (Fin n) ℂ,
        Continuous u ∧
        ∀ (ζ : Circle) (A : Matrix (Fin n) (Fin n) ℂ),
          α ζ A = (u ζ : Matrix (Fin n) (Fin n) ℂ) * A * star (u ζ : Matrix (Fin n) (Fin n) ℂ) := by
  sorry

end OMA.S_mo_136770
