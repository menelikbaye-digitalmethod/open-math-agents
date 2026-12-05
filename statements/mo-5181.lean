import Mathlib

/-!
# Are smooth functions on an uncountable sum continuous?

Source: https://mathoverflow.net/questions/5181 (Andrew Stacey, CC BY-SA 2.5).
Credit: @jeremyfo

The source: consider the linear space `∑_ℝ ℝ` (the direct sum of copies of `ℝ` indexed by
`ℝ`). Equip it with the finest locally convex topology such that all of the inclusions of
finite summands are continuous; all linear functionals `∑_ℝ ℝ → ℝ` are then continuous.
Define the family of smooth curves to be those curves `c : ℝ → ∑_ℝ ℝ` with the property that
`ψ ∘ c : ℝ → ℝ` is smooth for all continuous linear maps `ψ : ∑_ℝ ℝ → ℝ`. Define the family
of smooth functions to be those `f : ∑_ℝ ℝ → ℝ` for which `f ∘ c : ℝ → ℝ` is smooth for all
smooth curves `c`. Are all smooth functions continuous?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* `∑_ℝ ℝ` is the space of finitely supported functions `ℝ → ℝ` (Mathlib's `ℝ →₀ ℝ`), and
  smooth means infinitely differentiable.
* As the source notes (and a comment confirms), the topology is the finest locally convex
  topology on the space, and every linear functional is continuous for it; so the smooth
  curves are tested against all linear functionals.
* The finest locally convex topology is the one defined by all seminorms on the space. So
  continuity of `f` at `x` is stated as: for every `ε > 0` there is a seminorm `p` such that
  `|f y - f x| < ε` whenever `p (y - x) < 1`.

Status, from the answer under the source (not part of the statement): the answer gives a
smooth discontinuous function on a different space (`ℝ^ℕ × ℝ^(ℕ)`), and says that its first
argument for `∑_ℝ ℝ` was too quick; the question for `∑_ℝ ℝ` is not settled there.
-/

namespace OMA.S_mo_5181

open scoped ContDiff

theorem main :
    ∀ f : (ℝ →₀ ℝ) → ℝ,
      (∀ c : ℝ → (ℝ →₀ ℝ),
        (∀ ψ : (ℝ →₀ ℝ) →ₗ[ℝ] ℝ, ContDiff ℝ ∞ fun t : ℝ => ψ (c t)) →
        ContDiff ℝ ∞ fun t : ℝ => f (c t)) →
      ∀ x : ℝ →₀ ℝ, ∀ ε : ℝ, 0 < ε →
        ∃ p : Seminorm ℝ (ℝ →₀ ℝ), ∀ y : ℝ →₀ ℝ, p (y - x) < 1 → |f y - f x| < ε := by
  sorry

end OMA.S_mo_5181
