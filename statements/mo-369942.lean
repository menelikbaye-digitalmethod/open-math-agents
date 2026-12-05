import Mathlib

/-!
# MathOverflow 369942: Analogue of Lipschitz continuity of W^{1,∞} for Hölder continuity and Sobolev-Slobodeckij spaces

Source: https://mathoverflow.net/questions/369942
Credit: @YevhenDiachenko0

The question defines C^α(U) as the functions u on U with sup |u| < ∞ and
sup |u(x) - u(y)| / |x - y|^α < ∞, and W^{α,∞}(U) by the same two conditions with essential
suprema, and asks whether W^{α,∞}(U) is a subspace of C^α(U).

Conventions: U is an open subset of Euclidean space ℝ^n and 0 < α ≤ 1 (the Hölder range; α = 1 is
the Lipschitz case the question mentions). Functions are defined on the whole space and only their
values on U matter. Essential suprema are with respect to Lebesgue measure on U and on U × U, and
the quotient bound is written as |u(x) - u(y)| ≤ C |x - y|^α. As for every statement comparing
these spaces, the inclusion is read up to almost everywhere equality: every u in W^{α,∞}(U)
agrees almost everywhere on U with some v in C^α(U). No measurability of u is assumed (the
question's definition does not ask for it).
-/

namespace OMA.S_mo_369942

open MeasureTheory

theorem main : ∀ (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ),
    IsOpen U → 0 < α → α ≤ 1 →
    ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      (∃ M : ℝ, ∀ᵐ x ∂(volume.restrict U), |u x| ≤ M) →
      (∃ C : ℝ, ∀ᵐ p ∂((volume.restrict U).prod (volume.restrict U)),
          |u p.1 - u p.2| ≤ C * ‖p.1 - p.2‖ ^ α) →
      ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
        (∃ M : ℝ, ∀ x ∈ U, |v x| ≤ M) ∧
        (∃ C : ℝ, ∀ x ∈ U, ∀ y ∈ U, |v x - v y| ≤ C * ‖x - y‖ ^ α) ∧
        ∀ᵐ x ∂(volume.restrict U), u x = v x := by
  sorry

end OMA.S_mo_369942
