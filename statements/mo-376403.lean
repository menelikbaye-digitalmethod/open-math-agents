import Mathlib

/-!
# A countable analogue of Fodor's lemma

Source: https://mathoverflow.net/questions/376403
Credit: @marcusbuffett

Question (MathOverflow 376403, 2020). Let `α` be a countable limit ordinal. Does there exist a
weakly increasing, regressive function `f : α → α` whose image is cofinal in `α`? Here
"regressive" means `f(β) < β` for all `0 < β < α`, and "weakly increasing" means
`f(β) ≤ f(γ)` for all `β ≤ γ < α`.

`main` states the positive answer: for every countable limit ordinal `α` such an `f` exists.

Conventions:
* A function `α → α` is modelled as `f : Ordinal → Ordinal` together with the requirement that
  `f β < α` for every `β < α`; values of `f` outside `α` are irrelevant.
* "Limit ordinal" is `Order.IsSuccLimit α` (in particular `α ≠ 0`); "countable" is
  `α.card ≤ ℵ₀`.
* "Image cofinal in `α`" means that every `δ < α` is `≤ f β` for some `β < α`.
-/

open Ordinal Cardinal

namespace OMA.S_mo_376403

/-- Every countable limit ordinal `α` carries a weakly increasing regressive function `α → α`
whose image is cofinal in `α`. -/
theorem main :
    ∀ α : Ordinal.{0}, Order.IsSuccLimit α → α.card ≤ ℵ₀ →
      ∃ f : Ordinal.{0} → Ordinal.{0},
        (∀ β < α, f β < α) ∧
        (∀ β, 0 < β → β < α → f β < β) ∧
        (∀ β γ, β ≤ γ → γ < α → f β ≤ f γ) ∧
        (∀ δ < α, ∃ β < α, δ ≤ f β) := by
  sorry

end OMA.S_mo_376403
