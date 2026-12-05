import Mathlib

/-!
# Strong chains of uncountable functions and cardinal characteristics

Source: https://mathoverflow.net/questions/353944
Credit: @bry789123-star

A family of functions `⟨f_α : α < κ⟩` from `ω₁` to `ω₁` is a strong chain if for
`α < β < κ` the set `{ξ < ω₁ : f_β(ξ) ≤ f_α(ξ)}` is finite. The post states that the
existence of a strong chain of length `κ` implies `κ ≤ 𝔠`, and in particular that a
strong chain of length `ω₂` makes the Continuum Hypothesis fail. Both claims are stated
here (the length `κ` is a cardinal, indexed by the ordinals below its initial ordinal).
The post's actual question, about the effect of such chains on cardinal
characteristics of the continuum, is not what is stated here.
-/

namespace OMA.S_mo_353944

open Cardinal Ordinal

theorem main :
    (∀ (κ : Cardinal.{0})
      (f : Set.Iio κ.ord → Set.Iio (ω₁ : Ordinal.{0}) → Set.Iio (ω₁ : Ordinal.{0})),
      (∀ α β : Set.Iio κ.ord, α < β →
        {ξ : Set.Iio (ω₁ : Ordinal.{0}) | f β ξ ≤ f α ξ}.Finite) →
      κ ≤ 𝔠) ∧
    (∀ f : Set.Iio (ω_ 2 : Ordinal.{0}) → Set.Iio (ω₁ : Ordinal.{0}) →
        Set.Iio (ω₁ : Ordinal.{0}),
      (∀ α β : Set.Iio (ω_ 2 : Ordinal.{0}), α < β →
        {ξ : Set.Iio (ω₁ : Ordinal.{0}) | f β ξ ≤ f α ξ}.Finite) →
      (𝔠 : Cardinal.{0}) ≠ ℵ₁) := by
  sorry

end OMA.S_mo_353944
