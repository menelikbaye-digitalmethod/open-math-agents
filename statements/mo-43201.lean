import Mathlib

/-!
# High-dimensional analogue of Skew

Source: https://mathoverflow.net/questions/43201
Credit: @yhay81

Let `G` and `A` be abelian groups and let `f : G → G → A` be a 2-cocycle for the trivial
action of `G` on `A`:
`f(g₁, g₂ + g₃) + f(g₂, g₃) = f(g₁ + g₂, g₃) + f(g₁, g₂)` for all `g₁, g₂, g₃`.
The question states that `Skew(f)(g₁, g₂) = f(g₁, g₂) - f(g₂, g₁)` is an alternating
biadditive map from `G × G` to `A` ("the proof is straightforward but doesn't seem entirely
obvious"). That claim is stated here: `Skew(f)` vanishes on the diagonal and is additive in
each argument.

Not stated here: the actual question, which asks for an analogue of `Skew` for `n`-cocycles
with `n > 2`, and the remark that multiadditive functions are cocycles.
-/

namespace OMA.S_mo_43201

theorem main :
    ∀ (G A : Type) [AddCommGroup G] [AddCommGroup A] (f : G → G → A),
      (∀ g₁ g₂ g₃ : G, f g₁ (g₂ + g₃) + f g₂ g₃ = f (g₁ + g₂) g₃ + f g₁ g₂) →
        (∀ g : G, f g g - f g g = 0) ∧
        (∀ g₁ g₂ h : G, f (g₁ + g₂) h - f h (g₁ + g₂) =
          (f g₁ h - f h g₁) + (f g₂ h - f h g₂)) ∧
        (∀ g h₁ h₂ : G, f g (h₁ + h₂) - f (h₁ + h₂) g =
          (f g h₁ - f h₁ g) + (f g h₂ - f h₂ g)) := by
  sorry

end OMA.S_mo_43201
