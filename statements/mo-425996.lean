import Mathlib

/-!
# Translation of a character-weighted finite sum

Source: https://mathoverflow.net/questions/425996

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

A character-weighted sum on a finite cyclic group transforms by the character
under a shift. The theorem gives the finite reindexing identity more generally
for finite abelian groups; it does not formalize the Weierstrass function or
its representation as a rational function.
-/
namespace OMA.S_mo_425996

theorem main : ∀ {A : Type*} [AddCommGroup A] [Fintype A] (χ f : A → ℂ) (hχ : ∀ x y, χ (x+y) = χ x * χ y) (t : A),
    χ t * (∑ k, χ k * f (k+t)) = ∑ k, χ k * f k := by
  sorry
end OMA.S_mo_425996
