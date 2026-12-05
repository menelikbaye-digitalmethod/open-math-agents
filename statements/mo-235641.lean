import Mathlib

/-!
For a finite Markov chain X→Z→Y, upstream changes that preserve the marginal
of the separator Z leave the downstream marginal of Y unchanged, provided
the Z→Y transition is fixed. This gives a concrete sufficient condition
for the invisibility question; the algebra works even without normalization.

Source: https://mathoverflow.net/questions/235641
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_235641

theorem main : ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
    (p q : I → ℝ) (A C : I → J → ℝ) (B : J → K → ℝ),
    (∀ j, ∑ i, p i * A i j = ∑ i, q i * C i j) →
    ∀ k, (∑ i, ∑ j, p i * A i j * B j k) =
      ∑ i, ∑ j, q i * C i j * B j k := by sorry

end OMA.S_mo_235641