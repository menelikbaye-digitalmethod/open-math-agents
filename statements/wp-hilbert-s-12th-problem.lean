import Mathlib

/-!
# Abelianity of rational cyclotomic extensions

Source: https://en.wikipedia.org/wiki/Hilbert%27s_twelfth_problem
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

We formalize the stated rational-field case that adjoining roots of
unity yields abelian extensions. Any finite cyclotomic extension of
the rational numbers is Galois with commutative Galois group.
-/

namespace OMA.S_wp_hilbert_s_12th_problem

theorem main : ∀ (L : Type) [Field L] [Algebra ℚ L] (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ L], IsAbelianGalois ℚ L := by
  sorry

end OMA.S_wp_hilbert_s_12th_problem
