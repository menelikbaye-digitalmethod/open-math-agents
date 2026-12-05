import Mathlib

/-!
# Exponentials of pairwise commuting locally nilpotent maps

Source: https://arxiv.org/abs/2502.04051, Proposition 1 of
*The higher-order hom-associative Weyl algebras*, by Per Bäck.

The exponential of the sum of pairwise commuting, locally nilpotent linear
endomorphisms over the rationals is the composition of their exponentials.
Only the underlying rational vector space of the algebra is needed.
-/

namespace OMA.S_arxiv_2502_04051

def LocallyNilpotent {V : Type} [AddCommGroup V] [Module ℚ V]
    (f : Module.End ℚ V) : Prop :=
  ∀ x, ∃ n : ℕ, (f ^ n) x = 0

noncomputable def localExp {V : Type} [AddCommGroup V] [Module ℚ V]
    (f : Module.End ℚ V) (x : V) : V :=
  ∑ᶠ j : ℕ, (↑j.factorial : ℚ)⁻¹ • (f ^ j) x

theorem main : ∀ {V : Type} [AddCommGroup V] [Module ℚ V]
    (maps : List (Module.End ℚ V)), maps.Pairwise Commute →
    (∀ f ∈ maps, LocallyNilpotent f) →
    LocallyNilpotent maps.sum ∧
      ∀ x, localExp maps.sum x = maps.foldr localExp x := by
  sorry

end OMA.S_arxiv_2502_04051
