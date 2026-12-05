import Mathlib

/-!
For every infinite field D of positive characteristic, the two-dimensional D-space
D² has a hyperplane over the prime field that contains no nonzero D-subspace.
Choose a prime-field functional h on D. Multiplicative translates of h span a
space of dimension at most dim D, strictly smaller than the full algebraic dual.
Another functional from outside that space supplies the second coordinate.

Source: https://mathoverflow.net/questions/160889
-/

namespace OMA.S_mo_160889


theorem main : ∀ (p : ℕ) [Fact p.Prime] (D : Type) [Field D] [Infinite D] [Algebra (ZMod p) D],
    ∃ H : Submodule (ZMod p) (D × D), Module.finrank (ZMod p) ((D × D) ⧸ H) = 1 ∧
      ∀ U : Submodule D (D × D), (∀ z ∈ U, z ∈ H) → U = ⊥ := by sorry

end OMA.S_mo_160889
