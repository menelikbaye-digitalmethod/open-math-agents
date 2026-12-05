import Mathlib

/-!
# Join-irreducibles in finite nondistributive lattices

Liling Ko, *Towards characterizing the >ω²-fickle recursively enumerable
Turing degrees*, Theorem 1.2 (Birkhoff).
https://arxiv.org/abs/2109.09215

Every finite nondistributive lattice has a join-irreducible element that
is not join-prime. The witness is necessarily above the bottom, so the
Mathlib conventions on irreducibility and primality give the same assertion.
-/

namespace OMA.S_arxiv_2109_09215

theorem main : ∀ (L : Type) [Lattice L] [Finite L],
    (∃ a b c : L, a ⊓ (b ⊔ c) ≠ (a ⊓ b) ⊔ (a ⊓ c)) →
    ∃ p : L, SupIrred p ∧ ¬ SupPrime p := by
  sorry

end OMA.S_arxiv_2109_09215
