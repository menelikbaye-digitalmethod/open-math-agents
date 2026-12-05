import Mathlib

/-!
# Equality patterns classify the symmetric-group orbits of words

Sander Gribling and Sven Polak, *Mutually unbiased bases: polynomial
optimization and symmetry*, Section 4.2, orbit description preceding (24).
https://arxiv.org/abs/2111.05698

The symmetric group acts on length-t words by relabeling the k letters.
Two words lie in the same orbit exactly when they induce the same partition
of positions into sets of equal letters. This identifies the orbit index
used in the first decomposition of the permutation module.
-/

namespace OMA.S_arxiv_2111_05698

theorem main : ∀ (k t : ℕ) (u v : Fin t → Fin k),
    (∃ σ : Equiv.Perm (Fin k), ∀ i, σ (u i) = v i) ↔
      ∀ i j, u i = u j ↔ v i = v j := by
  sorry

end OMA.S_arxiv_2111_05698
