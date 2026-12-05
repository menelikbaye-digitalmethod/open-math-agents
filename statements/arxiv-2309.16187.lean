import Mathlib

/-!
# Rank of the Chevalley lattice

Akinari Hoshi and Aiichi Yamasaki, *Rationality problem for norm one tori for
small non-Galois extensions: Symmetric, alternating and linear group cases
including stably rational PSL₂(F₂ᵈ) cases with d = 1, 2, 3*, Section 2
immediately after Theorem 2.1.
https://arxiv.org/abs/2309.16187

The Chevalley lattice is the integral dual of the kernel of the augmentation
of the coset permutation lattice. On enumerating the n cosets, its underlying
integral module is free of rank n − 1, as asserted in the paper.
-/

namespace OMA.S_arxiv_2309_16187

open scoped BigOperators

def augmentation (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ i, x i
  map_add' x y := Finset.sum_add_distrib
  map_smul' c x := by
    change (∑ i, c * x i) = c * (∑ i, x i)
    rw [Finset.mul_sum]

theorem main :
    ∀ (n : ℕ) (hn : 0 < n),
    Nonempty (Module.Dual ℤ (augmentation n).ker ≃ₗ[ℤ] (Fin (n - 1) → ℤ)) ∧
      Module.finrank ℤ (Module.Dual ℤ (augmentation n).ker) = n - 1 := by
  sorry

end OMA.S_arxiv_2309_16187
