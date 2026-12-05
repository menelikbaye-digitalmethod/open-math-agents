import Mathlib

/-! # Flat connections and global sections of vector bundles
Source: https://mathoverflow.net/questions/343774

Counterexample in the holomorphic category. Put X = (ℂ/(ℤ + iℤ)) × ℂ.
The flat line bundle is the quotient of ℂ × ℂ × ℂ by
(z,w,t) ↦ (z+1,w,-t) and (z,w,t) ↦ (z+i,w,t).
The constant transition functions preserve the connection d, so it descends
and is flat. Global holomorphic sections are exactly holomorphic functions
on ℂ² with the two equivariance conditions below. The point is ([0],0)
and the prescribed fiber value is 1 in its lifted trivialization.
The theorem states that no such section exists, disproving the proposed
universal existence assertion (for holomorphic sections, not smooth ones).
-/
namespace OMA.S_mo_343774

theorem main : ¬ ∃ f : ℂ × ℂ → ℂ,
    Differentiable ℂ f ∧
    (∀ z w, f (z + 1, w) = -f (z, w)) ∧
    (∀ z w, f (z + Complex.I, w) = f (z, w)) ∧
    f (0, 0) = 1 := by sorry

end OMA.S_mo_343774
