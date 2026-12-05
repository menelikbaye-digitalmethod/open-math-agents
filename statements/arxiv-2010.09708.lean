import Mathlib

/-!
# Vanishing root sum for periodic subsets

Freddy Cachazo and Nick Early, *Planar Kinematics: Cyclic Fixed Points,
Mirror Superpotential, k-Dimensional Catalan Numbers, and Root Polytopes*,
the root-sum obstruction in the proof of Theorem 5.3.
https://arxiv.org/abs/2010.09708

The proof associates to a subset of cyclic indices the sum of the
corresponding nth roots of unity. Invariance under a nonzero translation
forces this sum to vanish, giving the obstruction to periodicity used
in the cyclic fixed-point argument.
-/

namespace OMA.S_arxiv_2010_09708

theorem main : ∀ (n : ℕ) [NeZero n] (q : ℂ), IsPrimitiveRoot q n →
    ∀ (A : Finset (ZMod n)) (m : ZMod n), m ≠ 0 →
    (∀ a : ZMod n, a + m ∈ A ↔ a ∈ A) → ∑ a ∈ A, q ^ a.val = 0 := by
  sorry

end OMA.S_arxiv_2010_09708
