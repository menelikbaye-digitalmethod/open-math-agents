import Mathlib

/-!
# Half of an affine partition of the Boolean cube contains a larger affine subspace

Source: https://mathoverflow.net/questions/291088
Credit: @MBMMurad

The asker wants to prove or disprove that for some function d = d(n) ≫ log n the following holds:
whenever {0,1}ⁿ is partitioned into 2ⁿ⁻ᵈ affine subspaces of dimension d and half of these
subspaces are taken, their union contains an affine subspace of dimension d + 1. They note that
it holds trivially for d < log n - O(1), may fail for d close to n, and ask about the intermediate
regime (e.g. d = poly(log n)). We state the positive answer.

Reading: d(n) ≫ log n means d(n) / log n → ∞, and "holds" means for all sufficiently large n.
We also require d(n) < n, so that 2ⁿ⁻ᵈ is even and "half" is meaningful; for d(n) ≥ n the
property would hold vacuously. The cube is `Fin n → ZMod 2`. A finite set of cardinality 2ᵈ that is
closed under x + y + z is exactly a d-dimensional affine subspace over the two-element field.
-/

namespace OMA.S_mo_291088

/-- The n-dimensional Boolean cube as a vector space over `ZMod 2`. -/
abbrev Cube (n : ℕ) := Fin n → ZMod 2

/-- `s` is an affine subspace of dimension `d`: it has 2^d points and is closed under
`x + y + z` (affine combinations over the two-element field). -/
def AffineOfDim {n : ℕ} (d : ℕ) (s : Finset (Cube n)) : Prop :=
  s.card = 2 ^ d ∧ ∀ x y z : Cube n, x ∈ s → y ∈ s → z ∈ s → x + y + z ∈ s

/-- `B` is a partition of the cube into 2^(n-d) affine subspaces of dimension `d`. -/
def IsPartition {n : ℕ} (d : ℕ) (B : Finset (Finset (Cube n))) : Prop :=
  B.card = 2 ^ (n - d) ∧
    (∀ s ∈ B, AffineOfDim d s) ∧
    (∀ s ∈ B, ∀ t ∈ B, s ≠ t → Disjoint s t) ∧
    B.biUnion id = Finset.univ

/-- Some d(n) with d(n) / log n → ∞ has the property for all large n. -/
theorem main : ∃ d : ℕ → ℕ,
    (∀ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * Real.log (n : ℝ) ≤ (d n : ℝ)) ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → d n < n ∧
      ∀ B : Finset (Finset (Cube n)), IsPartition (d n) B →
        ∀ H : Finset (Finset (Cube n)), H ⊆ B → 2 * H.card = B.card →
          ∃ s : Finset (Cube n), AffineOfDim (d n + 1) s ∧ s ⊆ H.biUnion id := by
  sorry

end OMA.S_mo_291088
