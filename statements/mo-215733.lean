import Mathlib

/-! Source: https://mathoverflow.net/questions/215733 -/

open Matrix
open scoped Classical

namespace OMA.S_mo_215733

/-- Enumerate integer coefficient vectors in a box obtained from the
row sums of the absolute entries of the inverse basis matrix. Applying
the basis matrix and filtering by the original box gives exactly its
lattice points. The method works in any dimension and uses exact real
arithmetic and comparisons. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    A.det = 1 →
    let r i := ⌊∑ j, |A⁻¹ i j|⌋
    let I := Fintype.piFinset fun i => Finset.Icc (-r i) (r i)
    let output := (I.image fun k => A *ᵥ (fun i => (k i : ℝ))).filter (fun x => ∀ i, |x i| ≤ 1)
    ∀ x, x ∈ output ↔
      (∀ i, |x i| ≤ 1) ∧ ∃ k : Fin n → ℤ, A *ᵥ (fun i => (k i : ℝ)) = x := by sorry

end OMA.S_mo_215733
