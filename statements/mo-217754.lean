import Mathlib

/-!
The question asks for a separated version of Sauer's lemma on VC classes. This file states Sauer's
lemma itself (Sauer-Shelah): a family F of subsets of an n-element set with VC dimension d has at
most Σ_{k ≤ d} (n choose k) members.

Source: https://mathoverflow.net/questions/217754
-/

namespace OMA.S_mo_217754

/-- Sauer-Shelah: #F ≤ Σ_{k ≤ vcDim F} (n choose k). -/
theorem main : ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    F.card ≤ ∑ k ∈ Finset.Iic F.vcDim, n.choose k := by
  sorry

end OMA.S_mo_217754
