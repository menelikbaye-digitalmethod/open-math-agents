import Mathlib

/-!
# Orthogonal bases with prescribed subspace membership

Source: https://mathoverflow.net/questions/238647

The post asks for a condition on subspaces \(V_i\) of \(\mathbb R^n\) guaranteeing an
orthogonal basis \((e_i)\) with \(e_i \in V_i\), and proposes \(\dim V_i \ge i\).
The theorem states that this proposed dimension condition is sufficient.

Formalization notes.
* The original indices are \(1,\ldots,n\). The Lean index \(i : \mathrm{Fin}\ n\)
  represents the original index \(i+1\).
* The ambient space is real Euclidean space with its usual inner product, and each
  \(V_i\) is a real linear subspace.
* An orthogonal basis can be normalized without changing subspace membership.
  We give the conclusion as an orthonormal basis.
-/

namespace OMA.S_mo_238647

theorem main : ∀ n : ℕ, 0 < n →
    ∀ V : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ i, i.val + 1 ≤ Module.finrank ℝ (V i)) →
      ∃ e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)), ∀ i, e i ∈ V i := by
  sorry

end OMA.S_mo_238647
