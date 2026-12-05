import Mathlib
/-!
Source: https://mathoverflow.net/questions/423769
Formalization: AI-generated with Codex, submitted by @Genbox.
Finite coefficient sequences satisfy the transpose identity for the Cesaro
and adjoint Cesaro matrices. This establishes the polynomial-level algebra;
it does not establish the analytic Hardy-space duality.
-/
namespace OMA.S_mo_423769
theorem main : ∀ (n : ℕ) (b c : ℕ → ℂ),
    (∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n,
      if j ≤ i then b j / (i + 1 : ℂ) else 0) * c i) =
    ∑ j ∈ Finset.range n, b j * (∑ i ∈ Finset.range n,
      if j ≤ i then c i / (i + 1 : ℂ) else 0) := by
  sorry
end OMA.S_mo_423769