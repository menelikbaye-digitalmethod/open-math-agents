import Mathlib

/-!
# Notion of contractive map for certain set-valued functions

Source: https://mathoverflow.net/questions/283945
Credit: @marcusbuffett
-/

namespace OMA.S_mo_283945

open Filter
open scoped Topology

/-- Uniform contraction with respect to the bottleneck matching of roots. -/
def RootContraction (K : ℝ) (P : ℂ → Polynomial ℂ) : Prop :=
  ∀ z w, Multiset.Rel (fun u v => dist u v ≤ K * dist z w) (P z).roots (P w).roots

/-- Match the polynomial roots with multiplicity so that every matched pair moves by at most K times the parameter displacement. This includes the affine root families in the question and gives inward motion at infinity and attracting iterations toward each fixed point. -/
theorem main : (∀ (ι : Type) [Fintype ι] (a b : ι → ℂ) (K : ℝ),
    (∀ i, ‖a i‖ ≤ K) →
    RootContraction K (fun z => ∏ i, (Polynomial.X - Polynomial.C (a i * z + b i)))) ∧
  ∀ (P : ℂ → Polynomial ℂ) (K : ℝ), 0 ≤ K → K < 1 →
    (∀ z, P z ≠ 0) → RootContraction K P →
    (∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → ∀ u ∈ (P z).roots, ‖u‖ < ‖z‖) ∧
    ∀ w : ℂ, (P w).eval w = 0 → ∀ z : ℂ,
      ∃ x : ℕ → ℂ, x 0 = z ∧ (∀ n, x (n + 1) ∈ (P (x n)).roots) ∧
        Tendsto x atTop (𝓝 w) := by sorry

end OMA.S_mo_283945
