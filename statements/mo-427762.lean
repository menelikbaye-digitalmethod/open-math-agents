import Mathlib
/-! # The dual of the Lefschetz operator under a perturbation
Source: https://mathoverflow.net/questions/427762

Pointwise coefficient formula in an old-unitary real coframe ordered
x₁,y₁,x₂,y₂,... diagonalizing ddᶜφ, with eigenvalues d i. A basis
monomial is indexed by the subsets s,t of occupied x,y slots. Inserting
an adjacent pair has positive sign (it crosses each earlier slot twice).
The diagonal metric with entries l i on both real tangent slots has inverse
entries (l i)⁻¹ on covectors; wt is its exterior metric times its volume
ratio. The adjoint equations below test against each basis monomial.
The degree is arbitrary (input coefficients outside the desired degree
may be zero). As wedge has order zero these pointwise adjoints are formal
adjoints. -/
namespace OMA.S_mo_427762
open scoped BigOperators
abbrev Slots (n : ℕ) := Finset (Fin n)
noncomputable def wt {n : ℕ} (l : Fin n → ℝ) (s t : Slots n) : ℝ :=
  (∏ i, l i) * (∏ i ∈ s, (l i)⁻¹) * (∏ i ∈ t, (l i)⁻¹)
theorem main : ∀ (n : ℕ) (C : ℝ) (d : Fin n → ℝ), 0 < C →
    (∀ i, 0 < C + d i) → ∀ (a old newA : Slots n → Slots n → ℝ),
    (∀ s t, old s t = ∑ i ∈ (s ∪ t)ᶜ, a (insert i s) (insert i t)) →
    (∀ s t, wt (fun i => C + d i) s t * newA s t =
      ∑ i ∈ (s ∪ t)ᶜ, (C + d i) * wt (fun i => C + d i) (insert i s) (insert i t) * a (insert i s) (insert i t)) →
    ∀ s t, newA s t = old s t + ∑ i ∈ (s ∪ t)ᶜ,
      ((C + d i)⁻¹ - 1) * a (insert i s) (insert i t) := by sorry
end OMA.S_mo_427762
