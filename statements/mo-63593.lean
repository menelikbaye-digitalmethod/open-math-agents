import Mathlib

/-! # Bounding the discrete l2 norm for polynomials
https://mathoverflow.net/questions/63593

A finite moment-matrix test for the sharp constant: `C` is admissible exactly
when the indicated symmetric matrix is positive semidefinite. Coefficient
vectors index all monomials of total degree at most `n`. The moment assumption
ensures that the continuous norm in the question is finite.
-/
namespace OMA.S_mo_63593
open MeasureTheory Matrix
open scoped BigOperators
abbrev Index (d n : ℕ) := {a : Fin d → Fin (n+1) // ∑ k, (a k).val ≤ n}
def mon {d n : ℕ} (a : Index d n) (x : Fin d → ℝ) : ℝ := ∏ k, x k ^ (a.val k).val
noncomputable def poly {d n : ℕ} (v : Index d n → ℝ) (x : Fin d → ℝ) : ℝ := ∑ i, v i * mon i x
noncomputable def moment {d n : ℕ} (Ω : Set (Fin d → ℝ)) : Matrix (Index d n) (Index d n) ℝ := fun i j => ∫ x in Ω, mon i x * mon j x
noncomputable def sample {d n : ℕ} (X : Finset (Fin d → ℝ)) : Matrix (Index d n) (Index d n) ℝ := fun i j => (∑ x ∈ X, mon i x * mon j x) / X.card

theorem main : ∀ (d n : ℕ), 0 < d → ∀ (Ω : Set (Fin d → ℝ)), IsOpen Ω →
    ∀ (X : Finset (Fin d → ℝ)), X.Nonempty → (↑X : Set (Fin d → ℝ)) ⊆ Ω →
    (∀ i j : Index d n, IntegrableOn (fun x => mon i x * mon j x) Ω) →
    ∀ (C : ℝ), 0 ≤ C →
    ((∀ v : Index d n → ℝ, Real.sqrt ((∑ x ∈ X, poly v x ^ 2) / X.card) ≤
      C * Real.sqrt (∫ x in Ω, poly v x ^ 2)) ↔
    (C ^ 2 • moment (n := n) Ω - sample X).PosSemidef) := by sorry
end OMA.S_mo_63593
