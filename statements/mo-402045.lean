import Mathlib
/-! # Minimizing the spectral radius of certain elements of group rings
https://mathoverflow.net/questions/402045

Large-support estimates for arbitrary finite groups, in particular S_m and A_m.
-/
namespace OMA.S_mo_402045
open scoped BigOperators ENNReal NNReal
variable (G : Type*) [Group G] [Fintype G]
abbrev A := MonoidAlgebra ℂ G
noncomputable def basisElt (g : G) : A G := MonoidAlgebra.single g 1
noncomputable def total : A G := ∑ g, basisElt G g
/-- Impose the single algebra relation that the group sum vanishes. -/
def Rel (x y : A G) : Prop := x = total G ∧ y = 0
abbrev Q := RingQuot (Rel G)
noncomputable def proj : A G →ₐ[ℂ] Q G := RingQuot.mkAlgHom ℂ (Rel G)
noncomputable def weighted (n : ℕ) : ℝ≥0∞ := sInf {v | ∃ s : Multiset (ℝ≥0 × G), s.card = n ∧ (s.map Prod.fst).sum = 1 ∧ v = spectralRadius ℂ (proj G ((s.map (fun p => ((p.1 : ℝ) : ℂ) • basisElt G p.2)).sum))}
noncomputable def equalWt (n : ℕ) : ℝ≥0∞ := sInf {v | ∃ s : Multiset G, s.card = n ∧ v = spectralRadius ℂ ((n : ℂ)⁻¹ • proj G ((s.map (basisElt G)).sum))}
/-- The weighted minimum vanishes once n ≥ |G|, and the equal-weight minimum is at most (n mod |G|)/n. -/
theorem main : ∀ n : ℕ, 0 < n → (Fintype.card G ≤ n → weighted G n = 0) ∧ equalWt G n ≤ ENNReal.ofReal ((n % Fintype.card G : ℕ) / (n : ℝ)) := by sorry
end OMA.S_mo_402045
