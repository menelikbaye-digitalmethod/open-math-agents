import Mathlib
/-! # Weyl group Invariants
https://mathoverflow.net/questions/24537

We give a uniform formula for any finite group of coordinate-ring automorphisms,
thus in particular for the diagonal Weyl action in Cartan coordinates. For
E₆, E₇, E₈ use r = 6, 7, 8 respectively and a(w)p(v₁,…,vₘ) =
p(w⁻¹v₁,…,w⁻¹vₘ). The two indices are copy and basis coordinate.
Orbit sums need not be normalized.
-/
namespace OMA.S_mo_24537
open scoped BigOperators
abbrev R (m r : ℕ) := MvPolynomial (Fin m × Fin r) ℂ
variable {G : Type} [Group G] [Fintype G] {m r : ℕ}
noncomputable def orb (a : G →* (R m r ≃ₐ[ℂ] R m r)) (i : Fin m × Fin r) : Polynomial (R m r) := ∏ g : G, (Polynomial.X - Polynomial.C (a g (MvPolynomial.X i)))
noncomputable def tr (a : G →* (R m r ≃ₐ[ℂ] R m r)) (p : R m r) := ∑ g : G, a g p
noncomputable def word (e : Fin m × Fin r → ℕ) : R m r := ∏ i, MvPolynomial.X i ^ e i
noncomputable def gens (a : G →* (R m r ≃ₐ[ℂ] R m r)) : Set (R m r) := {p | (∃ i k, k < Fintype.card G ∧ p = (orb a i).coeff k) ∨ (∃ e, (∀ i, e i < Fintype.card G) ∧ p = tr a (word e))}
theorem main : ∀ (m r : ℕ), 1 < m → r ∈ ({6,7,8} : Finset ℕ) → ∀ (G : Type) [Group G] [Fintype G] (a : G →* (R m r ≃ₐ[ℂ] R m r)) (p : R m r), (∀ g, a g p = p) ↔ p ∈ Algebra.adjoin ℂ (gens a) := by sorry
end OMA.S_mo_24537
