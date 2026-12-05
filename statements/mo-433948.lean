import Mathlib

/-!
# Ring of invariants for graph automorphism

Source: https://mathoverflow.net/questions/433948
Credit: Rybin Dmitry

Let G be a finite simple graph on Fin n. Its automorphism group Aut G (G ≃g G)
acts on the polynomial ring ℂ[x_1, ..., x_n] (MvPolynomial (Fin n) ℂ) by permuting
the variables. The question asks whether there is an upper bound B depending only on n
such that for every simple graph G on n vertices, the invariant subalgebra
ℂ[x_1, ..., x_n]^(Aut G) is generated as a ℂ-algebra by finitely many invariants of
total degree at most B.
-/

namespace OMA.S_mo_433948

/-- The ℂ-subalgebra of polynomials invariant under all graph automorphisms of G. -/
noncomputable def invariantSubalgebra {n : ℕ} (G : SimpleGraph (Fin n)) :
    Subalgebra ℂ (MvPolynomial (Fin n) ℂ) where
  carrier := {p | ∀ σ : G ≃g G, MvPolynomial.rename σ p = p}
  mul_mem' hp hq σ := by simp [hp σ, hq σ]
  one_mem' σ := by simp
  add_mem' hp hq σ := by simp [hp σ, hq σ]
  zero_mem' σ := by simp
  algebraMap_mem' c σ := by simp

theorem main :
    ∀ n : ℕ, ∃ B : ℕ, ∀ (G : SimpleGraph (Fin n)),
      ∃ S : Finset (MvPolynomial (Fin n) ℂ),
        (∀ p ∈ S, p ∈ invariantSubalgebra G ∧ p.totalDegree ≤ B) ∧
        Algebra.adjoin ℂ (S : Set (MvPolynomial (Fin n) ℂ)) = invariantSubalgebra G := by
  sorry

end OMA.S_mo_433948
