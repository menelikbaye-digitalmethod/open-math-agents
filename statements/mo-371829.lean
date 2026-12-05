import Mathlib
/-! # Inflating the double dual of a C*-algebra (matrix algebra of double dual)
https://mathoverflow.net/questions/371829

Matrices are indexed by pairs, with the finite product topology (the same topology as the matrix C*-norm). The Sherman–Takeda operation `K x y = x⋆ y` (adjoint of x times y) is specified by its separately ultraweakly continuous extension property. Positivity is expressed by factorization as an adjoint times a factor.
-/
namespace OMA.S_mo_371829
abbrev D (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] ℂ
abbrev B (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := D (D E)
noncomputable def ev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (a : E) : B E := ContinuousLinearMap.apply ℂ ℂ a
abbrev Mat (n : ℕ) (E : Type*) := Fin n × Fin n → E
noncomputable def entry {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : Fin n × Fin n) (u : B (Mat n E)) : B E := u.comp ((ContinuousLinearMap.compL ℂ (Mat n E) E ℂ).flip (ContinuousLinearMap.proj p))
/-- Characterizing properties of the normal extension of the adjoint-product. -/
structure NormalExt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (m : E → E → E) (K : B E → B E → B E) : Prop where
  agrees : ∀ a b, K (ev a) (ev b) = ev (m a b)
  left : ∀ v f, ∃ g : D E, ∀ u, K u v f = star (u g)
  right : ∀ u f, ∃ g : D E, ∀ v, K u v f = v g

theorem main : ∀ (A : Type*) [NonUnitalCStarAlgebra A] (n : ℕ), 0 < n →
    ∀ (K : B A → B A → B A) (L : B (Mat n A) → B (Mat n A) → B (Mat n A)),
    NormalExt (fun a b : A => star a * b) K →
    NormalExt (fun a b : Mat n A => fun p => ∑ k, star (a (k,p.1)) * b (k,p.2)) L →
    ∃ e : B (Mat n A) ≃ₗ[ℂ] Mat n (B A), (∀ u p, e u p = entry p u) ∧
      (∀ u v p, e (L u v) p = ∑ k, K (e u (k,p.1)) (e v (k,p.2))) ∧
      ∀ u, (∃ v, u = L v v) ↔ ∃ y : Mat n (B A), ∀ p, e u p = ∑ k, K (y (k,p.1)) (y (k,p.2)) := by sorry
end OMA.S_mo_371829
