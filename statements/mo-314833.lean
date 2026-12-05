import Mathlib

/-! # Coordinate ring of complete intersection Calabi Yau (CICY)
Source: https://mathoverflow.net/questions/314833

We give the Cox-equation presentation and, distinguishing it from the saturated
homogeneous coordinate ring, the presentation of the latter by chartwise
saturation. The distinction matters since the equations both vanish at x=0.
-/
namespace OMA.S_mo_314833
open MvPolynomial
abbrev V := Fin 2 ⊕ (Fin 3 ⊕ Fin 3)
abbrev R (k : Type*) [Field k] := MvPolynomial V k
abbrev Cub (k : Type*) [Field k] := MvPolynomial (Fin 3) k
noncomputable def equations {k : Type*} [Field k] (f g : Fin 2 → Cub k) : Set (R k) :=
  {X (.inl 0) * rename (fun j => Sum.inr (Sum.inl j)) (f 0) - X (.inl 1) * rename (fun j => Sum.inr (Sum.inl j)) (f 1),
   X (.inl 0) * rename (fun j => Sum.inr (Sum.inr j)) (g 0) - X (.inl 1) * rename (fun j => Sum.inr (Sum.inr j)) (g 1)}
abbrev Chart := Fin 2 × Fin 3 × Fin 3
noncomputable def chartMon {k : Type*} [Field k] (c : Chart) : R k :=
  X (.inl c.1) * X (.inr (.inl c.2.1)) * X (.inr (.inr c.2.2))
/-- Restrict a Cox polynomial to each open of the multicone lying over a
standard chart (invert one coordinate from each block). The range is the
algebra of polynomial restrictions, not the algebra of global regular functions. -/
noncomputable def restrictCharts {k : Type*} [Field k] (I : Ideal (R k)) :=
  Pi.ringHom (fun c : Chart => (algebraMap (R k ⧸ I) (Localization.Away (Ideal.Quotient.mk I (chartMon c)))).comp (Ideal.Quotient.mk I))
/-- The raw quotient represents solutions of the two equations over any
k-algebra. For the saturated coordinate ring only relations surviving on the
projectively relevant locus count: its defining ideal is the intersection of
the saturations by the eighteen standard chart monomials. -/
theorem main : ∀ (k : Type*) [Field k] (f g : Fin 2 → Cub k),
    (∀ i, (f i).IsHomogeneous 3 ∧ (g i).IsHomogeneous 3) →
    let I := Ideal.span (equations f g)
    (∀ (B : Type*) [CommRing B] [Algebra k B] (v : V → B),
      (∀ h ∈ equations f g, aeval v h = 0) ↔
      ∃! φ : (R k ⧸ I) →ₐ[k] B, ∀ j, φ (Ideal.Quotient.mk I (X j)) = v j) ∧
    ∃ J : Ideal (R k), (∀ p, p ∈ J ↔ ∀ c : Chart, ∃ n : ℕ, chartMon c ^ n * p ∈ I) ∧
      Nonempty ((R k ⧸ J) ≃+* (restrictCharts I).range) := by sorry
end OMA.S_mo_314833
