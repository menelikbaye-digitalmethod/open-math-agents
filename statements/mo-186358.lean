import Mathlib

/-! # Are there good properties of the divided power completion map?
Source: https://mathoverflow.net/questions/186358 -/

namespace OMA.S_mo_186358

/-- The divided power filtration: products of positive divided powers of total weight at least `r`. -/
def pdFiltration {B : Type*} [CommRing B] {J : Ideal B}
    (δ : DividedPowers J) (r : ℕ) : Ideal B :=
  Ideal.span {z | ∃ (k : ℕ) (x : Fin k → B) (m : Fin k → ℕ),
    (∀ i, x i ∈ J) ∧ (∀ i, 0 < m i) ∧ r ≤ ∑ i, m i ∧
    z = ∏ i, δ.dpow (m i) (x i)}

/-- At each level the comparison with the ordinary thickening is integral and induces
an equivalence on points valued in any reduced ring. In particular this applies on each
affine open to the relative divided power envelope, without any smoothness hypothesis. -/
theorem main : ∀ {A B : Type*} [CommRing A] [CommRing B]
    (I : Ideal A) (J : Ideal B) (f : A →+* B) (δ : DividedPowers J)
    (e : (A ⧸ I) ≃+* (B ⧸ J))
    (_ : e.toRingHom.comp (Ideal.Quotient.mk I) = (Ideal.Quotient.mk J).comp f)
    (_ : Ideal.map f I ≤ J) (n : ℕ),
    ∃ g : (A ⧸ I ^ (n + 1)) →+* (B ⧸ pdFiltration δ (n + 1)),
      g.comp (Ideal.Quotient.mk (I ^ (n + 1))) =
        (Ideal.Quotient.mk (pdFiltration δ (n + 1))).comp f ∧
      g.IsIntegral ∧
      ∀ {K : Type*} [CommRing K] [IsReduced K], Function.Bijective
        (fun h : (B ⧸ pdFiltration δ (n + 1)) →+* K => h.comp g) := by sorry

end OMA.S_mo_186358
