import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1
-- Credit: @hafidh561
--
-- The target H1 asks for the Hasse--Weil meromorphic continuation over every number field,
-- which is open. This split separates the rationally defined base field: the field of
-- rational numbers, where the continuation follows from modularity of elliptic curves over
-- Q (Breuil--Conrad--Diamond--Taylor, Wiles), from all number fields of degree at least two.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3

open WeierstrassCurve HasseWeil

/-- The Hasse--Weil meromorphic continuation over `ℚ`, the base case settled by modularity. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- The Hasse--Weil meromorphic continuation over number fields of degree at least two. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    1 < Module.finrank ℚ K →
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.H1 := by
  intro h1 h2 K _ _ _ E hE
  by_cases hdeg : Module.finrank ℚ K = 1
  · have hbij : Function.Bijective (algebraMap ℚ K) :=
      (Algebra.finrank_eq_one_iff_bijective_algebraMap).mp hdeg
    let eAlg : ℚ ≃ₐ[ℚ] K := AlgEquiv.ofBijective (Algebra.ofId ℚ K) hbij
    let e : K ≃+* ℚ := eAlg.toRingEquiv.symm
    let E' : WeierstrassCurve.Affine ℚ := E.map e.toRingHom
    have hE' : E'.IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
      exact (E.isElliptic_iff.mp hE).map e.toRingHom
    obtain ⟨L, hL'⟩ := @h1 E' hE'
    have hLF : E.LFunction = E'.LFunction :=
      OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.LFunction_eq_of_ringEquiv e E
    refine ⟨L, ?_⟩
    refine ⟨hL'.1, fun s hs => ?_⟩
    rw [hL'.2 s hs]
    unfold WeierstrassCurve.LSeries
    rw [hLF]
  · have hlt : 1 < Module.finrank ℚ K := by
      have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
      omega
    exact @h2 K _ _ _ hlt E hE

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3
