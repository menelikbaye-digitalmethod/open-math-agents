import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H1
-- Credit: @goncalomsdias

/-!
A number field of degree one over `ℚ` is `ℚ` itself: the structure map is a ring isomorphism,
and the L-function of a Weierstrass curve is invariant under a field isomorphism
(`LFunction_eq_of_ringEquiv`, proved by the authors of the reduction `NumberField.weakBSD.R3`).
So the degree-one case of meromorphic continuation is the statement for curves over `ℚ`, with no
abstract field left. It is split by the `j`-invariant: the thirteen rational CM values, where the
L-series is a Hecke L-series (Deuring), and all other curves (modularity).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H1_R1

/-- Meromorphic continuation for curves over `ℚ` with complex multiplication. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ∈ ({0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
      -884736000, -147197952000, -262537412640768000} : Set ℚ) →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

/-- Meromorphic continuation for curves over `ℚ` without complex multiplication. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ∉ ({0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
      -884736000, -147197952000, -262537412640768000} : Set ℚ) →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E hE hK
  have hsurj : Function.Surjective (algebraMap ℚ K) := by
    intro x
    have hx : x ∈ (⊥ : Subalgebra ℚ K) := by
      rw [Subalgebra.bot_eq_top_of_finrank_eq_one hK]; exact Algebra.mem_top
    exact Algebra.mem_bot.mp hx
  let e : ℚ ≃+* K := RingEquiv.ofBijective (algebraMap ℚ K) ⟨(algebraMap ℚ K).injective, hsurj⟩
  let E' : WeierstrassCurve.Affine ℚ := E.map e.symm.toRingHom
  have hE' : E'.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
    exact (E.isElliptic_iff.mp hE).map e.symm.toRingHom
  have hLF : E.LFunction = E'.LFunction :=
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.LFunction_eq_of_ringEquiv e.symm E
  have key : ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E' x := by
    by_cases hj : E'.j ∈ ({0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000,
        16581375, -884736000, -147197952000, -262537412640768000} : Set ℚ)
    · exact @h1 E' hE' hj
    · exact @h2 E' hE' hj
  obtain ⟨L, hL, σ, hσ⟩ := key
  refine ⟨L, hL, σ, fun x hx => ?_⟩
  rw [hσ x hx]
  unfold WeierstrassCurve.LSeries
  rw [hLF]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H1_R1
