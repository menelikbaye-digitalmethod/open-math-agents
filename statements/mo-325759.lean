import Mathlib

/-!
# Compactness of the adjoint image on `𝔤 / 𝔥`

Source: https://mathoverflow.net/questions/325759
-/

namespace OMA.S_mo_325759

open Manifold
open scoped Manifold ContDiff

/-- The adjoint action `Ad(g) : 𝔤 →L[ℝ] 𝔤` of `g : G` on the Lie algebra of a Lie group `G`. -/
noncomputable def adLie {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (g : G) : GroupLieAlgebra 𝓘(ℝ, E) G →L[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : G => g * x * g⁻¹) (1 : G)

/-- The Lie algebra `𝔥` viewed as a submodule of `𝔤` via the differential of `ι : H →* G`. -/
noncomputable def lieSubmodule
    {EG EH : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [NormedAddCommGroup EH] [NormedSpace ℝ EH]
    {G H : Type} [TopologicalSpace G] [ChartedSpace EG G] [Group G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [TopologicalSpace H] [ChartedSpace EH H] [Group H] [LieGroup 𝓘(ℝ, EH) ∞ H]
    (ι : H →* G) : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G) :=
  LinearMap.range (mfderiv 𝓘(ℝ, EH) 𝓘(ℝ, EG) ι (1 : H)).toLinearMap

/-- Induced adjoint action of `h : H` on `𝔤 / 𝔥` as an invertible continuous linear map. -/
noncomputable def adQuot
    {EG EH : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [NormedAddCommGroup EH] [NormedSpace ℝ EH]
    {G H : Type} [TopologicalSpace G] [ChartedSpace EG G] [Group G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [TopologicalSpace H] [ChartedSpace EH H] [Group H] [LieGroup 𝓘(ℝ, EH) ∞ H]
    (ι : H →* G) (hι : CMDiff ∞ ι) (h : H) :
    ((GroupLieAlgebra 𝓘(ℝ, EG) G ⧸ lieSubmodule (EG := EG) (EH := EH) ι) →L[ℝ]
      (GroupLieAlgebra 𝓘(ℝ, EG) G ⧸ lieSubmodule (EG := EG) (EH := EH) ι))ˣ :=
  let S := lieSubmodule (EG := EG) (EH := EH) ι
  have hinv : ∀ k : H, S ≤ S.comap (adLie (E := EG) (ι k)).toLinearMap := by
    rintro k _ ⟨v, rfl⟩
    have hcomp : (fun x : G => ι k * x * (ι k)⁻¹) ∘ ι = ι ∘ (fun y : H => k * y * k⁻¹) := by
      ext y; simp
    have hconjG : CMDiff ∞ (fun x : G => ι k * x * (ι k)⁻¹) :=
      (contMDiff_const.mul contMDiff_id).mul contMDiff_const
    have hconjH : CMDiff ∞ (fun y : H => k * y * k⁻¹) :=
      (contMDiff_const.mul contMDiff_id).mul contMDiff_const
    have h1 : HasMFDerivAt 𝓘(ℝ, EG) 𝓘(ℝ, EG) (fun x : G => ι k * x * (ι k)⁻¹) (ι (1 : H))
        (adLie (E := EG) (ι k)) := by
      rw [map_one]
      exact (hconjG.contMDiffAt (x := (1 : G))).mdifferentiableAt (by decide) |>.hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, EH) 𝓘(ℝ, EG) ι (1 : H)
        (mfderiv 𝓘(ℝ, EH) 𝓘(ℝ, EG) ι (1 : H)) :=
      (hι.contMDiffAt.mdifferentiableAt (by decide)).hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, EH) 𝓘(ℝ, EG) ι ((fun y : H => k * y * k⁻¹) (1 : H))
        (mfderiv 𝓘(ℝ, EH) 𝓘(ℝ, EG) ι (1 : H)) := by
      rw [show (fun y : H => k * y * k⁻¹) (1 : H) = 1 by simp]
      exact h2
    have h4 : HasMFDerivAt 𝓘(ℝ, EH) 𝓘(ℝ, EH) (fun y : H => k * y * k⁻¹) (1 : H)
        (adLie (E := EH) k) :=
      (hconjH.contMDiffAt.mdifferentiableAt (by decide)).hasMFDerivAt
    have hL : HasMFDerivAt 𝓘(ℝ, EH) 𝓘(ℝ, EG) ((fun x : G => ι k * x * (ι k)⁻¹) ∘ ι) (1 : H)
        ((adLie (E := EG) (ι k)).comp (mfderiv 𝓘(ℝ, EH) 𝓘(ℝ, EG) ι (1 : H))) :=
      h1.comp (1 : H) h2
    have hR : HasMFDerivAt 𝓘(ℝ, EH) 𝓘(ℝ, EG) (ι ∘ (fun y : H => k * y * k⁻¹)) (1 : H)
        ((mfderiv 𝓘(ℝ, EH) 𝓘(ℝ, EG) ι (1 : H)).comp (adLie (E := EH) k)) :=
      h3.comp (1 : H) h4
    rw [hcomp] at hL
    have hmf := hL.mfderiv.symm.trans hR.mfderiv
    exact ⟨adLie (E := EH) k v, (congrArg (fun f => f v) hmf).symm⟩
  have had_mul : ∀ g₁ g₂ : G,
      (adLie (E := EG) g₁).comp (adLie (E := EG) g₂) = adLie (E := EG) (g₁ * g₂) := by
    intro g₁ g₂
    have hcomp : (fun x : G => (g₁ * g₂) * x * (g₁ * g₂)⁻¹) =
        (fun x : G => g₁ * x * g₁⁻¹) ∘ (fun x : G => g₂ * x * g₂⁻¹) := by
      ext x; simp [mul_assoc]
    have hc1 : CMDiff ∞ (fun x : G => g₁ * x * g₁⁻¹) :=
      (contMDiff_const.mul contMDiff_id).mul contMDiff_const
    have hc2 : CMDiff ∞ (fun x : G => g₂ * x * g₂⁻¹) :=
      (contMDiff_const.mul contMDiff_id).mul contMDiff_const
    have h1 : HasMFDerivAt 𝓘(ℝ, EG) 𝓘(ℝ, EG) (fun x : G => g₁ * x * g₁⁻¹)
        ((fun x : G => g₂ * x * g₂⁻¹) (1 : G)) (adLie (E := EG) g₁) := by
      rw [show (fun x : G => g₂ * x * g₂⁻¹) (1 : G) = 1 by simp]
      exact (hc1.contMDiffAt (x := (1 : G))).mdifferentiableAt (by decide) |>.hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, EG) 𝓘(ℝ, EG) (fun x : G => g₂ * x * g₂⁻¹) (1 : G)
        (adLie (E := EG) g₂) :=
      (hc2.contMDiffAt.mdifferentiableAt (by decide)).hasMFDerivAt
    have hL := (h1.comp (1 : G) h2).mfderiv
    rw [← hcomp] at hL
    exact hL.symm
  have had_one : adLie (E := EG) (1 : G) = ContinuousLinearMap.id ℝ _ := by
    have hid : (fun x : G => (1 : G) * x * (1 : G)⁻¹) = id := by ext x; simp
    dsimp only [adLie]
    rw [hid]
    exact mfderiv_id
  let mapH : H → (GroupLieAlgebra 𝓘(ℝ, EG) G ⧸ S) →L[ℝ] (GroupLieAlgebra 𝓘(ℝ, EG) G ⧸ S) :=
    fun k =>
      { toLinearMap := S.mapQ S (adLie (E := EG) (ι k)).toLinearMap (hinv k)
        cont := continuous_quot_lift _
          (continuous_quot_mk.comp (adLie (E := EG) (ι k)).continuous) }
  have happly : ∀ k w, mapH k (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (adLie (E := EG) (ι k) w) :=
    fun k w => Submodule.mapQ_apply S S (adLie (E := EG) (ι k)).toLinearMap (h := hinv k) w
  { val := mapH h
    inv := mapH h⁻¹
    val_inv := by
      ext ⟨v⟩
      change mapH h (mapH h⁻¹ (Submodule.Quotient.mk v)) = Submodule.Quotient.mk v
      rw [happly, happly]
      have hmul := congrArg (fun f => f v) (had_mul (ι h) (ι h⁻¹))
      change adLie (E := EG) (ι h) (adLie (E := EG) (ι h⁻¹) v) = _ at hmul
      rw [hmul, ← map_mul, mul_inv_cancel, map_one, had_one]
      rfl
    inv_val := by
      ext ⟨v⟩
      change mapH h⁻¹ (mapH h (Submodule.Quotient.mk v)) = Submodule.Quotient.mk v
      rw [happly, happly]
      have hmul := congrArg (fun f => f v) (had_mul (ι h⁻¹) (ι h))
      change adLie (E := EG) (ι h⁻¹) (adLie (E := EG) (ι h) v) = _ at hmul
      rw [hmul, ← map_mul, inv_mul_cancel, map_one, had_one]
      rfl }

/-- There exist a connected Lie group `G` and a connected Lie subgroup `H` such that `H · K` is
relatively compact in `G / H` for every compact `K ⊆ G / H`, yet the image of `Ad(H)` in
`GL(𝔤 / 𝔥)` is not compact. -/
theorem main :
    ∃ (EG : Type) (_ : NormedAddCommGroup EG) (_ : NormedSpace ℝ EG) (_ : FiniteDimensional ℝ EG)
      (G : Type) (_ : TopologicalSpace G) (_ : T2Space G) (_ : ChartedSpace EG G)
      (_ : Group G) (_ : LieGroup 𝓘(ℝ, EG) ∞ G) (_ : ConnectedSpace G)
      (EH : Type) (_ : NormedAddCommGroup EH) (_ : NormedSpace ℝ EH) (_ : FiniteDimensional ℝ EH)
      (H : Type) (_ : TopologicalSpace H) (_ : T2Space H) (_ : ChartedSpace EH H)
      (_ : Group H) (_ : LieGroup 𝓘(ℝ, EH) ∞ H) (_ : ConnectedSpace H)
      (ι : H →* G) (hι : CMDiff ∞ ι),
        Function.Injective ι ∧
          Function.Injective (mfderiv 𝓘(ℝ, EH) 𝓘(ℝ, EG) ι (1 : H)) ∧
          (∀ K : Set (G ⧸ ι.range), IsCompact K →
            IsCompact (closure ((fun p : H × (G ⧸ ι.range) => (ι p.1) • p.2) '' (Set.univ ×ˢ K)))) ∧
          ¬ IsCompact (Set.range (adQuot ι hι)) := by
  sorry

end OMA.S_mo_325759
