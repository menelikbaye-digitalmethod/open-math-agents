import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1

/-! Quadratic descent of meromorphic continuation, for one curve at a time, split by the
type of the ground field: totally real, CM, and everything else. -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R1.H2
-- Credit: @jwiedeman
-- The twist transport (`scale_twist`, `continues_twist`) is from @theopavlove's note #635467.
--
-- The parent asks for continuation of BOTH A and its quadratic twist D over K, given a
-- continuation of A over F = K(√d). Over F the two curves are isomorphic (x ↦ t²x, y ↦ t³y),
-- so the same continuation upstairs serves both, and the parent follows from descent for a
-- single curve: continuation of E/F gives continuation of E/K, for F/K quadratic. The twist D,
-- the elements d and t, and the short Weierstrass shape all disappear from the hypotheses.
-- That single-curve descent is then split by the ground field K:
--   H1  K totally real: here L(E/K,s) continues unconditionally (potential modularity over
--       totally real fields), so this is a formalization target, not open mathematics.
--   H2  K a CM field: likewise unconditional in the literature (potential automorphy over CM
--       fields, Allen-Calegari-Caraiani-Gee-Helm-Le Hung-Newton-Scholze-Taylor-Thorne).
--   H3  K neither totally real nor CM: this is where the open mathematics sits.

open scoped Classical WeierstrassCurve.Affine BigOperators
open WeierstrassCurve NumberField IsDedekindDomain

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1

open OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1

/-- Over `F = K(t)`, `t² = d`, the curve `y² = x³ + ax + b` and its twist by `d` differ by a
change of variables. -/
lemma scale_twist {K F : Type} [Field K] [Field F] [Algebra K F]
    (a b d : K) (t : F) (ht : t ≠ 0) (htd : t ^ 2 = algebraMap K F d) :
    ∃ v : VariableChange F,
      v • ((⟨0, 0, 0, a, b⟩ : Affine K)⁄F) = ((⟨0, 0, 0, d^2*a, d^3*b⟩ : Affine K)⁄F) := by
  let v : VariableChange F := ⟨(Units.mk0 t ht)⁻¹, 0, 0, 0⟩
  refine ⟨v, ?_⟩
  have h4 : t ^ 4 = (algebraMap K F d) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, htd]
  have h6 : t ^ 6 = (algebraMap K F d) ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, htd]
  ext <;> simp [v, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, h4, h6]

/-- A continuation of the base change of `A` is also one of the base change of its twist. -/
lemma continues_twist {K F : Type} [Field K] [Field F] [NumberField F] [Algebra K F]
    (a b d : K) (t : F) (ht : t ≠ 0) (htd : t ^ 2 = algebraMap K F d)
    (hA : (⟨0, 0, 0, a, b⟩ : Affine K).IsElliptic) {L : ℂ → ℂ}
    (h : HasseWeil.HasMeromorphicContinuation ((⟨0, 0, 0, a, b⟩ : Affine K)⁄F) L) :
    HasseWeil.HasMeromorphicContinuation ((⟨0, 0, 0, d^2*a, d^3*b⟩ : Affine K)⁄F) L := by
  obtain ⟨v, hv⟩ := scale_twist a b d t ht htd
  haveI : (((⟨0, 0, 0, a, b⟩ : Affine K))⁄F).IsElliptic := by
    change ((⟨0, 0, 0, a, b⟩ : Affine K).map (algebraMap K F)).IsElliptic
    infer_instance
  rw [← hv]
  exact ⟨h.1, fun z hz => (h.2 z hz).trans (lseries_invariant _ v z).symm⟩

/-- Quadratic descent of continuation for one curve, over a totally real ground field. -/
def H1 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (E : Affine K) [E.IsElliptic],
    IsTotallyReal K → Module.finrank K F = 2 →
      (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E⁄F) L) →
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Quadratic descent of continuation for one curve, over a CM ground field. -/
def H2 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (E : Affine K) [E.IsElliptic],
    IsCMField K → Module.finrank K F = 2 →
      (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E⁄F) L) →
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Quadratic descent of continuation for one curve, over a ground field that is neither
totally real nor CM. -/
def H3 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (E : Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K → Module.finrank K F = 2 →
      (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E⁄F) L) →
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1.H2 := by
  intro h1 h2 h3 K F _ _ _ _ _ _ _ _ _ _ a b d t hdeg hd ht htd
  dsimp only
  intro hA hD hL
  have single : ∀ (E : Affine K) [E.IsElliptic],
      (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E⁄F) L) →
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    intro E _ hE
    by_cases hR : IsTotallyReal K
    · exact h1 K F E hR hdeg hE
    · by_cases hC : IsCMField K
      · exact h2 K F E hC hdeg hE
      · exact h3 K F E hR hC hdeg hE
  obtain ⟨L, hL⟩ := hL
  obtain ⟨LA, hLA⟩ := @single _ hA ⟨L, hL⟩
  obtain ⟨LD, hLD⟩ := @single _ hD ⟨L, continues_twist a b d t ht htd hA hL⟩
  exact ⟨LA, LD, hLA, hLD⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1
