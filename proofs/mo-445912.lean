import OMAStatements.S_mo_445912
import Mathlib

open scoped InnerProductSpace

namespace OMA.P_mo_445912

lemma imag_eq_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : V →ₗ[ℝ] V) (hT : ∀ x y : V, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (a b : ℝ) (x y : V)
    (hx : T x = a • x - b • y) (hy : T y = a • y + b • x)
    (hne : (x, y) ≠ (0, 0)) : b = 0 := by
  have hsym := hT x y
  rw [hx, hy, inner_sub_left, inner_smul_left, inner_smul_left,
    inner_add_right, inner_smul_right, inner_smul_right] at hsym
  simp only [conj_trivial] at hsym
  have hmul : b * (⟪x, x⟫_ℝ + ⟪y, y⟫_ℝ) = 0 := by linarith
  have hpos : 0 < ⟪x, x⟫_ℝ + ⟪y, y⟫_ℝ := by
    have hnnx : 0 ≤ ⟪x, x⟫_ℝ := real_inner_self_nonneg
    have hnny : 0 ≤ ⟪y, y⟫_ℝ := real_inner_self_nonneg
    by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := fun hy0 => hne (Prod.ext hx0 hy0)
      have : 0 < ⟪y, y⟫_ℝ := real_inner_self_pos.mpr hy0
      linarith
    · have : 0 < ⟪x, x⟫_ℝ := real_inner_self_pos.mpr hx0
      linarith
  exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hpos)

end OMA.P_mo_445912

/-- Complete solution to MathOverflow 445912. -/
theorem OMA.solution : type_of% @OMA.S_mo_445912.main := by
  intro V _ _ T hT
  refine ⟨fun a b x y hx hy hne => OMA.P_mo_445912.imag_eq_zero T hT a b x y hx hy hne, ?_⟩
  intro a b
  constructor
  · rintro ⟨x, y, hne, hx, hy⟩
    have hb : b = 0 := OMA.P_mo_445912.imag_eq_zero T hT a b x y hx hy hne
    refine ⟨hb, ?_⟩
    subst hb
    simp only [zero_smul, sub_zero, add_zero] at hx hy
    by_cases hx0 : x = 0
    · exact ⟨y, fun hy0 => hne (Prod.ext hx0 hy0), hy⟩
    · exact ⟨x, hx0, hx⟩
  · rintro ⟨rfl, v, hv, hTv⟩
    refine ⟨v, 0, fun h => hv (congrArg Prod.fst h), ?_, ?_⟩
    · simp [hTv]
    · simp
