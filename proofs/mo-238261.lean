import OMAStatements.S_mo_238261
import Mathlib

namespace MO238261
open OMA.S_mo_238261

abbrev H := EuclideanSpace ℂ (Fin 2)

noncomputable def p0 : H →L[ℂ] ℂ := EuclideanSpace.proj 0
noncomputable def p1 : H →L[ℂ] ℂ := EuclideanSpace.proj 1

/-- `H = {(a, a + b, b)}`, a 2-dimensional space of functions on a 3-point set -/
noncomputable def ι : H →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v := ![p0 v, p0 v + p1 v, p1 v]
  map_add' v w := by
    funext i; fin_cases i <;> simp [map_add] <;> ring
  map_smul' c v := by
    funext i; fin_cases i <;> simp [map_smul] <;> ring

lemma ι0 (v : H) : ι v 0 = p0 v := rfl
lemma ι1 (v : H) : ι v 1 = p0 v + p1 v := rfl
lemma ι2 (v : H) : ι v 2 = p1 v := rfl

lemma ext_H {v w : H} (h0 : p0 v = p0 w) (h1 : p1 v = p1 w) : v = w := by
  ext i; fin_cases i
  · exact h0
  · exact h1

lemma rkhs : IsRKHS (Fin 3) H ι where
  injective := by
    intro v w h
    exact ext_H (by simpa [ι0] using congrFun h 0) (by simpa [ι2] using congrFun h 2)
  eval_continuous := by
    intro x; fin_cases x
    · exact p0.continuous
    · exact p0.continuous.add p1.continuous
    · exact p1.continuous

noncomputable def e0 : H := EuclideanSpace.single 0 1
noncomputable def e1 : H := EuclideanSpace.single 1 1
lemma p0e0 : p0 e0 = 1 := by simp [p0, e0]
lemma p1e0 : p1 e0 = 0 := by simp [p1, e0]
lemma p0e1 : p0 e1 = 0 := by simp [p0, e1]
lemma p1e1 : p1 e1 = 1 := by simp [p1, e1]

/-- every multiplier operator is a scalar -/
lemma mult_scalar {T : H →L[ℂ] H} (hT : T ∈ Mult (Fin 3) H ι) :
    ∃ c : ℂ, ∀ v, T v = c • v := by
  obtain ⟨φ, hφ⟩ := hT
  have a0 := congrFun (hφ e0) 0
  have a1 := congrFun (hφ e0) 1
  have a2 := congrFun (hφ e0) 2
  have b0 := congrFun (hφ e1) 0
  have b1 := congrFun (hφ e1) 1
  have b2 := congrFun (hφ e1) 2
  simp only [Pi.mul_apply, ι0, ι1, ι2, p0e0, p1e0, p0e1, p1e1] at a0 a1 a2 b0 b1 b2
  have hab : φ 0 = φ 1 := by linear_combination -a0 + a1 - a2
  have hbc : φ 1 = φ 2 := by linear_combination b0 - b1 + b2
  refine ⟨φ 0, fun v => ?_⟩
  apply rkhs.injective
  rw [hφ]
  funext i; fin_cases i
  · simp [ι0, map_smul]
  · simp [ι1, map_smul, ← hab]; ring
  · simp [ι2, map_smul, hab, hbc]

/-- the projection onto the first coordinate commutes with all of `Mult` but is not in it -/
noncomputable def T : H →L[ℂ] H := p0.smulRight e0

lemma T_comm : T ∈ Set.centralizer (Mult (Fin 3) H ι) := by
  intro M hM
  obtain ⟨c, hc⟩ := mult_scalar hM
  ext v
  simp [hc, T, map_smul]

lemma T_not : T ∉ Mult (Fin 3) H ι := by
  intro hT
  obtain ⟨c, hc⟩ := mult_scalar hT
  have h1 := congrArg p0 (hc e0)
  have h2 := congrArg p1 (hc e1)
  simp [T, p0e0, p1e0, p0e1, p1e1, map_smul] at h1 h2
  rw [← h1] at h2
  norm_num at h2

theorem solution : type_of% @OMA.S_mo_238261.main := by
  refine ⟨fun X H _ _ _ ι hι => ?_, fun h => ?_⟩
  · intro T hT M hM
    obtain ⟨φ, hφ⟩ := hT
    obtain ⟨ψ, hψ⟩ := hM
    ext v
    apply hι.injective
    simp only [ContinuousLinearMap.mul_apply]
    rw [hψ, hφ, hφ, hψ]
    ring
  · have := h (Fin 3) MO238261.H ι rkhs
    exact T_not (this ▸ T_comm)

end MO238261

theorem OMA.solution : type_of% @OMA.S_mo_238261.main := MO238261.solution
