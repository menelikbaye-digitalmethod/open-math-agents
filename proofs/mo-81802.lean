import OMAStatements.S_mo_81802
import Mathlib

-- Problem: Does such a smooth function exist? (MathOverflow 81802)
-- Disproof (fedja's comment): along the x-axis the vector v t = (∂ᵢ gᵢ (t e₀))ᵢ satisfies
-- ‖v'‖ ≤ 3C ‖v‖ and v 0 = 0, so v = 0 by Grönwall; but v 3 = (1, 1, 1) since g = id near 3 e₀.

namespace OMA.P81802

open OMA.S_mo_81802

theorem key (g : E3 → E3) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (h1 : ∀ x : E3, ‖x‖ ≤ 1 → g x = 0) (h2 : ∀ x : E3, 2 ≤ ‖x‖ → g x = x)
    (C : ℝ) (hC : 0 < C)
    (hb : ∀ (x : E3) (j : Fin 3),
        ∑ k : Fin 3, |partialD (partialD (fun y => g y k) k) j x| ≤
          C * ∑ i : Fin 3, |partialD (fun y => g y i) i x|) : False := by
  set e0 : E3 := EuclideanSpace.single 0 1 with he0
  have hcomp : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun y => g y i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hg
  have hd : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (partialD (fun y => g y i) i) := by
    intro i
    have := ((hcomp i).fderiv_right (m := (⊤ : ℕ∞)) le_rfl)
    exact this.clm_apply contDiff_const
  set v : ℝ → (Fin 3 → ℝ) := fun t i => partialD (fun y => g y i) i (t • e0) with hv
  set v' : ℝ → (Fin 3 → ℝ) :=
    fun t i => fderiv ℝ (partialD (fun y => g y i) i) (t • e0) e0 with hv'
  have hder : ∀ t, HasDerivAt v (v' t) t := by
    intro t
    apply hasDerivAt_pi.2
    intro i
    have hγ : HasDerivAt (fun s : ℝ => s • e0) e0 t := by
      simpa using (hasDerivAt_id t).smul_const e0
    have hf : HasFDerivAt (partialD (fun y => g y i) i)
        (fderiv ℝ (partialD (fun y => g y i) i) (t • e0)) (t • e0) :=
      ((hd i).differentiable (by simp)).differentiableAt.hasFDerivAt
    exact hf.comp_hasDerivAt t hγ
  have hcont : Continuous v := by
    apply continuous_pi
    intro i
    exact (hd i).continuous.comp (continuous_id.smul continuous_const)
  have hbound : ∀ t, ‖v' t‖ ≤ (3 * C) * ‖v t‖ := by
    intro t
    have hsum : ∑ k : Fin 3, |v' t k| ≤ C * ∑ i : Fin 3, |v t i| := by
      have := hb (t • e0) 0
      simpa [hv, hv', partialD, he0] using this
    have hle : ∑ i : Fin 3, |v t i| ≤ 3 * ‖v t‖ := by
      calc ∑ i : Fin 3, |v t i| ≤ ∑ _i : Fin 3, ‖v t‖ := by
            apply Finset.sum_le_sum
            intro i _
            exact norm_le_pi_norm (v t) i
        _ = 3 * ‖v t‖ := by simp
    have hn : ‖v' t‖ ≤ ∑ k : Fin 3, |v' t k| := by
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun k _ => abs_nonneg _))).2 ?_
      intro k
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun k => |v' t k|) (fun k _ => abs_nonneg _)
        (Finset.mem_univ k)
    nlinarith
  have hv0 : v 0 = 0 := by
    funext i
    have hev : (fun y => g y i) =ᶠ[nhds (0 : E3)] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E3) one_pos] with y hy
      rw [h1 y (by simpa using le_of_lt (mem_ball_zero_iff.mp hy))]
      rfl
    simp [hv, partialD, hev.fderiv_eq]
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := 0) (b := 3)
    hcont.continuousOn (fun t _ => (hder t).hasDerivWithinAt) hv0 (fun t _ => hbound t)
    3 (by norm_num)
  have hv3 : v 3 0 = 1 := by
    have hn3 : ‖(3 : ℝ) • e0‖ = 3 := by
      rw [norm_smul, he0, PiLp.norm_single]; norm_num
    have hev : (fun y => g y 0) =ᶠ[nhds ((3 : ℝ) • e0)] fun y => y 0 := by
      have hopen : IsOpen {y : E3 | 2 < ‖y‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (by simp only [Set.mem_setOf_eq, hn3]; norm_num)] with y hy
      rw [h2 y (le_of_lt hy)]
    have hfd : fderiv ℝ (fun y : E3 => y 0) ((3 : ℝ) • e0) = EuclideanSpace.proj (𝕜 := ℝ) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).fderiv
    simp only [hv, partialD]
    rw [hev.fderiv_eq, hfd]
    simp
  have := congrFun hzero 0
  rw [hv3] at this
  simp at this

end OMA.P81802

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81802.main) := by
  rintro ⟨g, hg, h1, h2, C, hC, hb⟩
  exact OMA.P81802.key g hg h1 h2 C hC hb
