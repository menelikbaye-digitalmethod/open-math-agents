import OMAStatements.S_mo_337841
import Mathlib

namespace OMA.P337841
open MeasureTheory OMA.S_mo_337841

noncomputable def P {n : ℕ} (u : C(K, E n)) : C(K, ℝ × E n) :=
  ⟨fun t => ((t : ℝ), u t), by fun_prop⟩

lemma continuous_P {n : ℕ} : Continuous (P : C(K, E n) → C(K, ℝ × E n)) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one, one_mul, ContinuousMap.dist_le dist_nonneg]
  intro t
  simp only [P, ContinuousMap.coe_mk, Prod.dist_eq, dist_self]
  exact max_le dist_nonneg (ContinuousMap.dist_apply_le_dist t)

noncomputable def B0 {n : ℕ} (A : C(K, E n →L[ℝ] E n)) : C(K, E n) →ₗ[ℝ] C(K, E n) where
  toFun := fun h => ⟨fun t => A t (h t), A.continuous.clm_apply h.continuous⟩
  map_add' := by intro a b; apply ContinuousMap.ext; intro t; simp
  map_smul' := by intro a b; apply ContinuousMap.ext; intro t; simp

noncomputable def B1 (n : ℕ) : C(K, E n →L[ℝ] E n) →ₗ[ℝ] C(K, E n) →ₗ[ℝ] C(K, E n) where
  toFun := fun A => B0 A
  map_add' := by
    intro a b; apply LinearMap.ext; intro h; apply ContinuousMap.ext; intro t; simp [B0]
  map_smul' := by
    intro a b; apply LinearMap.ext; intro h; apply ContinuousMap.ext; intro t; simp [B0]

lemma B1_bound (n : ℕ) (A : C(K, E n →L[ℝ] E n)) (h : C(K, E n)) :
    ‖B1 n A h‖ ≤ 1 * ‖A‖ * ‖h‖ := by
  rw [one_mul, ContinuousMap.norm_le _ (by positivity)]
  intro t
  exact ((A t).le_opNorm (h t)).trans (mul_le_mul (A.norm_coe_le_norm t) (h.norm_coe_le_norm t)
    (norm_nonneg (h t)) (le_trans (norm_nonneg (A t)) (A.norm_coe_le_norm t)))

noncomputable def B (n : ℕ) : C(K, E n →L[ℝ] E n) →L[ℝ] C(K, E n) →L[ℝ] C(K, E n) :=
  LinearMap.mkContinuous₂ (E := C(K, E n →L[ℝ] E n)) (F := C(K, E n)) (G := C(K, E n))
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) (B1 n) 1 (B1_bound n)

lemma B_apply {n : ℕ} (A : C(K, E n →L[ℝ] E n)) (h : C(K, E n)) (t : K) :
    B n A h t = A t (h t) := rfl

noncomputable def gC {n : ℕ} (G : ℝ × E n → E n) (hG : ContDiff ℝ 1 G) :
    C(ℝ × E n, E n →L[ℝ] E n) :=
  ⟨fun p => (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ (E n)),
    (hG.continuous_fderiv one_ne_zero).clm_comp continuous_const⟩

noncomputable def Psi {n : ℕ} (G : ℝ × E n → E n) (hG : ContDiff ℝ 1 G) (u : C(K, E n)) :
    C(K, E n →L[ℝ] E n) := (gC G hG).comp (P u)

lemma continuous_Psi {n : ℕ} (G : ℝ × E n → E n) (hG : ContDiff ℝ 1 G) :
    Continuous (Psi G hG) :=
  (ContinuousMap.continuous_postcomp (gC G hG)).comp continuous_P

noncomputable def N {n : ℕ} (G : ℝ × E n → E n) (hG : ContDiff ℝ 1 G) (u : C(K, E n)) :
    C(K, E n) := (⟨G, hG.continuous⟩ : C(ℝ × E n, E n)).comp (P u)

lemma hasF {n : ℕ} (G : ℝ × E n → E n) (hG : ContDiff ℝ 1 G) (t : ℝ) (w : E n) :
    HasFDerivAt (fun w : E n => G (t, w))
      ((fderiv ℝ G (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ (E n))) w :=
  ((hG.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp w
    (hasFDerivAt_prodMk_right t w)

lemma hasFDerivAt_N {n : ℕ} (G : ℝ × E n → E n) (hG : ContDiff ℝ 1 G) (u : C(K, E n)) :
    HasFDerivAt (N G hG) (B n (Psi G hG u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hcP : ∀ b, ∀ ε > 0, ∃ δ > 0, ∀ a, dist a b < δ →
      dist (Psi G hG a) (Psi G hG b) < ε :=
    (Metric.continuous_iff (f := Psi G hG)).mp (continuous_Psi G hG)
  obtain ⟨δ, hδ, hc⟩ := hcP u ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : C(K, E n)) hδ] with h hh
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  have hht : ‖h t‖ < δ := by
    have : ‖h‖ < δ := by simpa using hh
    exact lt_of_le_of_lt (h.norm_coe_le_norm t) this
  have key : ∀ w ∈ Metric.ball (u t) δ,
      ‖(fderiv ℝ G ((t : ℝ), w)).comp (ContinuousLinearMap.inr ℝ ℝ (E n)) - Psi G hG u t‖ ≤ ε := by
    intro w hw
    have h1 : dist (u + ContinuousMap.const K (w - u t)) u < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, ContinuousMap.norm_lt_iff _ hδ]
      intro s
      simpa [dist_eq_norm] using hw
    have h2 := hc _ h1
    have h3 := (ContinuousMap.dist_apply_le_dist
      (f := Psi G hG (u + ContinuousMap.const K (w - u t))) (g := Psi G hG u) t).trans_lt h2
    rw [dist_eq_norm] at h3
    have h4 : Psi G hG (u + ContinuousMap.const K (w - u t)) t
        = (fderiv ℝ G ((t : ℝ), w)).comp (ContinuousLinearMap.inr ℝ ℝ (E n)) := by
      simp [Psi, gC, P]
    rw [h4] at h3
    exact h3.le
  have hmem : u t + h t ∈ Metric.ball (u t) δ := by
    simpa [dist_eq_norm] using hht
  have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := fun w : E n => G ((t : ℝ), w))
    (f' := fun w => (fderiv ℝ G ((t : ℝ), w)).comp (ContinuousLinearMap.inr ℝ ℝ (E n)))
    (φ := Psi G hG u t) (s := Metric.ball (u t) δ)
    (fun w _ => (hasF G hG t w).hasFDerivWithinAt) key (convex_ball _ _)
    (Metric.mem_ball_self hδ) hmem
  rw [add_sub_cancel_left] at this
  have e : (N G hG (u + h) - N G hG u - (B n (Psi G hG u)) h) t
      = G ((t : ℝ), u t + h t) - G ((t : ℝ), u t) - (Psi G hG u t) (h t) := by
    simp [N, P, B_apply]
  rw [e]
  exact this.trans (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm t) hε.le)

lemma contDiff_N {n : ℕ} (G : ℝ × E n → E n) (hG : ContDiff ℝ 1 G) : ContDiff ℝ 1 (N G hG) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨fun u => B n (Psi G hG u),
    (B n).continuous.comp (continuous_Psi G hG), hasFDerivAt_N G hG⟩

end OMA.P337841

theorem OMA.solution : type_of% @OMA.S_mo_337841.main := by
  intro n G hG
  refine ⟨fun x => ContinuousMap.toLp 1 MeasureTheory.volume ℝ (OMA.P337841.N G hG x.val.1), ?_, ?_⟩
  · intro x
    filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) MeasureTheory.volume
      (OMA.P337841.N G hG x.val.1)] with t ht
    rw [ht]
    rfl
  · have h0 : ContDiff ℝ 1 ((OMA.S_mo_337841.paths n).subtypeL :
        OMA.S_mo_337841.paths n → _) := ContinuousLinearMap.contDiff _
    have h1 : ContDiff ℝ 1 (fun x : OMA.S_mo_337841.paths n => x.val.1) :=
      contDiff_fst.comp h0
    exact (ContinuousMap.toLp 1 MeasureTheory.volume ℝ).contDiff.comp
      ((OMA.P337841.contDiff_N G hG).comp h1)
