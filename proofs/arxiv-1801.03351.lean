import OMAStatements.S_arxiv_1801_03351
import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA.S_arxiv_1801_03351

private lemma integral_mul_exp_gaussianReal (v : NNReal) (t : ℝ) :
    ∫ x, x * Real.exp (t * x) ∂gaussianReal 0 v = (v : ℝ) * t * Real.exp ((v : ℝ) * t ^ 2 / 2) := by
  have hmem : t ∈ interior (integrableExpSet (fun x : ℝ => x) (gaussianReal 0 v)) := by
    simp
  have hderiv := deriv_mgf hmem
  rw [mgf_fun_id_gaussianReal] at hderiv
  rw [← hderiv]
  have hfun : (fun s : ℝ => Real.exp (0 * s + (v : ℝ) * s ^ 2 / 2)) =
      (fun s : ℝ => Real.exp ((v : ℝ) * s ^ 2 / 2)) := by
    funext s; simp
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ => Real.exp ((v : ℝ) * s ^ 2 / 2))
      (Real.exp ((v : ℝ) * t ^ 2 / 2) * ((v : ℝ) * t)) t := by
    have hpoly : HasDerivAt (fun s : ℝ => (v : ℝ) * s ^ 2 / 2) ((v : ℝ) * t) t := by
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h2 := (h1.const_mul (v : ℝ)).div_const 2
      exact h2.congr_deriv (by ring)
    exact hpoly.exp
  rw [hd.deriv]
  ring

private lemma gaussian_moments {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B_T : Ω → ℝ} {T : ℝ} (hT : 0 < T)
    (hlaw : P.map B_T = gaussianReal 0 T.toNNReal) (σ : ℝ) :
    Integrable B_T P ∧
    Integrable (fun ω => Real.exp (σ * B_T ω)) P ∧
    Integrable (fun ω => B_T ω * Real.exp (σ * B_T ω)) P ∧
    ∫ ω, B_T ω ∂P = 0 ∧
    ∫ ω, Real.exp (σ * B_T ω) ∂P = Real.exp (σ ^ 2 * T / 2) ∧
    ∫ ω, B_T ω * Real.exp (σ * B_T ω) ∂P = σ * T * Real.exp (σ ^ 2 * T / 2) := by
  have hmeas : AEMeasurable B_T P :=
    aemeasurable_of_map_neZero (by rw [hlaw]; infer_instance)
  have hTnn : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  have hint_exp_g : Integrable (fun x : ℝ => Real.exp (σ * x)) (gaussianReal 0 T.toNNReal) :=
    integrable_exp_mul_gaussianReal σ
  have hint_xexp_g : Integrable (fun x : ℝ => x * Real.exp (σ * x)) (gaussianReal 0 T.toNNReal) := by
    have hmem : σ ∈ interior (integrableExpSet (fun x : ℝ => x) (gaussianReal 0 T.toNNReal)) := by
      simp
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hmem 1
  have hint_id_g : Integrable (fun x : ℝ => x) (gaussianReal 0 T.toNNReal) := by
    have hmem : (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ => x) (gaussianReal 0 T.toNNReal)) := by
      simp
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hmem 1
  have hint_B : Integrable B_T P :=
    (integrable_map_measure (g := fun x : ℝ => x) (hlaw ▸ hint_id_g.aestronglyMeasurable) hmeas).mp
      (hlaw ▸ hint_id_g)
  have hint_exp : Integrable (fun ω => Real.exp (σ * B_T ω)) P :=
    (integrable_map_measure (g := fun x : ℝ => Real.exp (σ * x))
      (hlaw ▸ hint_exp_g.aestronglyMeasurable) hmeas).mp (hlaw ▸ hint_exp_g)
  have hint_xexp : Integrable (fun ω => B_T ω * Real.exp (σ * B_T ω)) P :=
    (integrable_map_measure (g := fun x : ℝ => x * Real.exp (σ * x))
      (hlaw ▸ hint_xexp_g.aestronglyMeasurable) hmeas).mp (hlaw ▸ hint_xexp_g)
  have hE_B : ∫ ω, B_T ω ∂P = 0 := by
    have h := integral_map hmeas (hlaw ▸ hint_id_g.aestronglyMeasurable)
    rw [hlaw, integral_id_gaussianReal] at h
    exact h.symm
  have hE_exp : ∫ ω, Real.exp (σ * B_T ω) ∂P = Real.exp (σ ^ 2 * T / 2) := by
    have h := mgf_gaussianReal hlaw σ
    unfold mgf at h
    rw [hTnn] at h
    simpa [mul_comm, mul_assoc, mul_left_comm] using h
  have hE_xexp : ∫ ω, B_T ω * Real.exp (σ * B_T ω) ∂P = σ * T * Real.exp (σ ^ 2 * T / 2) := by
    have h := integral_map hmeas (hlaw ▸ hint_xexp_g.aestronglyMeasurable)
    rw [hlaw, integral_mul_exp_gaussianReal, hTnn] at h
    rw [← h]
    ring_nf
  exact ⟨hint_B, hint_exp, hint_xexp, hE_B, hE_exp, hE_xexp⟩

private lemma solution_aux : type_of% @OMA.S_arxiv_1801_03351.main := by
  intro Ω _ P _ B_T M μ ρ σ T hM hσ hρ hρμ hT hlaw
  obtain ⟨hint_B, hint_exp, hint_xexp, hE_B, hE_exp, hE_xexp⟩ := gaussian_moments hT hlaw σ
  dsimp only
  set d : ℝ := 2 * (μ - ρ) * T
  have hd : d ≠ 0 := by
    have : 0 < μ - ρ := sub_pos.mpr hρμ
    positivity
  have hTne : T ≠ 0 := hT.ne'
  have hμρne : μ - ρ ≠ 0 := (sub_pos.mpr hρμ).ne'
  set c0 : ℝ := M * (σ ^ 2 * T / 2) / d * Real.exp (ρ * T)
  set c1 : ℝ := -(M * σ / d * Real.exp (ρ * T))
  set e1 : ℝ := Real.exp ((μ - σ ^ 2 / 2) * T)
  have hS0_eq : ∀ ω,
      M * (σ ^ 2 * T / 2 - σ * B_T ω) / d * Real.exp (ρ * T) = c0 + c1 * B_T ω := by
    intro ω; dsimp only [c0, c1]; ring
  have hInt_S0 : Integrable (fun ω => M * (σ ^ 2 * T / 2 - σ * B_T ω) / d * Real.exp (ρ * T)) P := by
    simp_rw [hS0_eq]
    exact (integrable_const c0).add (hint_B.const_mul c1)
  have hE_S0 : ∫ ω, M * (σ ^ 2 * T / 2 - σ * B_T ω) / d * Real.exp (ρ * T) ∂P =
      M * (σ ^ 2 / (4 * (μ - ρ)) * Real.exp (ρ * T)) := by
    simp_rw [hS0_eq]
    rw [integral_add (integrable_const c0) (hint_B.const_mul c1), integral_const,
      integral_const_mul, hE_B]
    simp only [probReal_univ, one_smul, mul_zero, add_zero]
    dsimp only [c0, d]
    field_simp [hTne, hμρne]
    ring
  have hexp_mul : e1 * Real.exp (σ ^ 2 * T / 2) = Real.exp (μ * T) := by
    dsimp only [e1]
    rw [← Real.exp_add]
    congr 1
    ring
  set aRV : ℝ := M * (1 - σ ^ 2 * T / 2 / d) * e1
  set bRV : ℝ := M * (σ / d) * e1
  have hRV_eq : ∀ ω,
      M * (1 + (σ * B_T ω - σ ^ 2 * T / 2) / d) * Real.exp ((μ - σ ^ 2 / 2) * T + σ * B_T ω) =
        aRV * Real.exp (σ * B_T ω) + bRV * (B_T ω * Real.exp (σ * B_T ω)) := by
    intro ω
    rw [Real.exp_add]
    dsimp only [aRV, bRV, e1]
    ring
  have hInt_RV : Integrable (fun ω =>
      M * (1 + (σ * B_T ω - σ ^ 2 * T / 2) / d) * Real.exp ((μ - σ ^ 2 / 2) * T + σ * B_T ω)) P := by
    simp_rw [hRV_eq]
    exact (hint_exp.const_mul aRV).add (hint_xexp.const_mul bRV)
  have hE_RV : ∫ ω, M * (1 + (σ * B_T ω - σ ^ 2 * T / 2) / d) *
      Real.exp ((μ - σ ^ 2 / 2) * T + σ * B_T ω) ∂P =
      M * ((1 + σ ^ 2 / (4 * (μ - ρ))) * Real.exp (μ * T)) := by
    simp_rw [hRV_eq]
    rw [integral_add (hint_exp.const_mul aRV) (hint_xexp.const_mul bRV),
      integral_const_mul, integral_const_mul, hE_exp, hE_xexp]
    have hfac : aRV * Real.exp (σ ^ 2 * T / 2) + bRV * (σ * T * Real.exp (σ ^ 2 * T / 2)) =
        M * (1 - σ ^ 2 * T / 2 / d + σ / d * (σ * T)) * (e1 * Real.exp (σ ^ 2 * T / 2)) := by
      dsimp only [aRV, bRV]; ring
    rw [hfac, hexp_mul]
    dsimp only [d]
    field_simp [hTne, hμρne]
    ring
  set aAK : ℝ := M * (1 - (σ ^ 2 * T + σ ^ 2 * T / 2) / d) * e1
  set bAK : ℝ := M * (σ / d) * e1
  have hAK_eq : ∀ ω,
      M * (1 + (σ * B_T ω - σ ^ 2 * T - σ ^ 2 * T / 2) / d) *
        Real.exp ((μ - σ ^ 2 / 2) * T + σ * B_T ω) =
        aAK * Real.exp (σ * B_T ω) + bAK * (B_T ω * Real.exp (σ * B_T ω)) := by
    intro ω
    rw [Real.exp_add]
    dsimp only [aAK, bAK, e1]
    ring
  have hInt_AK : Integrable (fun ω =>
      M * (1 + (σ * B_T ω - σ ^ 2 * T - σ ^ 2 * T / 2) / d) *
        Real.exp ((μ - σ ^ 2 / 2) * T + σ * B_T ω)) P := by
    simp_rw [hAK_eq]
    exact (hint_exp.const_mul aAK).add (hint_xexp.const_mul bAK)
  have hE_AK : ∫ ω, M * (1 + (σ * B_T ω - σ ^ 2 * T - σ ^ 2 * T / 2) / d) *
      Real.exp ((μ - σ ^ 2 / 2) * T + σ * B_T ω) ∂P =
      M * ((1 - σ ^ 2 / (4 * (μ - ρ))) * Real.exp (μ * T)) := by
    simp_rw [hAK_eq]
    rw [integral_add (hint_exp.const_mul aAK) (hint_xexp.const_mul bAK),
      integral_const_mul, integral_const_mul, hE_exp, hE_xexp]
    have hfac : aAK * Real.exp (σ ^ 2 * T / 2) + bAK * (σ * T * Real.exp (σ ^ 2 * T / 2)) =
        M * (1 - (σ ^ 2 * T + σ ^ 2 * T / 2) / d + σ / d * (σ * T)) *
          (e1 * Real.exp (σ ^ 2 * T / 2)) := by
      dsimp only [aAK, bAK]; ring
    rw [hfac, hexp_mul]
    dsimp only [d]
    field_simp [hTne, hμρne]
    ring
  have hRV_tot : ∫ ω, (M * (σ ^ 2 * T / 2 - σ * B_T ω) / d * Real.exp (ρ * T) +
      M * (1 + (σ * B_T ω - σ ^ 2 * T / 2) / d) * Real.exp ((μ - σ ^ 2 / 2) * T + σ * B_T ω)) ∂P =
      M * (σ ^ 2 / (4 * (μ - ρ)) * Real.exp (ρ * T) +
        (1 + σ ^ 2 / (4 * (μ - ρ))) * Real.exp (μ * T)) := by
    rw [integral_add hInt_S0 hInt_RV, hE_S0, hE_RV]
    ring
  have hAK_tot : ∫ ω, (M * (σ ^ 2 * T / 2 - σ * B_T ω) / d * Real.exp (ρ * T) +
      M * (1 + (σ * B_T ω - σ ^ 2 * T - σ ^ 2 * T / 2) / d) *
        Real.exp ((μ - σ ^ 2 / 2) * T + σ * B_T ω)) ∂P =
      M * (σ ^ 2 / (4 * (μ - ρ)) * Real.exp (ρ * T) +
        (1 - σ ^ 2 / (4 * (μ - ρ))) * Real.exp (μ * T)) := by
    rw [integral_add hInt_S0 hInt_AK, hE_S0, hE_AK]
    ring
  have hcoeff_pos : 0 < σ ^ 2 / (4 * (μ - ρ)) := by
    have : 0 < μ - ρ := sub_pos.mpr hρμ
    positivity
  have hexp_lt : Real.exp (ρ * T) < Real.exp (μ * T) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hρμ hT)
  refine ⟨hRV_tot, hAK_tot, ?_, ?_⟩
  · rw [hAK_tot]
    nlinarith [mul_pos hM hcoeff_pos]
  · rw [hRV_tot]
    have hpos1 : 0 < M * (σ ^ 2 / (4 * (μ - ρ)) * Real.exp (ρ * T)) :=
      mul_pos hM (mul_pos hcoeff_pos (Real.exp_pos _))
    have hpos2 : 0 < M * (σ ^ 2 / (4 * (μ - ρ)) * Real.exp (μ * T)) :=
      mul_pos hM (mul_pos hcoeff_pos (Real.exp_pos _))
    linarith

end OMA.S_arxiv_1801_03351

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_03351.main :=
  OMA.S_arxiv_1801_03351.solution_aux
