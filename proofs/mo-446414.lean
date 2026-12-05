import OMAStatements.S_mo_446414
import Mathlib

namespace OMA.P446414
open MeasureTheory

noncomputable def ee (s : ℝ) (ξ : Fin 1 → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((1:ℝ) : ℂ) * (s : ℂ) * (ξ 0 : ℂ))

lemma norm_ee (s : ℝ) (ξ : Fin 1 → ℝ) : ‖ee s ξ‖ = 1 := by
  unfold ee
  rw [Complex.norm_exp]
  simp

lemma cont_ee (s : ℝ) : Continuous (ee s) := by
  unfold ee
  fun_prop

lemma mem_bounds (ξ : Fin 1 → ℝ) (hm : ξ ∈ Set.Icc (1 : Fin 1 → ℝ) 2) :
    1 ≤ ξ 0 ∧ ξ 0 ≤ 2 :=
  ⟨by simpa using hm.1 0, by simpa using hm.2 0⟩

lemma normI (x : ℝ) : ‖Complex.I * ((1:ℝ):ℂ) * (x:ℂ)‖ = |x| := by simp

lemma normIs (s x : ℝ) : ‖Complex.I * ((1:ℝ):ℂ) * (s:ℂ) * (x:ℂ)‖ = |s| * |x| := by simp

end OMA.P446414

open MeasureTheory OMA.P446414 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446414.main) := by
  intro h
  have hSm : MeasurableSet (Set.Icc (1 : Fin 1 → ℝ) 2) := measurableSet_Icc
  have hvol : (volume : Measure (Fin 1 → ℝ)) (Set.Icc (1 : Fin 1 → ℝ) 2) = 1 := by
    rw [Real.volume_Icc_pi]; norm_num
  have hSfin : (volume : Measure (Fin 1 → ℝ)) (Set.Icc (1 : Fin 1 → ℝ) 2) ≠ ⊤ := by
    rw [hvol]; simp
  obtain ⟨φ, hφ0⟩ : ∃ φ : Lp ℂ 2 (volume : Measure (Fin 1 → ℝ)),
      φ =ᵐ[volume] (Set.Icc (1 : Fin 1 → ℝ) 2).indicator (fun _ => (1:ℂ)) :=
    ⟨indicatorConstLp 2 hSm hSfin (1:ℂ), indicatorConstLp_coeFn⟩
  have hφ : ∀ᵐ ξ ∂(volume : Measure (Fin 1 → ℝ)),
      (ξ ∈ Set.Icc (1 : Fin 1 → ℝ) 2 → φ ξ = 1) ∧
      (ξ ∉ Set.Icc (1 : Fin 1 → ℝ) 2 → φ ξ = 0) := by
    filter_upwards [hφ0] with ξ hξ
    constructor
    · intro hm; rw [hξ]; simp [hm]
    · intro hm; rw [hξ]; simp [hm]
  have hF : ∀ s : ℝ, MemLp (fun ξ => ee s ξ * φ ξ) 2 (volume : Measure (Fin 1 → ℝ)) := by
    intro s
    refine MemLp.of_le (Lp.memLp φ)
      ((cont_ee s).aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ))
      (Filter.Eventually.of_forall (fun ξ => ?_))
    rw [norm_mul, norm_ee, one_mul]
  have hG : MemLp (fun ξ : Fin 1 → ℝ => Complex.I * ((1:ℝ):ℂ) * (ξ 0 : ℂ) * φ ξ) 2
      (volume : Measure (Fin 1 → ℝ)) := by
    refine MemLp.of_le_mul (c := 2) (Lp.memLp φ)
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable φ)) ?_
    filter_upwards [hφ] with ξ hξ
    by_cases hm : ξ ∈ Set.Icc (1 : Fin 1 → ℝ) 2
    · obtain ⟨b1, b2⟩ := mem_bounds ξ hm
      rw [norm_mul, normI]
      gcongr
      rw [abs_le]; constructor <;> linarith
    · rw [hξ.2 hm]; simp
  obtain ⟨u, huae⟩ : ∃ u : ℝ → Lp ℂ 2 (volume : Measure (Fin 1 → ℝ)),
      ∀ s, ∀ᵐ ξ ∂(volume : Measure (Fin 1 → ℝ)), u s ξ = ee s ξ * φ ξ :=
    ⟨fun s => (hF s).toLp _, fun s => MemLp.coeFn_toLp (hF s)⟩
  obtain ⟨v, hvae⟩ : ∃ v : Lp ℂ 2 (volume : Measure (Fin 1 → ℝ)),
      ∀ᵐ ξ ∂(volume : Measure (Fin 1 → ℝ)),
        v ξ = Complex.I * ((1:ℝ):ℂ) * (ξ 0 : ℂ) * φ ξ :=
    ⟨hG.toLp _, MemLp.coeFn_toLp hG⟩
  have hbound : ∀ s : ℝ, |s| ≤ 1/2 → ‖u s - u 0 - (s - 0) • v‖ ≤ (4 * s^2) * ‖φ‖ := by
    intro s hs
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [huae s, huae 0, hvae, hφ, Lp.coeFn_sub (u s - u 0) ((s - 0) • v),
      Lp.coeFn_sub (u s) (u 0), Lp.coeFn_smul (s - 0) v] with ξ h1 h2 h3 h4 h5 h6 h7
    rw [h5, Pi.sub_apply, h6, Pi.sub_apply, h7, Pi.smul_apply, h1, h2, h3]
    by_cases hm : ξ ∈ Set.Icc (1 : Fin 1 → ℝ) 2
    · rw [h4.1 hm]
      obtain ⟨b1, b2⟩ := mem_bounds ξ hm
      have hz := normIs s (ξ 0)
      have hx : |ξ 0| = ξ 0 := abs_of_pos (by linarith)
      have hz1 : ‖Complex.I * ((1:ℝ):ℂ) * (s:ℂ) * (ξ 0 : ℂ)‖ ≤ 1 := by
        rw [hz, hx]; nlinarith [abs_nonneg s]
      have key := Complex.norm_exp_sub_one_sub_id_le hz1
      have e : ee s ξ * 1 - ee 0 ξ * 1 - (s - 0) • (Complex.I * ((1:ℝ):ℂ) * (ξ 0 : ℂ) * 1)
          = Complex.exp (Complex.I * ((1:ℝ) : ℂ) * (s : ℂ) * (ξ 0 : ℂ)) - 1
            - Complex.I * ((1:ℝ) : ℂ) * (s : ℂ) * (ξ 0 : ℂ) := by
        simp [ee]
        ring
      rw [e, norm_one, mul_one]
      refine key.trans ?_
      rw [hz, mul_pow, sq_abs, sq_abs]
      have hx4 : ξ 0 ^ 2 ≤ 4 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hx4 (sq_nonneg s)]
    · rw [h4.2 hm]; simp
  have hD : HasDerivAt u v 0 := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hM : 0 ≤ ‖φ‖ := norm_nonneg _
    have hδ : 0 < min (1/2 : ℝ) (c / (4 * ‖φ‖ + 1)) := by positivity
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_min_iff] at hs
    refine (hbound s hs.1.le).trans ?_
    rw [sub_zero, Real.norm_eq_abs]
    have h1 : |s| * (4 * ‖φ‖ + 1) ≤ c := by
      have h2 := hs.2.le
      rwa [le_div_iff₀ (by positivity)] at h2
    have e2 : 4 * s^2 * ‖φ‖ = |s| * (4 * ‖φ‖) * |s| := by rw [← sq_abs]; ring
    rw [e2]
    gcongr
    nlinarith [abs_nonneg s]
  have hmain := h 1 0 1 φ u v huae hD
  have hfin : ∀ᵐ ξ ∂(volume : Measure (Fin 1 → ℝ)), ξ ∉ Set.Icc (1 : Fin 1 → ℝ) 2 := by
    filter_upwards [hmain, hvae, hφ] with ξ h1 h2 h3 hm
    rw [h2, h3.1 hm] at h1
    obtain ⟨b1, b2⟩ := mem_bounds ξ hm
    simp only [Complex.ofReal_one] at h1
    have h4 : (2 : ℂ) * Complex.I * (ξ 0 : ℂ) = 0 := by linear_combination h1
    simp [Complex.I_ne_zero] at h4
    linarith
  rw [ae_iff] at hfin
  have hset : {a : Fin 1 → ℝ | ¬ a ∉ Set.Icc (1 : Fin 1 → ℝ) 2} = Set.Icc (1 : Fin 1 → ℝ) 2 := by
    ext a; simp
  rw [hset, hvol] at hfin
  exact one_ne_zero hfin
