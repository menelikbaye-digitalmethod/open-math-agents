import OMAStatements.S_mo_311307
import Mathlib
open MeasureTheory Filter Set Topology
private theorem mixingAux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → E) (hx : ∀ n, ‖x n‖ ^ 2 ≤ 1)
    (hh : ∀ k, Tendsto (fun n => inner ℝ (x k) (x n)) atTop (𝓝 0)) (b : E) :
    Tendsto (fun n => inner ℝ b (x n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro e he
  by_contra h
  have bad := not_eventually.mp h
  have step (k : ℕ) : ∃ v : E, Tendsto (fun n => inner ℝ v (x n)) atTop (𝓝 0) ∧
      ‖b-v‖^2 ≤ ‖b‖^2 - k*(e/2)^2 := by
    induction k with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨v,hv,hs⟩ := ih
      obtain ⟨n, hn, hm⟩ := (bad.and_eventually ((Metric.tendsto_nhds.mp hv) (e/2) (by positivity))).exists
      simp only [Real.dist_eq, sub_zero, not_lt] at hn hm
      let c := inner ℝ (b-v) (x n)
      have hc : e/2 ≤ |c| := by
        dsimp [c]; rw [inner_sub_left]; have := abs_sub_abs_le_abs_sub (inner ℝ b (x n)) (inner ℝ v (x n)); linarith
      refine ⟨v + c • x n, ?_, ?_⟩
      · simpa [inner_add_left, real_inner_smul_left] using hv.add ((hh n).const_mul c)
      · rw [← sub_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Nat.cast_succ]
        change ‖b-v‖^2 - 2*(c*c) + c^2*‖x n‖^2 ≤ _
        have hsq := mul_self_le_mul_self (show 0 ≤ e/2 by positivity) hc
        rw [← sq, ← sq, sq_abs] at hsq
        nlinarith [mul_le_mul_of_nonneg_left (hx n) (sq_nonneg c)]
  obtain ⟨k,hk⟩ := exists_nat_gt (‖b‖^2 / (e/2)^2)
  obtain ⟨v,_,hv⟩ := step k
  have := (div_lt_iff₀ (show 0 < (e/2)^2 by positivity)).mp hk
  nlinarith [sq_nonneg ‖b-v‖]
theorem OMA.solution : type_of% @OMA.S_mo_311307.main := by
  intro X _ μ _ T hT
  constructor
  · intro h A hA
    simpa [pow_two] using h A hA A hA
  · intro h A hA B hB
    let v := fun (S : Set X) (hs : MeasurableSet S) => indicatorConstLp 2 hs (measure_ne_top μ S) (1 : ℝ)
    have hv (S R : Set X) (hs : MeasurableSet S) (hr : MeasurableSet R) : inner ℝ (v S hs) (v R hr) = μ.real (S ∩ R) := by
      simp [v, L2.inner_indicatorConstLp_indicatorConstLp]
    let D (n : ℕ) := T^[n] ⁻¹' A
    have hd (n) : MeasurableSet (D n) := (hT.iterate n).measurable hA
    have hm (n) : μ.real (D n) = μ.real A := congrArg ENNReal.toReal ((hT.iterate n).measure_preimage hA.nullMeasurableSet)
    let x (n : ℕ) := v (D n) (hd n) - μ.real A • v univ MeasurableSet.univ
    have h1 (S) (hs : MeasurableSet S) (n) : inner ℝ (v S hs) (x n) = μ.real (S ∩ D n) - μ.real S * μ.real A := by
      simp [x, inner_sub_right, real_inner_smul_right, hv, mul_comm]
    have h2 (k n) : inner ℝ (x k) (x n) = μ.real (D k ∩ D n) - μ.real A ^ 2 := by
      change inner ℝ (v (D k) (hd k) - μ.real A • v univ MeasurableSet.univ) (x n) = _
      rw [inner_sub_left, real_inner_smul_left, h1, h1]
      simp [hm, pow_two]
    have hx (n) : ‖x n‖^2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq, h2, inter_self, hm]
      have ha := measureReal_mono (μ := μ) (subset_univ A)
      simp at ha
      nlinarith [sq_nonneg (μ.real A)]
    have hh (k) : Tendsto (fun n => inner ℝ (x k) (x n)) atTop (𝓝 0) := by
      apply (tendsto_add_atTop_iff_nat k).mp
      have eqn (n) : μ.real (D k ∩ D (n+k)) = μ.real (A ∩ D n) := by
        dsimp only [D]; rw [Function.iterate_add, preimage_comp, ← preimage_inter]
        exact congrArg ENNReal.toReal ((hT.iterate k).measure_preimage (hA.inter (hd n)).nullMeasurableSet)
      simp only [h2, eqn]
      have hh' : Tendsto (fun n => μ.real (A ∩ D n) - μ.real A^2) atTop (𝓝 (μ.real A^2 - μ.real A^2)) := (h A hA).sub_const _
      rwa [sub_self] at hh'
    have H := (mixingAux x hx hh (v B hB)).add_const (μ.real B * μ.real A)
    simpa only [h1, sub_add_cancel, zero_add, D] using H
