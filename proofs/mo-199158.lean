import OMAStatements.S_mo_199158
import Mathlib

/-!
Proof of `OMA.S_mo_199158.main` (both questions of MathOverflow 199158).

Question 1: in `c_0` the autonomous field `F(x)_n = 2 sqrt(|x_n| ||x||)` is continuous and
satisfies `||F x|| <= 2 ||x||`, but from `x0 = (1/(n+1))_n` there is no solution: along a
solution every coordinate satisfies `(sqrt x_n)' = sqrt ||x|| >= 1/2` near `t = 0`, so at a
small time `e > 0` all coordinates are at least `e^2/4`, contradicting `x(e) in c_0`.

Question 2: on `[-T, T]` the field `A(t) (r x)`, with `r` the radial retraction onto a ball of
radius `R = ||x0|| exp(M T) + 1`, is globally bounded and Lipschitz, so Picard-Lindelof gives
a solution; Gronwall shows it stays in the ball, hence solves the linear equation. Solutions
on growing intervals agree by uniqueness (Gronwall) and are glued to a global solution.
-/

open MeasureTheory Set Filter Topology Metric
open scoped NNReal

namespace OMA.P199158



/-- The Banach space `c_0` of real sequences tending to zero, with the sup norm. -/
abbrev c0 := ZeroAtInftyContinuousMap ℕ ℝ

lemma c0_tendsto (f : c0) : Tendsto (fun n => f n) atTop (𝓝 0) := by
  have := f.zero_at_infty'
  rwa [cocompact_eq_atTop] at this

/-- Build an element of `c_0` from a null sequence. -/
noncomputable def mk (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0)) : c0 :=
  ⟨⟨g, continuous_of_discreteTopology⟩, by rw [cocompact_eq_atTop]; exact hg⟩

@[simp] lemma mk_apply (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0)) (n : ℕ) : mk g hg n = g n := rfl

lemma abs_apply_le (f : c0) (n : ℕ) : |f n| ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF n

lemma norm_le_of {f : c0} {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, |f n| ≤ C) : ‖f‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).2 h

/-- Evaluation at `n` as a continuous linear functional. -/
noncomputable def ev (n : ℕ) : c0 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => f n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun f => by simpa using abs_apply_le f n)

@[simp] lemma ev_apply (n : ℕ) (f : c0) : ev n f = f n := rfl

lemma abs_sqrt_sub_sqrt_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this b a hb ha (le_of_not_ge hab)
  have h1 : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hab
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  have h2 : Real.sqrt a ≤ Real.sqrt (a - b) + Real.sqrt b := by
    rw [Real.sqrt_le_left (by positivity)]
    have := Real.sq_sqrt (show 0 ≤ a - b by linarith)
    have := Real.sq_sqrt hb
    nlinarith [Real.sqrt_nonneg (a - b), Real.sqrt_nonneg b]
  linarith

/-- The vector field: `F(x)_n = 2 sqrt(|x_n| ||x||)`. -/
noncomputable def F (x : c0) : c0 :=
  mk (fun n => 2 * Real.sqrt (|x n| * ‖x‖)) (by
    have h := ((c0_tendsto x).abs.mul_const ‖x‖).sqrt.const_mul 2
    simpa using h)

@[simp] lemma F_apply (x : c0) (n : ℕ) : F x n = 2 * Real.sqrt (|x n| * ‖x‖) := rfl

lemma norm_F_le (x : c0) : ‖F x‖ ≤ 2 * ‖x‖ := by
  refine norm_le_of (by positivity) fun n => ?_
  rw [F_apply, abs_of_nonneg (by positivity)]
  have h : |x n| * ‖x‖ ≤ ‖x‖ ^ 2 := by
    have := abs_apply_le x n; have := norm_nonneg x; nlinarith
  have : Real.sqrt (|x n| * ‖x‖) ≤ ‖x‖ := by
    rw [Real.sqrt_le_left (norm_nonneg x)]; exact h
  linarith

lemma dist_F_le (x y : c0) : dist (F y) (F x) ≤ 2 * Real.sqrt (‖y - x‖ * (‖y‖ + ‖x‖)) := by
  rw [dist_eq_norm]
  refine norm_le_of (by positivity) fun n => ?_
  simp only [ZeroAtInftyContinuousMap.sub_apply, F_apply]
  rw [← mul_sub, abs_mul, abs_two]
  gcongr
  refine (abs_sqrt_sub_sqrt_le _ _ (by positivity) (by positivity)).trans ?_
  apply Real.sqrt_le_sqrt
  have e : |y n| * ‖y‖ - |x n| * ‖x‖ = (|y n| - |x n|) * ‖y‖ + |x n| * (‖y‖ - ‖x‖) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg y), abs_abs]
  have h1 : |(|y n| - |x n|)| ≤ ‖y - x‖ := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    have := abs_apply_le (y - x) n
    simpa using this
  have h2 : |‖y‖ - ‖x‖| ≤ ‖y - x‖ := abs_norm_sub_norm_le y x
  have h3 := abs_apply_le x n
  have := norm_nonneg y; have := norm_nonneg x; have := norm_nonneg (y - x)
  have := abs_nonneg (x n)
  nlinarith [mul_le_mul h1 (le_refl ‖y‖) (norm_nonneg y) (norm_nonneg _),
    mul_le_mul h3 h2 (abs_nonneg _) (norm_nonneg _)]

lemma continuous_F : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hg : Tendsto (fun y : c0 => 2 * Real.sqrt (‖y - x‖ * (‖y‖ + ‖x‖))) (𝓝 x) (𝓝 0) := by
    have : Continuous (fun y : c0 => 2 * Real.sqrt (‖y - x‖ * (‖y‖ + ‖x‖))) := by fun_prop
    have h := this.tendsto x
    simpa using h
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => dist_F_le x y) hg

/-- The starting point `(1/(n+1))_n`. -/
noncomputable def x0 : c0 := mk (fun n : ℕ => 1 / ((n : ℝ) + 1)) tendsto_one_div_add_atTop_nhds_zero_nat

lemma no_solution : ¬ ∃ x : ℝ → c0, x 0 = x0 ∧ ∀ t, HasDerivAt x (F (x t)) t := by
  rintro ⟨x, hx0, hx⟩
  have hn0 : 1 ≤ ‖x 0‖ := by
    have := abs_apply_le x0 0
    rw [hx0]; simpa [x0] using this
  -- the norm stays above 1/2 near 0
  have hcont : ContinuousAt (fun t => ‖x t‖) 0 := (hx 0).continuousAt.norm
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 1 / 2 < ‖x t‖ :=
    hcont.eventually (lt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp hev
  set ε := δ / 2 with hε
  have hεpos : 0 < ε := by positivity
  have hnorm : ∀ t ∈ Icc 0 ε, 1 / 2 < ‖x t‖ := by
    intro t ht
    apply hδb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
  -- each component at time ε is at least ε^2/4
  have hcomp : ∀ n : ℕ, ε ^ 2 / 4 ≤ x ε n := by
    intro n
    set u : ℝ → ℝ := fun t => x t n with hu
    have hu' : ∀ t, HasDerivAt u (2 * Real.sqrt (|u t| * ‖x t‖)) t := by
      intro t
      have := (ev n).hasFDerivAt.comp_hasDerivAt t (hx t)
      simpa [Function.comp_def, hu] using this
    have hmono : Monotone u :=
      monotone_of_hasDerivAt_nonneg hu' (fun t => by positivity)
    have hu0 : u 0 = 1 / ((n : ℝ) + 1) := by simp [hu, hx0, x0]
    have hupos : ∀ t, 0 ≤ t → 0 < u t := by
      intro t ht
      have := hmono ht
      rw [hu0] at this
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    let w : ℝ → ℝ := fun t => Real.sqrt (u t) - t / 2
    have hw : MonotoneOn w (Icc 0 ε) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ε)
        (f' := fun t => Real.sqrt ‖x t‖ - 1 / 2) ?_ ?_ ?_
      · exact ((Continuous.sqrt (continuous_iff_continuousAt.2
          fun t => (hu' t).continuousAt)).sub (continuous_id.div_const 2)).continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        have hpos := hupos t ht.1.le
        have h1 := (hu' t).sqrt hpos.ne'
        have h2 := h1.sub ((hasDerivAt_id t).div_const 2)
        have e : 2 * Real.sqrt (|u t| * ‖x t‖) / (2 * Real.sqrt (u t)) - 1 / 2
            = Real.sqrt ‖x t‖ - 1 / 2 := by
          rw [abs_of_pos hpos, Real.sqrt_mul hpos.le]
          have : 0 < Real.sqrt (u t) := Real.sqrt_pos.2 hpos
          field_simp
        rw [e] at h2
        exact h2.hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have h := hnorm t ⟨ht.1.le, ht.2.le⟩
        have : 1 / 2 ≤ Real.sqrt ‖x t‖ := by
          rw [Real.le_sqrt (by norm_num) (norm_nonneg _)]; nlinarith
        linarith
    have hle := hw ⟨le_rfl, hεpos.le⟩ ⟨hεpos.le, le_rfl⟩ hεpos.le
    simp only [w, zero_div, sub_zero] at hle
    have hs : ε / 2 ≤ Real.sqrt (u ε) := by
      have := Real.sqrt_nonneg (u 0); linarith
    have hsq := Real.sq_sqrt (hupos ε hεpos.le).le
    have : (ε / 2) ^ 2 ≤ Real.sqrt (u ε) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity) hs
    show ε ^ 2 / 4 ≤ u ε
    nlinarith
  have ht := c0_tendsto (x ε)
  have hpos : 0 < ε ^ 2 / 4 := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) (ε ^ 2 / 4) hpos
  have h1 := hN N le_rfl
  have h2 := hcomp N
  rw [Real.dist_eq, sub_zero] at h1
  have := le_abs_self (x ε N)
  linarith




section Retraction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The scalar factor of the radial retraction onto the closed ball of radius `R`. -/
noncomputable def sc (R : ℝ) (x : E) : ℝ := if ‖x‖ ≤ R then 1 else R / ‖x‖

/-- The radial retraction onto the closed ball of radius `R`. -/
noncomputable def retr (R : ℝ) (x : E) : E := sc R x • x

lemma sc_nonneg {R : ℝ} (hR : 0 ≤ R) (x : E) : 0 ≤ sc R x := by
  unfold sc; split_ifs <;> positivity

lemma sc_le_one {R : ℝ} (hR : 0 ≤ R) (x : E) : sc R x ≤ 1 := by
  unfold sc; split_ifs with h
  · exact le_rfl
  · rw [not_le] at h
    rw [div_le_one (by linarith)]; exact h.le

lemma sc_mul_norm_le {R : ℝ} (hR : 0 ≤ R) (x : E) : sc R x * ‖x‖ ≤ R := by
  unfold sc; split_ifs with h
  · simpa using h
  · rw [not_le] at h
    rw [div_mul_cancel₀ _ (by linarith)]

lemma retr_of_le {R : ℝ} {x : E} (h : ‖x‖ ≤ R) : retr R x = x := by
  simp [retr, sc, h]

lemma norm_retr_le {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖retr R x‖ ≤ ‖x‖ ∧ ‖retr R x‖ ≤ R := by
  have h0 := sc_nonneg hR x
  have h1 := sc_le_one hR x
  have h2 := sc_mul_norm_le hR x
  rw [retr, norm_smul, Real.norm_of_nonneg h0]
  refine ⟨?_, h2⟩
  have := norm_nonneg x
  nlinarith

lemma key_ineq {R : ℝ} (hR : 0 < R) {x y : E} (hxy : ‖y‖ ≤ ‖x‖) :
    |sc R x - sc R y| * ‖y‖ ≤ ‖x‖ - ‖y‖ := by
  have hy0 := norm_nonneg y
  unfold sc
  by_cases hx : ‖x‖ ≤ R
  · have hy : ‖y‖ ≤ R := hxy.trans hx
    simp [hx, hy]; linarith
  · rw [not_le] at hx
    have hxpos : 0 < ‖x‖ := by linarith
    by_cases hy : ‖y‖ ≤ R
    · simp only [hx.not_ge, hy, if_false, if_true]
      have h1 : R / ‖x‖ ≤ 1 := by rw [div_le_one hxpos]; exact hx.le
      have h2 : 0 ≤ R / ‖x‖ := by positivity
      rw [abs_of_nonpos (by linarith)]
      have : (1 - R / ‖x‖) * ‖y‖ ≤ (1 - R / ‖x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_left hxy (by linarith)
      have h3 : (1 - R / ‖x‖) * ‖x‖ = ‖x‖ - R := by field_simp
      nlinarith
    · rw [not_le] at hy
      simp only [hx.not_ge, hy.not_ge, if_false]
      have hypos : 0 < ‖y‖ := by linarith
      have h4 : R / ‖x‖ - R / ‖y‖ = - (R * (‖x‖ - ‖y‖) / (‖x‖ * ‖y‖)) := by
        field_simp; ring
      have h5 : 0 ≤ R * (‖x‖ - ‖y‖) / (‖x‖ * ‖y‖) := by
        apply div_nonneg _ (by positivity); nlinarith
      rw [h4, abs_neg, abs_of_nonneg h5]
      have h6 : R * (‖x‖ - ‖y‖) / (‖x‖ * ‖y‖) * ‖y‖ = R * (‖x‖ - ‖y‖) / ‖x‖ := by
        field_simp
      rw [h6, div_le_iff₀ hxpos]
      nlinarith

lemma retr_dist_le {R : ℝ} (hR : 0 < R) {x y : E} (hxy : ‖y‖ ≤ ‖x‖) :
    dist (retr R x) (retr R y) ≤ 2 * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have e : retr R x - retr R y = sc R x • (x - y) + (sc R x - sc R y) • y := by
    simp only [retr, smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sc_nonneg hR.le x), Real.norm_eq_abs]
  have h1 := sc_le_one hR.le x
  have h0 := sc_nonneg hR.le x
  have h2 := key_ineq hR hxy
  have h3 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
  have h4 : sc R x * ‖x - y‖ ≤ ‖x - y‖ := by
    have := norm_nonneg (x - y); nlinarith
  linarith

lemma retr_lipschitz {R : ℝ} (hR : 0 < R) : LipschitzWith 2 (retr R : E → E) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rcases le_total ‖y‖ ‖x‖ with h | h
  · simpa using retr_dist_le hR h
  · rw [dist_comm, dist_comm x]; simpa using retr_dist_le hR h

end Retraction

section Linear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma local_sol (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (x₀ : E) (T : ℝ) (hT : 0 < T) :
    ∃ y : ℝ → E, y 0 = x₀ ∧
      ∀ t ∈ Icc (-T) T, HasDerivWithinAt y (A t (y t)) (Icc (-T) T) t := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    hA.continuousOn
  set M : ℝ≥0 := C.toNNReal with hMdef
  have hM : ∀ t ∈ Icc (-T) T, ‖A t‖ ≤ M := fun t ht =>
    (hC t ht).trans (Real.le_coe_toNNReal C)
  set R : ℝ≥0 := ⟨‖x₀‖ * Real.exp (M * T) + 1, add_nonneg (by positivity) zero_le_one⟩ with hRdef
  have hRpos : (0 : ℝ) < R := by
    show (0 : ℝ) < ‖x₀‖ * Real.exp (M * T) + 1
    exact add_pos_of_nonneg_of_pos (by positivity) one_pos
  set Tn : ℝ≥0 := T.toNNReal with hTn
  have hTn' : (Tn : ℝ) = T := Real.coe_toNNReal T hT.le
  let f : ℝ → E → E := fun t x => A t (retr (R : ℝ) x)
  have t0mem : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hPL : IsPicardLindelof f (⟨0, t0mem⟩ : Icc (-T) T) x₀ (M * R * Tn) 0 (M * R) (M * 2) := by
    refine ⟨fun t ht => ?_, fun x _ => ?_, fun t ht x _ => ?_, ?_⟩
    · have hl : LipschitzWith (M * 2) (fun x => A t (retr (R : ℝ) x)) := by
        have h1 : LipschitzWith M (A t) := (A t).lipschitz.weaken (by
          rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hM t ht)
        exact h1.comp (retr_lipschitz hRpos)
      exact hl.lipschitzOnWith
    · exact (hA.clm_apply continuous_const).continuousOn
    · have h1 := (A t).le_opNorm (retr (R : ℝ) x)
      have h2 := (norm_retr_le hRpos.le x).2
      have h3 := hM t ht
      calc ‖f t x‖ ≤ ‖A t‖ * ‖retr (R : ℝ) x‖ := h1
        _ ≤ M * R := mul_le_mul h3 h2 (norm_nonneg _) (NNReal.coe_nonneg _)
        _ = ((M * R : ℝ≥0) : ℝ) := by simp
    · simp only [NNReal.coe_mul, NNReal.coe_zero, sub_zero, hTn']
      simp
  obtain ⟨y, hy0, hy⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  simp only at hy0
  have hbound : ∀ t ∈ Icc (-T) T, ‖f t (y t)‖ ≤ M * ‖y t‖ := by
    intro t ht
    calc ‖f t (y t)‖ ≤ ‖A t‖ * ‖retr (R : ℝ) (y t)‖ := (A t).le_opNorm _
      _ ≤ M * ‖y t‖ := mul_le_mul (hM t ht) (norm_retr_le hRpos.le _).1 (norm_nonneg _)
          (NNReal.coe_nonneg _)
  -- forward Gronwall
  have hfwd : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ ‖x₀‖ * Real.exp (M * t) := by
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := y) (f' := fun t => f t (y t))
      (δ := ‖x₀‖) (K := M) (ε := 0) (a := 0) (b := T)
      (fun t ht => (hy t ⟨by linarith [ht.1], ht.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc (by linarith) le_rfl))
      (fun t ht => (hy t ⟨by linarith [ht.1], ht.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨by linarith [ht.1], ht.2⟩))
      (by rw [hy0])
      (fun t ht => by
        have := hbound t ⟨by linarith [ht.1], ht.2.le⟩
        linarith)
    intro t ht
    have h := this t ht
    rwa [gronwallBound_ε0, sub_zero] at h
  -- backward Gronwall
  have hbwd : ∀ s ∈ Icc 0 T, ‖y (-s)‖ ≤ ‖x₀‖ * Real.exp (M * s) := by
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => y (-s))
      (f' := fun s => (-1 : ℝ) • f (-s) (y (-s)))
      (δ := ‖x₀‖) (K := M) (ε := 0) (a := 0) (b := T)
      (fun s hs => by
        have hc : ContinuousOn y (Icc (-T) T) := fun t ht => (hy t ht).continuousWithinAt
        refine (hc.comp continuousOn_neg ?_) s hs
        intro u hu; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      (fun s hs => by
        have h1 : HasDerivWithinAt y (f (-s) (y (-s))) (Iic (-s)) (-s) :=
          (hy (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsLE_of_mem ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        have h2 : HasDerivWithinAt (fun s : ℝ => -s) (-1) (Ici s) s := (hasDerivAt_neg s).hasDerivWithinAt
        have h3 := h1.scomp s h2 (fun u hu => by simp only [mem_Iic, neg_le_neg_iff]; exact hu)
        exact h3)
      (by simp [hy0])
      (fun s hs => by
        have := hbound (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        rw [norm_smul]; simp only [norm_neg, norm_one, one_mul]
        linarith)
    intro s hs
    have h := this s hs
    rwa [gronwallBound_ε0, sub_zero] at h
  have hin : ∀ t ∈ Icc (-T) T, ‖y t‖ ≤ R := by
    intro t ht
    have hx : ‖x₀‖ * Real.exp (M * |t|) ≤ ‖x₀‖ * Real.exp (M * T) := by
      gcongr
      exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hR' : (R : ℝ) = ‖x₀‖ * Real.exp (M * T) + 1 := rfl
    rcases le_total 0 t with h | h
    · have := hfwd t ⟨h, ht.2⟩; rw [abs_of_nonneg h] at hx; linarith
    · have := hbwd (-t) ⟨by linarith, by linarith [ht.1]⟩
      rw [neg_neg] at this; rw [abs_of_nonpos h] at hx; linarith
  refine ⟨y, hy0, fun t ht => ?_⟩
  have := hy t ht
  simp only [f, retr_of_le (hin t ht)] at this
  exact this

lemma agree (A : ℝ → E →L[ℝ] E) (hA : Continuous A) {y z : ℝ → E} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (h0 : y 0 = z 0)
    (hy : ∀ t ∈ Icc (-a) a, HasDerivWithinAt y (A t (y t)) (Icc (-a) a) t)
    (hz : ∀ t ∈ Icc (-b) b, HasDerivWithinAt z (A t (z t)) (Icc (-b) b) t) :
    EqOn y z (Icc (-a) a) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn
    hA.continuousOn
  have hL : ∀ t ∈ Icc (-a) a, LipschitzOnWith C.toNNReal (A t) univ := by
    intro t ht
    refine ((A t).lipschitz.weaken ?_).lipschitzOnWith
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hC t ht).trans (Real.le_coe_toNNReal C)
  have hyc : ContinuousOn y (Icc (-a) a) := fun t ht => (hy t ht).continuousWithinAt
  have hzc : ContinuousOn z (Icc (-b) b) := fun t ht => (hz t ht).continuousWithinAt
  have hsub : Icc (-a) a ⊆ Icc (-b) b := Icc_subset_Icc (by linarith) hab
  have hR : EqOn y z (Icc 0 a) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun t => A t) (s := fun _ => univ)
      (fun t ht => hL t ⟨by linarith [ht.1], ht.2.le⟩)
      (hyc.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun t ht => (hy t ⟨by linarith [ht.1], ht.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨by linarith [ht.1], ht.2⟩))
      (fun _ _ => trivial)
      ((hzc.mono hsub).mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun t ht => (hz t ⟨by linarith [ht.1], by linarith [ht.2]⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      (fun _ _ => trivial) h0
  have hLft : EqOn y z (Icc (-a) 0) := by
    refine ODE_solution_unique_of_mem_Icc_left (v := fun t => A t) (s := fun _ => univ)
      (fun t ht => hL t ⟨ht.1.le, by linarith [ht.2]⟩)
      (hyc.mono (Icc_subset_Icc le_rfl (by linarith)))
      (fun t ht => (hy t ⟨ht.1.le, by linarith [ht.2]⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, by linarith [ht.2]⟩))
      (fun _ _ => trivial)
      ((hzc.mono hsub).mono (Icc_subset_Icc le_rfl (by linarith)))
      (fun t ht => (hz t ⟨by linarith [ht.1], by linarith [ht.2]⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      (fun _ _ => trivial) h0
  intro t ht
  rcases le_total 0 t with h | h
  · exact hR ⟨h, ht.2⟩
  · exact hLft ⟨ht.1, h⟩

lemma global_sol (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t, HasDerivAt x (A t (x t)) t := by
  choose y hy0 hy using fun T : ℝ => local_sol A hA x₀ (|T| + 1) (by positivity)
  have hag : ∀ T₁ T₂ : ℝ, ∀ s, |s| ≤ |T₁| + 1 → |s| ≤ |T₂| + 1 → y T₁ s = y T₂ s := by
    intro T₁ T₂ s h1 h2
    rcases le_total (|T₁| + 1) (|T₂| + 1) with h | h
    · exact agree A hA (by positivity) h ((hy0 T₁).trans (hy0 T₂).symm) (hy T₁) (hy T₂)
        (abs_le.mp h1)
    · exact (agree A hA (by positivity) h ((hy0 T₂).trans (hy0 T₁).symm) (hy T₂) (hy T₁)
        (abs_le.mp h2)).symm
  refine ⟨fun t => y t t, hy0 0, fun t => ?_⟩
  have hd : HasDerivAt (y t) (A t (y t t)) t := by
    have hmem : t ∈ Icc (-(|t| + 1)) (|t| + 1) :=
      abs_le.mp (by linarith)
    refine (hy t t hmem).hasDerivAt (Icc_mem_nhds ?_ ?_)
    · have := neg_abs_le t; linarith
    · have := le_abs_self t; linarith
  refine hd.congr_of_eventuallyEq ?_
  have hball : ball t 1 ∈ 𝓝 t := ball_mem_nhds t one_pos
  filter_upwards [hball] with s hs
  rw [mem_ball, Real.dist_eq] at hs
  have : |s| ≤ |t| + 1 := by
    have := abs_sub_abs_le_abs_sub s t; linarith
  exact hag s t s (le_add_of_nonneg_right zero_le_one) this

end Linear


end OMA.P199158

theorem OMA.solution : type_of% @OMA.S_mo_199158.main :=
  ⟨⟨OMA.P199158.c0, inferInstance, inferInstance, inferInstance,
      fun _ x => OMA.P199158.F x, fun _ => 2,
      OMA.P199158.continuous_F.comp continuous_snd,
      MeasureTheory.locallyIntegrable_const 2,
      fun _ x => OMA.P199158.norm_F_le x,
      OMA.P199158.x0, OMA.P199158.no_solution⟩,
    fun E _ _ _ A hA x₀ => OMA.P199158.global_sol A hA x₀⟩
