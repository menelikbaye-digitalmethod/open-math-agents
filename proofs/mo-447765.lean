import OMAStatements.S_mo_447765

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory BigOperators

noncomputable section

namespace BridgeCost

theorem sum_endpoint {W E : Type*} [Fintype W] [Fintype E] [DecidableEq E]
    (endpoints : W → E) (p : W → ℝ) (g : E → ℝ) :
    (∑ w, p w * g (endpoints w)) = ∑ e, endpointMass endpoints p e * g e := by
  rw [← Finset.sum_fiberwise Finset.univ endpoints]
  apply Finset.sum_congr rfl
  intro e _
  rw [endpointMass, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w hw
  have eq : endpoints w = e := (Finset.mem_filter.mp hw).2
  rw [eq]

theorem mass_nonnegative {W E : Type*} [Fintype W] [DecidableEq E]
    (endpoints : W → E) (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (e : E) :
    0 ≤ endpointMass endpoints p e := Finset.sum_nonneg fun w _ => hp w

theorem single_le_endpoint {W E : Type*} [Fintype W] [DecidableEq E]
    (endpoints : W → E) (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (w : W) :
    p w ≤ endpointMass endpoints p (endpoints w) :=
  Finset.single_le_sum (fun v _ => hp v) (by simp)

theorem lift_preserves {W E : Type*} [Fintype W] [DecidableEq E]
    (endpoints : W → E) (r : W → ℝ) (target : E → ℝ) (e : E)
    (hr : 0 < endpointMass endpoints r e) :
    endpointMass endpoints (liftEndpoint endpoints r target) e = target e := by
  unfold endpointMass
  calc
    (∑ w ∈ Finset.univ.filter (fun w => endpoints w = e), liftEndpoint endpoints r target w) =
        ∑ w ∈ Finset.univ.filter (fun w => endpoints w = e),
          (target e / endpointMass endpoints r e) * r w := by
      apply Finset.sum_congr rfl
      intro w hw
      unfold liftEndpoint
      rw [(Finset.mem_filter.mp hw).2]
    _ = target e := by
      rw [← Finset.mul_sum]
      change (target e / endpointMass endpoints r e) * endpointMass endpoints r e = _
      field_simp [hr.ne']

theorem entropy_point (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (support : 0 < p → 0 < q) :
    p-q ≤ p * Real.log (p/q) := by
  by_cases hp0 : p=0
  · simp [hp0, hq]
  have ppos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have qpos := support ppos
  have bound := Real.log_le_sub_one_of_pos (div_pos qpos ppos)
  have weighted := mul_le_mul_of_nonneg_left bound hp
  have linear : p*(q/p-1) = q-p := by field_simp [hp0]
  rw [linear, Real.log_div qpos.ne' hp0] at weighted
  rw [Real.log_div hp0 qpos.ne']
  linarith

theorem gap_nonnegative {W : Type*} [Fintype W] (p q : W → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w) (support : ∀ w, 0 < p w → 0 < q w)
    (same : ∑ w, p w = ∑ w, q w) : 0 ≤ relativeEntropy p q := by
  have le := Finset.sum_le_sum (s:=Finset.univ) fun w _ => entropy_point (p w) (q w) (hp w) (hq w) (support w)
  rwa [Finset.sum_sub_distrib, same, sub_self] at le

theorem relativeEntropy_disintegration {W E : Type*} [Fintype W] [Fintype E] [DecidableEq E]
    (endpoints : W → E) (p r : W → ℝ) (hp : ∀ w, 0 ≤ p w) (hr : ∀ w, 0 < r w)
    (hrMass : ∀ e, 0 < endpointMass endpoints r e) :
    let η := endpointMass endpoints p
    let q := liftEndpoint endpoints r η
    (∀ e, endpointMass endpoints q e = η e) ∧ (∀ w, 0 ≤ q w) ∧
      relativeEntropy p r = relativeEntropy η (endpointMass endpoints r) +
        relativeEntropy p q ∧
      0 ≤ relativeEntropy p q := by
  let η := endpointMass endpoints p
  let q := liftEndpoint endpoints r η
  have qMass (e : E) : endpointMass endpoints q e = η e :=
    lift_preserves endpoints r η e (hrMass e)
  have qNonneg (w : W) : 0 ≤ q w :=
    mul_nonneg (div_nonneg (mass_nonnegative endpoints p hp _) (hrMass _).le) (hr w).le
  have support (w : W) (hpos : 0 < p w) : 0 < q w :=
    mul_pos (div_pos (hpos.trans_le (single_le_endpoint endpoints p hp w)) (hrMass _)) (hr w)
  refine ⟨qMass,qNonneg,?_,?_⟩
  · let logRatio : E → ℝ := fun e => Real.log (η e / endpointMass endpoints r e)
    change relativeEntropy p r =
      (∑ e, η e * logRatio e) + relativeEntropy p q
    rw [← sum_endpoint endpoints p logRatio]
    unfold relativeEntropy
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hp0 : p w=0
    · simp [hp0]
    have ppos : 0 < p w := lt_of_le_of_ne (hp w) (Ne.symm hp0)
    have qpos := support w ppos
    have etaPos : 0 < η (endpoints w) :=
      ppos.trans_le (single_le_endpoint endpoints p hp w)
    have ratPos : 0 < η (endpoints w) / endpointMass endpoints r (endpoints w) :=
      div_pos etaPos (hrMass _)
    have identity : (η (endpoints w) / endpointMass endpoints r (endpoints w)) * (p w / q w)
        = p w / r w := by
      change (η (endpoints w) / endpointMass endpoints r (endpoints w)) *
        (p w / ((η (endpoints w) / endpointMass endpoints r (endpoints w)) * r w)) = _
      field_simp [etaPos.ne', (hrMass (endpoints w)).ne', (hr w).ne']
    dsimp only [logRatio]
    rw [← mul_add, ← Real.log_mul ratPos.ne' (div_pos ppos qpos).ne', identity]
  · apply gap_nonnegative p q hp qNonneg support
    calc
      (∑ w, p w) = ∑ e, η e := by
        simpa only [mul_one] using sum_endpoint endpoints p (fun _ => 1)
      _ = ∑ w, q w := by
        simpa only [mul_one, qMass] using (sum_endpoint endpoints q (fun _ => 1)).symm

theorem gibbs_entropy_cost {E : Type*} [Fintype E] [Nonempty E]
    (cost p : E → ℝ) (ε : ℝ) (εpos : 0 < ε) :
    (∑ e, p e * cost e) + ε * (∑ e, p e * Real.log (p e)) =
      ε * relativeEntropy p (gibbsMass cost ε)
        - (ε * Real.log (gibbsNormalizer cost ε)) * (∑ e, p e) := by
  have zpos : 0 < gibbsNormalizer cost ε :=
    Finset.sum_pos (fun e _ => Real.exp_pos (-cost e/ε)) Finset.univ_nonempty
  simp only [relativeEntropy, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases zero : p e = 0
  · simp [zero]
  have wpos : 0 < gibbsMass cost ε e := div_pos (Real.exp_pos _) zpos
  rw [Real.log_div zero wpos.ne', gibbsMass,
    Real.log_div (Real.exp_ne_zero _) zpos.ne', Real.log_exp]
  field_simp [εpos.ne']
  ring


theorem power_kernel_dilation (p eps t x : ℝ) (hp : 1 < p) (ht : 0 < t) :
    powerKernel p eps t x = powerKernel p eps 1 (x/powerScale p t) := by
  have pn : p ≠ 0 := by linarith
  have exponent : (1-1/p)*p = p-1 := by field_simp [pn]
  have scalePos : 0 < powerScale p t := Real.rpow_pos_of_pos ht _
  have scaling : (powerScale p t)^p = t^p/t := by
    unfold powerScale
    rw [← Real.rpow_mul ht.le, exponent, Real.rpow_sub_one ht.ne']
  have action : t*|x/t|^p = |x/powerScale p t|^p := by
    rw [abs_div, abs_of_pos ht, Real.div_rpow (abs_nonneg x) ht.le,
      abs_div, abs_of_pos scalePos, Real.div_rpow (abs_nonneg x) scalePos.le, scaling]
    have positive : 0 < t^p := Real.rpow_pos_of_pos ht _
    field_simp [ht.ne', positive.ne']
  simp only [powerKernel, div_one, one_mul, action]

theorem quadratic_of_two_step {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) (p : ℝ) (hp : 1 < p)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (independent : X ⟂ᵢ[μ] Y) (nonzero : 0 < Var[X; μ])
    (same : μ.map X = μ.map Y) (semigroup : μ.map (X+Y) = μ.map (fun ω => powerScale p 2 * X ω)) :
    p=2 := by
  have sameVar : Var[Y; μ] = Var[X; μ] := by
    rw [← variance_id_map hy.aemeasurable, ← variance_id_map hx.aemeasurable, same]
  have scaledVar : Var[X+Y; μ] = (powerScale p 2)^2 * Var[X; μ] := by
    have scaledMeas : AEMeasurable (fun ω => powerScale p 2 * X ω) μ :=
      aemeasurable_const.mul hx.aemeasurable
    rw [← variance_id_map (hx.add hy).aemeasurable, semigroup, variance_id_map scaledMeas,
      variance_const_mul]
  have ad := independent.variance_add hx hy
  rw [sameVar, scaledVar, ← two_mul] at ad
  have sq : (powerScale p 2)^2 = 2 := (mul_right_cancel₀ nonzero.ne') ad
  have he : (2 : ℝ)^((1-1/p)*2) = 2 := by
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_two]
    exact sq
  have expEq : (1-1/p)*2 = 1 :=
    (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ) < 2)).injective
      (he.trans (Real.rpow_one _).symm)
  have pn : p ≠ 0 := by linarith
  field_simp [pn] at expEq
  linarith


end BridgeCost

open BridgeCost in
theorem OMA.solution : type_of% @OMA.S_mo_447765.main :=
  ⟨fun _ _ _ _ _ => relativeEntropy_disintegration,
    fun _ _ _ => gibbs_entropy_cost, power_kernel_dilation,
    fun _ _ => quadratic_of_two_step⟩
