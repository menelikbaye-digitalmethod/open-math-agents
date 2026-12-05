import OMAStatements.S_arxiv_2003_05389
import Mathlib

open Set Filter Asymptotics
open scoped Topology

namespace KohnShamCounterexample
open OMA.S_arxiv_2003_05389

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem quadratic_bound (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (1 / 8 : ℝ) * ‖x - y‖ ^ (2 : ℝ) ≤ 1 - ‖x + y‖ / 2 := by
  rw [Real.rpow_two]
  have hsum := norm_add_le x y
  rw [hx, hy] at hsum
  have hpar : ‖x - y‖ ^ 2 + ‖x + y‖ ^ 2 = 4 := by
    rw [norm_sub_sq_real, norm_add_sq_real, hx, hy]
    ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hsum) (sub_nonneg.mpr hsum)]

private theorem power_convex_hilbert : PowerConvex H 2 :=
  ⟨1/8, by norm_num, quadratic_bound⟩

private theorem power_convex_dual [CompleteSpace H] : PowerConvex (H →L[ℝ] ℝ) 2 := by
  refine ⟨1/8, by norm_num, ?_⟩
  intro x y hx hy
  let e := InnerProductSpace.toDual ℝ H
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  rw [← e.map_sub, ← e.map_add, e.norm_map, e.norm_map]
  exact quadratic_bound a b (by simpa only [e.norm_map] using hx)
    (by simpa only [e.norm_map] using hy)

omit [InnerProductSpace ℝ H] in
private theorem power_two (x : H) : power 2 x = ‖x‖ ^ 2 / 2 := by
  simp [power]

private theorem duality_two (x : H) : duality 2 x = innerSL ℝ x := by
  unfold duality
  rw [show (power 2 : H → ℝ) = (fun t => (1 / 2 : ℝ) * ‖t‖ ^ 2) by
    funext t; rw [power_two]; ring]
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
  convert h.fderiv using 1
  ext y
  simp

private noncomputable def Fzero (x : H) : EReal := by
  classical
  exact if x = 0 then 0 else ⊤

private theorem closed_Fzero : ClosedProperConvex (Fzero : H → EReal) := by
  have hepi : epigraph (Fzero : H → EReal) = {0} ×ˢ Set.Ici 0 := by
    ext xy
    obtain ⟨x, r⟩ := xy
    by_cases h : x = 0 <;> simp [epigraph, Fzero, h, ← EReal.coe_zero]
  refine ⟨fun x => ?_, ⟨0, by simp [Fzero]⟩, ?_, ?_⟩
  · by_cases h : x = 0 <;> simp [Fzero, h]
  · rw [hepi]
    exact (convex_singleton 0).prod (convex_Ici 0)
  · rw [hepi]
    exact isClosed_singleton.prod isClosed_Ici

private theorem Fzero_ground (v : H →L[ℝ] ℝ) : ground Fzero v = 0 := by
  unfold ground
  apply le_antisymm
  · exact sInf_le ⟨0, by simp [tilt, Fzero]⟩
  · apply le_sInf
    rintro _ ⟨x, rfl⟩
    by_cases h : x = 0 <;> simp [tilt, Fzero, h]

omit [InnerProductSpace ℝ H] in
private theorem reference_value (x : H) :
    regularized Fzero 2 1 x = ‖x‖ ^ 2 / 2 := by
  unfold regularized
  have hh : sInf (range (proximalObjective Fzero 2 1 x)) =
      ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by
    apply le_antisymm
    · exact sInf_le ⟨0, by simp [proximalObjective, Fzero, power_two]⟩
    · apply le_sInf
      rintro _ ⟨y, rfl⟩
      by_cases h : y = 0 <;> simp [proximalObjective, Fzero, h, power_two]
  rw [hh, EReal.toReal_coe]

private theorem reference_grad (x : H) :
    fderiv ℝ (regularized Fzero 2 1) x = innerSL ℝ x := by
  rw [show regularized (Fzero : H → EReal) 2 1 = power 2 by
    funext t; rw [reference_value, power_two]]
  exact duality_two x

private theorem reference_state (x : H) :
    GroundState Fzero 2 1 (-innerSL ℝ x) x := by
  intro y
  simpa only [reference_value, neg_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, real_inner_comm y x] using
    (show ‖x‖ ^ 2 / 2 + - ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 / 2 + - (inner ℝ (y) (x)) by
      have h := sq_nonneg ‖y - x‖
      rw [norm_sub_sq_real] at h
      linarith)

private noncomputable def potential (e x : H) : ℝ := Real.exp (-(inner ℝ (e) (x)))

private noncomputable def Fexp (e x : H) : EReal := (potential e x : EReal)

private theorem closed_Fexp (e : H) : ClosedProperConvex (Fexp e) := by
  have hcont : Continuous (potential e) := Real.continuous_exp.comp ((innerSL ℝ e).continuous.neg)
  have hcon : ConvexOn ℝ univ (potential e) := by
    let L : H →ₗ[ℝ] ℝ := -(innerSL ℝ e).toLinearMap
    have h := convexOn_exp.comp_linearMap L
    rw [Set.preimage_univ] at h
    exact h
  have hep : epigraph (Fexp e) = {xt : H × ℝ | xt.1 ∈ univ ∧ potential e xt.1 ≤ xt.2} := by
    ext x
    simp [epigraph, Fexp]
  refine ⟨fun _ => by simp [Fexp], ⟨0, by simp [Fexp]⟩, ?_, ?_⟩
  · rw [hep]
    exact hcon.convex_epigraph
  · rw [hep]
    simpa only [mem_univ, true_and, Function.comp_apply] using isClosed_le (hcont.comp continuous_fst) continuous_snd

private theorem exp_tangent (e z y : H) :
    potential e z - potential e z * (inner ℝ (e) (y - z)) ≤ potential e y := by
  unfold potential
  have hc := Real.add_one_le_exp (-(inner ℝ (e) (y - z)))
  have hm := mul_le_mul_of_nonneg_left hc (Real.exp_nonneg (-(inner ℝ (e) (z))))
  rw [← Real.exp_add] at hm
  rw [inner_sub_right] at hm ⊢
  rw [show -(inner ℝ (e) (z)) + -((inner ℝ (e) (y)) - (inner ℝ (e) (z))) = -(inner ℝ (e) (y)) by ring] at hm
  linarith

private theorem bound_envelope (e u z : H) :
    regularized (Fexp e) 2 1 u ≤ potential e z + ‖u-z‖ ^ 2 / 2 := by
  unfold regularized
  have hInf := sInf_le (s := range (proximalObjective (Fexp e) 2 1 u))
    (mem_range_self z)
  have hBots : (0 : EReal) ≤ sInf (range (proximalObjective (Fexp e) 2 1 u)) := by
    apply le_sInf
    rintro _ ⟨v, rfl⟩
    simpa [proximalObjective, power_two, Fexp, ← EReal.coe_add, ← EReal.coe_zero] using
      (show 0 ≤ potential e v + ‖u-v‖ ^ 2 / 2 by unfold potential; positivity)
  have hh : sInf (range (proximalObjective (Fexp e) 2 1 u)) ≤ ((potential e z + ‖u-z‖ ^ 2 / 2 : ℝ) : EReal) := by
    simpa [proximalObjective, power_two, Fexp, ← EReal.coe_add] using hInf
  have htop := ne_of_lt (hh.trans_lt (EReal.coe_lt_top _))
  have hbot0 : (⊥ : EReal) < 0 := by
    simpa only [EReal.coe_zero] using (EReal.bot_lt_coe (0 : ℝ))
  have hbot := ne_of_gt (hbot0.trans_le hBots)
  exact EReal.coe_le_coe_iff.mp (by rwa [EReal.coe_toReal htop hbot])

private theorem envelope_lower (e x z u : H) (h : x - z = -(potential e z) • e) :
    potential e z + ‖x-z‖ ^ 2 / 2 + (inner ℝ (x-z) (u-x)) ≤ regularized (Fexp e) 2 1 u := by
  have hs : ∀ t : H,
      potential e z + ‖x-z‖ ^ 2 / 2 + (inner ℝ (x-z) (u-x)) ≤
       potential e t + ‖u-t‖ ^ 2 / 2 := by
    intro t
    have htan := exp_tangent e z t
    have htan' : potential e z + (inner ℝ (x-z) (t-z)) ≤ potential e t := by
      simpa [h, real_inner_smul_left, sub_eq_add_neg] using htan
    have hexpand : ‖u-t‖ ^ 2 = ‖x-z‖ ^ 2 + 2 * (inner ℝ (x-z) (u-x)) -
        2 * (inner ℝ (x-z) (t-z)) + ‖(u-x)-(t-z)‖ ^ 2 := by
      conv_lhs => rw [show u-t = (x-z)+((u-x)-(t-z)) by abel]
      rw [norm_add_sq_real, inner_sub_right]
      ring
    nlinarith [sq_nonneg ‖(u-x)-(t-z)‖]
  unfold regularized
  have hlower : ((potential e z + ‖x-z‖ ^ 2 / 2 + (inner ℝ (x-z) (u-x)) : ℝ) : EReal) ≤
      sInf (range (proximalObjective (Fexp e) 2 1 u)) := by
    apply le_sInf
    rintro _ ⟨t, rfl⟩
    simpa [proximalObjective, power_two, Fexp, ← EReal.coe_add] using EReal.coe_le_coe_iff.mpr (hs t)
  have hupper : sInf (range (proximalObjective (Fexp e) 2 1 u)) ≤
      ((potential e z + ‖u-z‖ ^ 2 / 2 : ℝ) : EReal) := by
    simpa [proximalObjective, power_two, Fexp, ← EReal.coe_add] using
      (sInf_le (s := range (proximalObjective (Fexp e) 2 1 u)) (mem_range_self z))
  have htop := ne_of_lt (hupper.trans_lt (EReal.coe_lt_top _))
  have hbot := ne_of_gt ((EReal.bot_lt_coe _).trans_le hlower)
  exact EReal.coe_le_coe_iff.mp (by rwa [EReal.coe_toReal htop hbot])

private theorem full_grad (e x z : H) (h : x-z=-(potential e z) • e) :
    fderiv ℝ (regularized (Fexp e) 2 1) x = innerSL ℝ (x-z) := by
  apply HasFDerivAt.fderiv
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have heq : regularized (Fexp e) 2 1 x = potential e z + ‖x-z‖ ^ 2 / 2 := by
    apply le_antisymm (bound_envelope e x z)
    simpa using (envelope_lower e x z x h)
  refine IsBigO.trans_isLittleO ?_ (isLittleO_norm_pow_id (E' := H) (n := 2) (by norm_num))
  apply IsBigO.of_norm_le
  intro u
  have hl := envelope_lower e x z (x+u) h
  have hu := bound_envelope e (x+u) z
  have h0 : ‖x+u-z‖ ^ 2 = ‖x-z‖ ^ 2 + 2*(inner ℝ (x-z) (u)) + ‖u‖^2 := by
    rw [show x+u-z = (x-z)+u by abel, norm_add_sq_real]
  rw [h0] at hu
  rw [← heq] at hl
  simp only [add_sub_cancel_left] at hl
  simp only [Real.norm_eq_abs, innerSL_apply_apply]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg ‖u‖]

private theorem scalar_exists (b : ℝ) : ∃ a : ℝ, a - b = Real.exp (-a) := by
  let c := b + Real.exp (-b)
  have hbc : b ≤ c := le_add_of_nonneg_right (Real.exp_nonneg _)
  let f : ℝ → ℝ := fun a => a - b - Real.exp (-a)
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have hb : f b ≤ 0 := by dsimp [f]; linarith [Real.exp_pos (-b)]
  have hc : 0 ≤ f c := by
    have he : Real.exp (-c) ≤ Real.exp (-b) := Real.exp_le_exp.mpr (neg_le_neg hbc)
    dsimp [f, c] at *
    linarith
  obtain ⟨a, -, ha⟩ := intermediate_value_Icc hbc hf.continuousOn ⟨hb, hc⟩
  exact ⟨a, sub_eq_zero.mp ha⟩

private noncomputable def nextScalar (b : ℝ) : ℝ := Classical.choose (scalar_exists b)

private noncomputable def orbit : ℕ → ℝ
  | 0 => 0
  | n + 1 => nextScalar (orbit n)

private theorem orbit_eq (n : ℕ) : orbit (n+1) - orbit n = Real.exp (-orbit (n+1)) :=
  Classical.choose_spec (scalar_exists (orbit n))

private theorem orbit_no_limit (l : ℝ) : ¬ Tendsto orbit atTop (𝓝 l) := by
  intro h
  have ht : Tendsto (fun n => orbit (n+1)) atTop (𝓝 l) :=
    h.comp (tendsto_add_atTop_nat 1)
  have hd : Tendsto (fun n => orbit (n+1) - orbit n) atTop (𝓝 0) := by
    simpa using ht.sub h
  have he := (Real.continuous_exp.tendsto (-l)).comp ht.neg
  have he' : Tendsto (fun n => orbit (n+1) - orbit n) atTop (𝓝 (Real.exp (-l))) := by
    simpa [Function.comp_def, orbit_eq] using he
  exact (Real.exp_ne_zero _) (tendsto_nhds_unique he' hd)

private theorem actual_step (e : H) (he : ‖e‖ = 1) (b a : ℝ)
    (ha : a-b = Real.exp (-a)) :
    Step Fzero (Fexp e) 2 1 0 (b • e) (a • e) (-innerSL ℝ (a • e)) := by
  have hei : (inner ℝ (e) (e)) = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have ha' : potential e (a • e) = Real.exp (-a) := by
    simp [potential, real_inner_smul_right, he]
  have hrel : b • e - a • e = -(potential e (a • e)) • e := by
    rw [ha', ← sub_smul]
    congr 1
    linarith
  have hδ : 0 < a-b := ha ▸ Real.exp_pos _
  have hd : ‖a • e - b • e‖⁻¹ • (a • e - b • e) = e := by
    rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hδ, smul_smul,
      inv_mul_cancel₀ hδ.ne', one_smul]
  have hmove : b • e + (a-b) • e = a • e := by rw [← add_smul]; congr 1; ring
  refine ⟨?_, ?_, a • e, a • e, a-b, ?_⟩
  · rw [reference_grad, full_grad _ _ _ hrel, zero_add, ← map_sub]
    rw [sub_sub_cancel_left, map_neg]
  · rw [reference_grad]
    intro hj
    have hj' := congrArg (fun f : H →L[ℝ] ℝ => f e) hj
    simp only [neg_apply, innerSL_apply_apply, real_inner_smul_left, hei, mul_one] at hj'
    linarith
  · dsimp only
    rw [hd, hmove]
    refine ⟨reference_state _, ?_, hδ, ?_, rfl⟩
    · rw [duality_two, full_grad _ _ _ hrel, add_zero, one_smul]
    · simp [duality_two]

theorem violates_main (h : type_of% @OMA.S_arxiv_2003_05389.main) : False := by
  let H := lp (fun _ : ℕ => ℝ) 2
  let e : H := lp.single 2 0 1
  have he : ‖e‖ = 1 := by
    dsimp [e]
    rw [lp.norm_single (by norm_num)]
    norm_num
  have hInf : ¬ FiniteDimensional ℝ H := by
    intro hfin
    let _ : FiniteDimensional ℝ H := hfin
    have hon : Orthonormal ℝ (fun i : ℕ => (lp.single 2 i (1 : ℝ) : H)) := by
      rw [orthonormal_iff_ite]
      intro i j
      change inner ℝ (lp.single 2 i (1 : ℝ) : H) (lp.single 2 j (1 : ℝ) : H) = _
      rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
      by_cases hij : i = j <;> simp [hij]
    let _ : Finite ℕ := hon.linearIndependent.finite
    exact _root_.not_finite ℕ
  obtain ⟨z, z', hz, -, -, -⟩ := h H hInf 2 2 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) power_convex_hilbert power_convex_dual
    Fzero (Fexp e) closed_Fzero (closed_Fexp e)
    (fun v => by rw [Fzero_ground]; simp [← EReal.coe_zero])
    0 (fun n => orbit n • e) (fun n => -innerSL ℝ (orbit (n+1) • e))
    (fun n => Or.inl (actual_step e he _ _ (orbit_eq n)))
  have hh := ((innerSL ℝ e).continuous.tendsto z).comp hz
  apply orbit_no_limit ((innerSL ℝ e) z)
  simpa [Function.comp_def, innerSL_apply_apply, real_inner_smul_right, he] using hh

end KohnShamCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2003_05389.main) :=
  KohnShamCounterexample.violates_main
