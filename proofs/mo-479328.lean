import OMAStatements.S_mo_479328
import Mathlib
open MeasureTheory Set Filter OMA.S_mo_479328
private lemma contEnergy (u : ℝ → ℝ → ℝ) (hu : Continuous (Function.uncurry u)) : Continuous (fun t => avg (fun x => u t x ^ 2)) := by
  unfold avg
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) (s := fun _ : ℝ => 1) (f := fun t x => u t x ^ 2) _ continuous_const
  change Continuous (fun p : ℝ × ℝ => (Function.uncurry u p)^2)
  fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_479328.main := by
  intro Ω _ P _ W hw
  by_contra! h
  have hh := (ae_all_iff.mpr h).and hw
  obtain ⟨ω, hall, hc⟩ := hh.exists
  obtain ⟨b, hb⟩ := isCompact_Icc.bddAbove_image hc
  obtain ⟨n, hn⟩ := exists_nat_gt (b + 2)
  obtain ⟨u, hu, _, _, heq⟩ := hall n
  let E := fun t => avg (fun x => u t x ^ 2)
  have hE : Continuous E := contEnergy u hu
  let F := fun t : ℝ => 2 + ∫ s in (0:ℝ)..t, E s
  have dF (t : ℝ) : HasDerivAt F (E t) t := by
    simpa [F] using (intervalIntegral.integral_hasDerivAt_right (hE.intervalIntegrable 0 t) (hE.stronglyMeasurableAtFilter _ _) hE.continuousAt).const_add 2
  have pos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < F t := by
    have : 0 ≤ ∫ s in (0:ℝ)..t, E s := intervalIntegral.integral_nonneg ht.1 (fun s _ => intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _))
    dsimp [F]; linarith
  have bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : F t ^ 2 ≤ E t := by
    have eqn := heq t ht (fun _ => 1) contDiff_const (fun _ => rfl)
    simp [avg] at eqn
    have bw : W ω t (fun _ => 1) ≤ b := hb (mem_image_of_mem _ ht)
    let m := avg (u t)
    have hm : m ≤ -F t := by dsimp [m,F,E,avg]; linarith
    have cu : Continuous (u t) := hu.comp (continuous_const.prodMk continuous_id)
    have v := intervalIntegral.integral_nonneg (μ := volume) (a:= (0:ℝ)) (b:=1) (f:= fun x => (u t x - m)^2) (by norm_num) (fun x _ => sq_nonneg _)
    simp_rw [show ∀ x, (u t x - m)^2 = u t x ^ 2 - (2*m)*u t x + m^2 by intro x; ring] at v
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul] at v <;> try first | apply Continuous.intervalIntegrable; fun_prop
    have vm : 0 ≤ E t - (2*m)*m + m^2 := by simpa [E,m,avg] using v
    nlinarith [mul_nonneg (show 0 ≤ -m - F t by linarith) (show 0 ≤ -m + F t by linarith [pos t ht])]
  let G := fun t => (F t)⁻¹ + t
  have dg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt G (-(E t) / F t ^ 2 + 1) t := by
    exact ((dF t).inv (pos t ht).ne').add (hasDerivAt_id t)
  have mono : AntitoneOn G (Icc 0 1) := antitoneOn_of_deriv_nonpos (convex_Icc ..) (fun t ht => (dg t ht).continuousAt.continuousWithinAt) (by intro t ht; exact (dg t (interior_subset ht)).differentiableAt.differentiableWithinAt) (by
    intro t ht
    have hh := interior_subset ht
    rw [(dg t hh).deriv, neg_div]
    have hdiv : 1 ≤ E t / F t ^ 2 := (le_div_iff₀ (sq_pos_of_pos (pos t hh))).2 (by simpa using bound t hh)
    linarith)
  have endp := mono (a:=0) (b:=1) (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
  have hp := inv_pos.mpr (pos 1 (by constructor <;> norm_num))
  change (F 1)⁻¹ + 1 ≤ (F 0)⁻¹ + 0 at endp
  have hz : F 0 = 2 := by simp [F]
  rw [hz] at endp
  linarith
