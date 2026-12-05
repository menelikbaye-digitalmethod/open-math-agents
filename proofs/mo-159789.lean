import OMAStatements.S_mo_159789
import Mathlib
open MeasureTheory ProbabilityTheory Filter OMA.S_mo_159789
open scoped ENNReal Topology
private noncomputable def loss (h : Plane) (x : Plane) := ‖x-h‖^2
private theorem sc (h : Plane) : StrictConvexOn ℝ Set.univ (loss h) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have he : a • x + b • y - h = a • (x-h) + b • (y-h) := by
    rw [smul_sub, smul_sub]
    have hh : a • h + b • h = h := by rw [← add_smul, hab, one_smul]
    linear_combination (norm := abel) hh
  simp only [loss, he, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  have hp : 0 < ‖(x-h)-(y-h)‖^2 := by apply sq_pos_of_pos; apply norm_pos_iff.mpr; simpa [sub_ne_zero] using hxy
  rw [norm_sub_sq_real] at hp
  nlinarith [mul_pos (mul_pos ha hb) hp, congrArg (fun t : ℝ => t * a * ‖x-h‖^2) hab, congrArg (fun t : ℝ => t * b * ‖y-h‖^2) hab]
private theorem lower {k : ℕ} (s : Rule k) (h : Plane) (r : ℝ) (H : ∀ t : ℝ, 0 < t → risk s (fun x => t * loss h x) h ≤ ENNReal.ofReal r) : (∫⁻ y, ENNReal.ofReal (dist (s.guess y) h) ∂base k) ≤ ENNReal.ofReal r := by
  let t := fun n : ℕ => 1 / ((n:ℝ)+1)
  let F := fun (n : ℕ) (y : Fin k → ℝ) => ENNReal.ofReal (weight s (fun x => t n * loss h x) y * dist (s.guess y) h)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl (y : Fin k → ℝ) : Tendsto (fun n => F n y) atTop (𝓝 (ENNReal.ofReal (dist (s.guess y) h))) := by
    have hc : Continuous (fun u : ℝ => ENNReal.ofReal (weight s (fun x => u * loss h x) y * dist (s.guess y) h)) := by apply ENNReal.continuous_ofReal.comp; unfold weight; fun_prop
    simpa [F, weight, Function.comp_def] using (hc.continuousAt.tendsto.comp ht)
  have hm (n : ℕ) : Measurable (F n) := by
    have q := s.mq
    have m := s.mg
    unfold F weight loss
    fun_prop
  calc
    _ = ∫⁻ y, liminf (fun n => F n y) atTop ∂base k := by congr 1; ext y; exact (hl y).liminf_eq.symm
    _ ≤ _ := lintegral_liminf_le hm
    _ ≤ _ := liminf_le_of_frequently_le (Frequently.of_forall fun n => H (t n) (by dsimp [t]; positivity))
theorem OMA.solution : type_of% @OMA.S_mo_159789.main := by
  intro k hk c a b R hR ha hb hab
  constructor
  · exact ⟨⟨fun _ _ => c, fun _ => measurable_const, fun _ => c, measurable_const⟩, fun h hh _ => hh⟩
  intro s r hr hrR
  by_contra! H
  have bound (h : Plane) (hh : dist c h ≤ R) : (∫⁻ y, ENNReal.ofReal (dist (s.guess y) h) ∂base (k-1)) ≤ ENNReal.ofReal r := by
    apply lower
    intro t ht
    apply H _ h _ _ _ hh
    · refine ⟨convex_univ, ?_⟩
      intro x hx y hy hxy u v hu hv huv
      have hh' := mul_lt_mul_of_pos_left ((sc h).2 hx hy hxy hu hv huv) ht
      simp only [smul_eq_mul] at hh' ⊢
      linarith
    · unfold loss; fun_prop
    · intro x _; simp [loss]; positivity
  haveI : IsProbabilityMeasure (base (k-1)) := by unfold base; infer_instance
  have he : ENNReal.ofReal (dist a b) ≤ ENNReal.ofReal r + ENNReal.ofReal r := calc
    _ = (∫⁻ _ : Fin (k-1) → ℝ, ENNReal.ofReal (dist a b) ∂base (k-1)) := by simp
    _ ≤ ∫⁻ y, ENNReal.ofReal (dist (s.guess y) a) + ENNReal.ofReal (dist (s.guess y) b) ∂base (k-1) := by
      apply lintegral_mono; intro y; dsimp only; rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg]; apply ENNReal.ofReal_le_ofReal; simpa [dist_comm a] using dist_triangle a (s.guess y) b
    _ ≤ _ := by rw [lintegral_add_left (by have := s.mg; fun_prop)]; exact add_le_add (bound a ha) (bound b hb)
  rw [hab, ← ENNReal.ofReal_add hr hr] at he
  have := (ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ r+r)).mp he
  linarith
