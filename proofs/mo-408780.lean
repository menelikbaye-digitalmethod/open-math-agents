import OMAStatements.S_mo_408780
import Mathlib
open OMA.S_mo_408780 MeasureTheory Set Filter Topology
private abbrev E := Ioo (0:ℝ) 1
private def p (n : ℕ) : Pair := (fun x => x^(n+1), fun x => ((n+1:ℕ):ℝ)*x^n)
private theorem dp (n : ℕ) (x : ℝ) : HasDerivAt (p n).1 ((p n).2 x) x := by simpa [p] using hasDerivAt_pow (n+1) x
private theorem pc (n : ℕ) : Continuous (p n).1 ∧ Continuous (p n).2 := by dsimp [p]; constructor <;> fun_prop
private theorem inte {f : ℝ → ℝ} (h : Continuous f) : IntegrableOn f E := (h.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
private theorem ps (n : ℕ) : Sob E (p n) := by
  refine ⟨inte (pc n).1, inte (pc n).2, ?_⟩
  intro f hf _ hs
  have hd := hf.continuous_deriv (by simp)
  have H := intervalIntegral.integral_deriv_mul_eq_sub (a:=0) (b:=1) (fun x _ => dp n x) (fun x _ => (hf.differentiable (by simp) x).hasDerivAt) ((pc n).2.intervalIntegrable ..) (hd.intervalIntegrable ..)
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at H
  have hh := integral_add (inte ((pc n).2.mul hf.continuous)) (inte ((pc n).1.mul hd))
  simp only [Pi.mul_apply] at hh
  rw [hh] at H
  have h0 : f 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl _ (hs h).1))
  have h1 : f 1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl _ (hs h).2))
  rw [h0,h1] at H
  linarith
private theorem mass (n : ℕ) {r : ℝ} (hr : r ≤ 1) : (∫ x in Ioo r 1, (p n).2 x) = 1-r^(n+1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dp n x) ((pc n).2.intervalIntegrable ..)]
  simp [p]
private theorem small (n : ℕ) : size E (p n) < 3 := by
  have hn : ∫ x in E, |(p n).2 x| = ∫ x in E, (p n).2 x := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    apply abs_of_nonneg
    dsimp [p]; positivity [hx.1]
  have h : (∫ x in E, |(p n).1 x|) ≤ ∫ _ in E, (1:ℝ) := by
    apply setIntegral_mono_on (inte (pc n).1.abs) (inte continuous_const) measurableSet_Ioo
    intro x hx
    dsimp [p]; rw [abs_of_nonneg (pow_nonneg hx.1.le _)]
    exact pow_le_one₀ hx.1.le hx.2.le
  simp [E] at h
  unfold size
  rw [hn,mass n (by norm_num)]
  simp at *
  linarith
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408780.main) := by
  rintro ⟨F,hF⟩
  obtain ⟨k,hk,c,hc,hcov⟩ := hF 1 3 (1/4) (by norm_num) (by norm_num) (by norm_num) E isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one) (Metric.isBounded_Ioo ..) (by
    intro x hx y hy
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])
  have key (i : Fin k) : ∀ᶠ r in 𝓝[<] (1:ℝ), (∫ x in Ioo r 1, |(c i).2 x|) < 1/4 := by
    have hi' : IntegrableOn (fun x => |(c i).2 x|) (uIcc 1 0) := by rw [uIcc_of_ge (show (0:ℝ) ≤ 1 by norm_num),integrableOn_Icc_iff_integrableOn_Ioo]; exact (hc i).2.1.abs
    have hh := intervalIntegral.continuousOn_primitive_interval hi'
    have H := hh 1 (left_mem_uIcc : (1:ℝ) ∈ uIcc 1 0)
    have hs : ∀ᶠ r in 𝓝[<] (1:ℝ), r ∈ uIcc 1 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with r hr hr0
      rw [uIcc_of_ge (by norm_num)]; exact ⟨hr0.le,le_of_lt hr⟩
    have H' := H.tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hs))
    simp only [intervalIntegral.integral_same] at H'
    filter_upwards [H'.eventually (lt_mem_nhds (show -(1/4:ℝ)<0 by norm_num)), self_mem_nhdsWithin] with r hr hr1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_of_lt hr1), intervalIntegral.integral_symm]; linarith
  have hp : ∀ᶠ r in 𝓝[<] (1:ℝ), 0 < r := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))
  have hl : ∀ᶠ r in 𝓝[<] (1:ℝ), r < 1 := self_mem_nhdsWithin
  obtain ⟨r,hr,hr0,hr1⟩ := ((Filter.eventually_all.mpr key).and (hp.and hl)).exists
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))).exists
  have hn' : r^(n+1) < 1/2 := by rw [pow_succ]; exact lt_of_le_of_lt (mul_le_of_le_one_right (pow_nonneg hr0.le _) hr1.le) hn
  obtain ⟨i,hi⟩ := hcov (p n) (ps n) (small n)
  have sub : Ioo r 1 ⊆ E := Ioo_subset_Ioo hr0.le le_rfl
  let d := fun x => |(p n).2 x - (c i).2 x|
  have hd : IntegrableOn d E := ((ps n).2.1.sub (hc i).2.1).abs
  have hle : (∫ x in Ioo r 1, (p n).2 x) ≤ (∫ x in Ioo r 1, d x + |(c i).2 x|) := by
    apply setIntegral_mono_on ((ps n).2.1.mono_set sub) ((hd.add (hc i).2.1.abs).mono_set sub) measurableSet_Ioo
    intro x _; change (p n).2 x ≤ |(p n).2 x - (c i).2 x| + |(c i).2 x|; linarith [le_abs_self ((p n).2 x - (c i).2 x),le_abs_self ((c i).2 x)]
  rw [mass n hr1.le, integral_add (hd.mono_set sub) (IntegrableOn.mono_set (f:=fun x => |(c i).2 x|) (hc i).2.1.abs sub)] at hle
  have H := setIntegral_mono_set hd (ae_of_all _ (fun x => abs_nonneg ((p n).2 x - (c i).2 x))) (show Ioo r 1 ≤ᵐ[volume] E from ae_of_all _ (fun _ hx => sub hx))
  change (∫ x in E, |(p n).1 x - (c i).1 x|) + (∫ x in E, d x) < 1/4 at hi
  have hpos : 0 ≤ ∫ x in E, |(p n).1 x - (c i).1 x| := integral_nonneg (fun x => abs_nonneg _)
  linarith [hr i]
