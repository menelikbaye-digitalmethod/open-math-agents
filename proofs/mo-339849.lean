import OMAStatements.S_mo_339849
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
Proof of `OMA.S_mo_339849.main` (MathOverflow 339849 — Run-away Volterra operator).

Take the constant kernel `k(s, t) = 1`, giving the classical Volterra operator
  `(A f)(t) = ∫₀ᵗ f(s) ds` on `C([0, 1], ℝ)`.
1. `A` is injective by the Fundamental Theorem of Calculus (if `A f = A g`, then `f = g` on
   `(0, 1)`, hence on `[0, 1]` by continuity).
2. By induction on `n`, `|(A^[n] f)(t)| ≤ ‖f‖ * t^n / n!` for all `t ∈ [0, 1]`, whence
   `‖A^[n] f‖ ≤ ‖f‖ / n!`.
3. For any finite Borel measure `μ` with `μ {0} = 0`, the open annuli
   `B m = {f | 1 / (m + 1) < ‖f‖ ∧ ‖f‖ < m + 1}` have decreasing complements whose intersection is
   `{0}`, so `μ (B m)ᶜ → μ {0} = 0`. Pick `m` with `μ (B m)ᶜ < ε`, and set `n = (m + 1)^2 + 1`.
   Then for `f ∈ B m`, `‖A^[n] f‖ ≤ ‖f‖ / n! < (m + 1) / (m + 1)^2 = 1 / (m + 1)`, so
   `B m ∩ A^[n] '' B m = ∅`.
-/

namespace OMA.P_mo_339849

open OMA.S_mo_339849 MeasureTheory Filter
open scoped Topology

private def constOneKernel : C(UnitInterval × UnitInterval, ℝ) :=
  ContinuousMap.const (UnitInterval × UnitInterval) (1 : ℝ)

private lemma volterraOne_apply (f : C(UnitInterval, ℝ)) (t : UnitInterval) :
    volterraOp constOneKernel f t =
      ∫ s in (0 : ℝ)..t.1, f (Set.projIcc 0 1 zero_le_one s) := by
  simp [volterraOp, constOneKernel]

private lemma volterraOne_injective : Function.Injective (volterraOp constOneKernel) := by
  intro f g hfg
  let h : ℝ → ℝ := fun s => f (Set.projIcc 0 1 zero_le_one s) - g (Set.projIcc 0 1 zero_le_one s)
  have hh_cont : Continuous h :=
    (f.continuous.comp continuous_projIcc).sub (g.continuous.comp continuous_projIcc)
  let F : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, h s
  have hF_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1, F x = 0 := by
    intro x hx
    have hpt : volterraOp constOneKernel f ⟨x, hx⟩ = volterraOp constOneKernel g ⟨x, hx⟩ :=
      congrArg (fun φ : C(UnitInterval, ℝ) => φ ⟨x, hx⟩) hfg
    rw [volterraOne_apply, volterraOne_apply] at hpt
    have hf_int : IntervalIntegrable (fun s => f (Set.projIcc 0 1 zero_le_one s)) volume 0 x :=
      (f.continuous.comp continuous_projIcc).intervalIntegrable 0 x
    have hg_int : IntervalIntegrable (fun s => g (Set.projIcc 0 1 zero_le_one s)) volume 0 x :=
      (g.continuous.comp continuous_projIcc).intervalIntegrable 0 x
    dsimp [F, h]
    rw [intervalIntegral.integral_sub hf_int hg_int, hpt, sub_self]
  have hfg_Ioo : ∀ (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1),
      f ⟨x, ⟨le_of_lt hx0, le_of_lt hx1⟩⟩ =
      g ⟨x, ⟨le_of_lt hx0, le_of_lt hx1⟩⟩ := by
    intro x hx0 hx1
    have hderiv1 : HasDerivAt F (h x) x :=
      intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 x)
        (hh_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hh_cont.continuousAt
    have hev : F =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩] with y hy
      exact hF_zero y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hderiv2 : HasDerivAt F 0 x := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    have hh0 : h x = 0 := hderiv1.unique hderiv2
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one x = ⟨x, ⟨le_of_lt hx0, le_of_lt hx1⟩⟩ :=
      Set.projIcc_of_mem zero_le_one ⟨le_of_lt hx0, le_of_lt hx1⟩
    dsimp [h] at hh0
    rw [hproj] at hh0
    linarith
  ext t
  let u : ℕ → UnitInterval := fun n =>
    ⟨(1 - 1 / ((n : ℝ) + 2)) * t.1 + (1 / ((n : ℝ) + 2)) * (1 / 2), by
      have ht0 : 0 ≤ t.1 := t.2.1
      have ht1 : t.1 ≤ 1 := t.2.2
      have hc0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hc1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      constructor <;> nlinarith⟩
  have hu_mem : ∀ n : ℕ, 0 < (u n).1 ∧ (u n).1 < 1 := by
    intro n
    have ht0 : 0 ≤ t.1 := t.2.1
    have ht1 : t.1 ≤ 1 := t.2.2
    have hc0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hc1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    dsimp [u]
    constructor <;> nlinarith
  have hu_eq : ∀ n : ℕ, f (u n) = g (u n) := by
    intro n
    have hm := hu_mem n
    exact hfg_Ioo (u n).1 hm.1 hm.2
  have hc_tendsto : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
  have hu_val_tendsto : Tendsto (fun n : ℕ => (u n).1) atTop (𝓝 t.1) := by
    have hlim : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * t.1 +
        (1 / ((n : ℝ) + 2)) * (1 / 2)) atTop (𝓝 ((1 - 0) * t.1 + 0 * (1 / 2))) :=
      ((tendsto_const_nhds.sub hc_tendsto).mul tendsto_const_nhds).add
        (hc_tendsto.mul tendsto_const_nhds)
    simpa [u] using hlim
  have hu_tendsto : Tendsto u atTop (𝓝 t) :=
    tendsto_subtype_rng.2 hu_val_tendsto
  have hf_lim : Tendsto (fun n => f (u n)) atTop (𝓝 (f t)) :=
    (f.continuous.tendsto t).comp hu_tendsto
  have hg_lim : Tendsto (fun n => g (u n)) atTop (𝓝 (g t)) :=
    (g.continuous.tendsto t).comp hu_tendsto
  have hf_lim' : Tendsto (fun n => f (u n)) atTop (𝓝 (g t)) := by
    simpa [hu_eq] using hg_lim
  exact tendsto_nhds_unique hf_lim hf_lim'

private lemma volterraOne_iter_pointwise_bound (f : C(UnitInterval, ℝ)) :
    ∀ (n : ℕ) (t : UnitInterval),
      |((volterraOp constOneKernel)^[n] f) t| ≤ ‖f‖ * t.1 ^ n / (n.factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro t
    simp only [Function.iterate_zero_apply, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      div_one]
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f t
  | succ n ih =>
    intro t
    rw [Function.iterate_succ_apply', volterraOne_apply]
    have ht0 : 0 ≤ t.1 := t.2.1
    have ht1 : t.1 ≤ 1 := t.2.2
    have hcont : Continuous (fun s : ℝ =>
        ((volterraOp constOneKernel)^[n] f) (Set.projIcc 0 1 zero_le_one s)) :=
      ((volterraOp constOneKernel)^[n] f).continuous.comp continuous_projIcc
    have habs : |∫ s in (0 : ℝ)..t.1,
        ((volterraOp constOneKernel)^[n] f) (Set.projIcc 0 1 zero_le_one s)| ≤
        ∫ s in (0 : ℝ)..t.1,
          |((volterraOp constOneKernel)^[n] f) (Set.projIcc 0 1 zero_le_one s)| :=
      intervalIntegral.abs_integral_le_integral_abs ht0
    have hmono : ∫ s in (0 : ℝ)..t.1,
        |((volterraOp constOneKernel)^[n] f) (Set.projIcc 0 1 zero_le_one s)| ≤
        ∫ s in (0 : ℝ)..t.1, ‖f‖ * s ^ n / (n.factorial : ℝ) := by
      refine intervalIntegral.integral_mono_on ht0 (hcont.abs.intervalIntegrable 0 t.1) ?_ ?_
      · exact ((continuous_const.mul (continuous_pow n)).div_const _).intervalIntegrable 0 t.1
      · intro s hs
        have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 ht1⟩
        have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one s = ⟨s, hs01⟩ :=
          Set.projIcc_of_mem zero_le_one hs01
        rw [hproj]
        exact ih ⟨s, hs01⟩
    have hcalc : ∫ s in (0 : ℝ)..t.1, ‖f‖ * s ^ n / (n.factorial : ℝ) =
        ‖f‖ * t.1 ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      have hrewrite : (fun s : ℝ => ‖f‖ * s ^ n / (n.factorial : ℝ)) =
          fun s : ℝ => (‖f‖ / (n.factorial : ℝ)) * s ^ n := by
        funext s; ring
      rw [hrewrite, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
        sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    linarith

private lemma volterraOne_iter_norm_bound (f : C(UnitInterval, ℝ)) (n : ℕ) :
    ‖(volterraOp constOneKernel)^[n] f‖ ≤ ‖f‖ / (n.factorial : ℝ) := by
  have hnonneg : 0 ≤ ‖f‖ / (n.factorial : ℝ) := by positivity
  rw [ContinuousMap.norm_le _ hnonneg]
  intro t
  have h1 := volterraOne_iter_pointwise_bound f n t
  have htpow : t.1 ^ n ≤ 1 := pow_le_one₀ t.2.1 t.2.2
  have h2 : ‖f‖ * t.1 ^ n / (n.factorial : ℝ) ≤ ‖f‖ * 1 / (n.factorial : ℝ) := by
    gcongr
  simpa [Real.norm_eq_abs] using le_trans h1 h2

end OMA.P_mo_339849

open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_339849.main := by
  open OMA.S_mo_339849 OMA.P_mo_339849 MeasureTheory Filter in
  let : MeasurableSpace C(UnitInterval, ℝ) := borel C(UnitInterval, ℝ)
  have : BorelSpace C(UnitInterval, ℝ) := ⟨rfl⟩
  intro μ hfin hμ0
  refine ⟨constOneKernel, volterraOne_injective, ?_⟩
  intro ε hε
  let B : ℕ → Set C(UnitInterval, ℝ) := fun m =>
    {f | 1 / ((m : ℝ) + 1) < ‖f‖ ∧ ‖f‖ < (m : ℝ) + 1}
  have hB_open : ∀ m : ℕ, IsOpen (B m) := by
    intro m
    exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hB_meas : ∀ m : ℕ, MeasurableSet (B m) := fun m => (hB_open m).measurableSet
  have hBc_anti : Antitone (fun m => (B m)ᶜ) := by
    intro m₁ m₂ hle f hf hmem
    apply hf
    have hcast : ((m₁ : ℝ) + 1) ≤ ((m₂ : ℝ) + 1) := by exact_mod_cast Nat.add_le_add_right hle 1
    have hpos1 : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
    have hinv : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le hpos1 hcast
    exact ⟨lt_of_le_of_lt hinv hmem.1, lt_of_lt_of_le hmem.2 hcast⟩
  have hInter : (⋂ m : ℕ, (B m)ᶜ) = {0} := by
    ext f
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro hf
      by_contra hne
      have hpos : 0 < ‖f‖ := norm_pos_iff.2 hne
      obtain ⟨m, hm⟩ := exists_nat_gt (max (‖f‖⁻¹) ‖f‖)
      have hm1 : ‖f‖⁻¹ < (m : ℝ) + 1 := lt_of_le_of_lt (le_max_left _ _) (lt_trans hm (by linarith))
      have hm2 : ‖f‖ < (m : ℝ) + 1 := lt_of_le_of_lt (le_max_right _ _) (lt_trans hm (by linarith))
      have hlow : 1 / ((m : ℝ) + 1) < ‖f‖ := by
        rw [div_lt_iff₀ (by positivity)]
        have hmul := mul_lt_mul_of_pos_left hm1 hpos
        rw [mul_inv_cancel₀ (ne_of_gt hpos)] at hmul
        linarith
      exact hf m ⟨hlow, hm2⟩
    · rintro rfl m hmem
      have h1 := hmem.1
      rw [norm_zero] at h1
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  have hLim : Tendsto (fun m : ℕ => μ (B m)ᶜ) atTop (𝓝 (μ (⋂ m : ℕ, (B m)ᶜ))) :=
    MeasureTheory.tendsto_measure_iInter_atTop (fun m => (hB_meas m).compl.nullMeasurableSet)
      hBc_anti ⟨0, measure_ne_top μ _⟩
  rw [hInter, hμ0] at hLim
  have hofReal_pos : (0 : ENNReal) < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  have hev : ∀ᶠ m in atTop, μ (B m)ᶜ < ENNReal.ofReal ε :=
    hLim.eventually (gt_mem_nhds hofReal_pos)
  obtain ⟨m, hm⟩ := hev.exists
  refine ⟨B m, hB_meas m, ⟨(m + 1) ^ 2 + 1, by omega, ?_⟩, hm⟩
  rw [Set.disjoint_left]
  intro g hg hImg
  rcases hImg with ⟨f, hf, rfl⟩
  have hbound := volterraOne_iter_norm_bound f ((m + 1) ^ 2 + 1)
  have hfac_nat : (m + 1) ^ 2 ≤ ((m + 1) ^ 2 + 1).factorial :=
    le_trans (Nat.le_succ _) (Nat.self_le_factorial _)
  have hfac : ((m : ℝ) + 1) ^ 2 ≤ (((m + 1) ^ 2 + 1).factorial : ℝ) := by
    exact_mod_cast hfac_nat
  have hpos_m : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpos_m2 : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
  have h1 : ‖f‖ / (((m + 1) ^ 2 + 1).factorial : ℝ) ≤ ‖f‖ / ((m : ℝ) + 1) ^ 2 := by
    gcongr
  have h2 : ‖f‖ / ((m : ℝ) + 1) ^ 2 < ((m : ℝ) + 1) / ((m : ℝ) + 1) ^ 2 := by
    exact div_lt_div_of_pos_right hf.2 hpos_m2
  have h3 : ((m : ℝ) + 1) / ((m : ℝ) + 1) ^ 2 = 1 / ((m : ℝ) + 1) := by
    field_simp
  have hgt : 1 / ((m : ℝ) + 1) < ‖(volterraOp constOneKernel)^[(m + 1) ^ 2 + 1] f‖ := hg.1
  linarith
