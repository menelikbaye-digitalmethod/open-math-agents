import OMAStatements.S_mo_48724

-- Problem: Convergence of centered finite differences for a nonlinear boundary-value ODE
-- (MathOverflow 48724)
-- Upstream: statements/mo-48724.lean (declaration OMA.S_mo_48724.main)
-- Counterexample: f(y, x) = -π² y + 3 y / (1 + y²), a = b = 0, y ≡ 0.

namespace OMA.P48724

open OMA.S_mo_48724 Filter Set Topology

noncomputable def fC (y _x : ℝ) : ℝ :=
  -(Real.pi ^ 2) * y + 3 * y / (1 + y ^ 2)

lemma fC_zero (x : ℝ) : fC 0 x = 0 := by
  simp [fC]

lemma fC_neg (y x : ℝ) : fC (-y) x = -fC y x := by
  simp [fC]
  ring

/-! ### Step 1: Global Lipschitz continuity -/

lemma fC_lipschitz :
    ∃ L : NNReal, LipschitzOnWith L (fun p : ℝ × ℝ => fC p.1 p.2)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
  refine ⟨(14 : NNReal), ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro p _ q _
  have hpi : Real.pi ^ 2 < 10 := by
    have h1 : Real.pi < 3.15 := Real.pi_lt_d2
    have h2 : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hd1 : (0 : ℝ) < 1 + p.1 ^ 2 := by positivity
  have hd2 : (0 : ℝ) < 1 + q.1 ^ 2 := by positivity
  have hfrac : 3 * p.1 / (1 + p.1 ^ 2) - 3 * q.1 / (1 + q.1 ^ 2) =
      3 * (p.1 - q.1) * (1 - p.1 * q.1) / ((1 + p.1 ^ 2) * (1 + q.1 ^ 2)) := by
    field_simp
    ring
  have habs_num : |1 - p.1 * q.1| ≤ (1 + p.1 ^ 2) * (1 + q.1 ^ 2) := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.1 * q.1)]
    · nlinarith [sq_nonneg (p.1 + q.1), sq_nonneg (p.1 * q.1)]
  have hfrac_le : |3 * p.1 / (1 + p.1 ^ 2) - 3 * q.1 / (1 + q.1 ^ 2)| ≤ 3 * |p.1 - q.1| := by
    rw [hfrac, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (mul_pos hd1 hd2)]
    rw [div_le_iff₀ (mul_pos hd1 hd2)]
    nlinarith [abs_nonneg (p.1 - q.1)]
  have hdiff : fC p.1 p.2 - fC q.1 q.2 =
      -(Real.pi ^ 2) * (p.1 - q.1) + (3 * p.1 / (1 + p.1 ^ 2) - 3 * q.1 / (1 + q.1 ^ 2)) := by
    simp only [fC]; ring
  have hdist_fst : |p.1 - q.1| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  rw [Real.dist_eq, hdiff]
  have htri := abs_add_le (-(Real.pi ^ 2) * (p.1 - q.1))
    (3 * p.1 / (1 + p.1 ^ 2) - 3 * q.1 / (1 + q.1 ^ 2))
  rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg Real.pi)] at htri
  change |-(Real.pi ^ 2) * (p.1 - q.1) + (3 * p.1 / (1 + p.1 ^ 2) - 3 * q.1 / (1 + q.1 ^ 2))| ≤
    (14 : ℝ) * dist p q
  nlinarith [abs_nonneg (p.1 - q.1)]

/-! ### Step 2: Uniqueness of the zero solution on `[0, 1]` -/

lemma zero_isSolution : IsSolution fC 0 0 (fun _ => 0) := by
  refine ⟨rfl, rfl, fun _ => 0, fun x _ => ?_⟩
  refine ⟨hasDerivWithinAt_const x (Icc 0 1) (0 : ℝ), ?_⟩
  rw [fC_zero]
  exact hasDerivWithinAt_const x (Icc 0 1) (0 : ℝ)

lemma isSolution_neg {z : ℝ → ℝ} (hz : IsSolution fC 0 0 z) :
    IsSolution fC 0 0 (fun x => -z x) := by
  rcases hz with ⟨hz0, hz1, v, hv⟩
  refine ⟨by simp [hz0], by simp [hz1], fun x => -v x, fun x hx => ?_⟩
  rcases hv x hx with ⟨h1, h2⟩
  refine ⟨h1.neg, ?_⟩
  rw [fC_neg]
  exact h2.neg

lemma solution_nonpos_on_Icc {z : ℝ → ℝ} (hz : IsSolution fC 0 0 z) :
    ∀ x ∈ Icc (0 : ℝ) 1, z x ≤ 0 := by
  rcases hz with ⟨hz0, hz1, v, hv⟩
  have hz_cont : ContinuousOn z (Icc 0 1) :=
    fun x hx => (hv x hx).1.continuousWithinAt
  intro x₀ hx₀
  by_contra hlt
  push Not at hlt
  -- Left zero crossing c
  let S₁ : Set ℝ := Icc 0 x₀ ∩ z ⁻¹' Iic 0
  have hS₁_ne : S₁.Nonempty := ⟨0, ⟨le_rfl, hx₀.1⟩, by simp [hz0]⟩
  have hS₁_bdd : BddAbove S₁ := ⟨x₀, fun x hx => hx.1.2⟩
  have hS₁_closed : IsClosed S₁ :=
    (hz_cont.mono (Icc_subset_Icc_right hx₀.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let c : ℝ := sSup S₁
  have hc_mem : c ∈ S₁ := hS₁_closed.csSup_mem hS₁_ne hS₁_bdd
  have hc_ge0 : 0 ≤ c := hc_mem.1.1
  have hc_le_x₀ : c ≤ x₀ := hc_mem.1.2
  have hzc_le : z c ≤ 0 := hc_mem.2
  have hc_lt_x₀ : c < x₀ := lt_of_le_of_ne hc_le_x₀ (fun heq => by rw [heq] at hzc_le; linarith)
  have hz_pos_left : ∀ x ∈ Ioc c x₀, 0 < z x := by
    intro x hx
    by_contra hle
    push Not at hle
    have hx_mem : x ∈ S₁ := ⟨⟨le_trans hc_ge0 (le_of_lt hx.1), hx.2⟩, hle⟩
    have := le_csSup hS₁_bdd hx_mem
    linarith [hx.1]
  -- Right zero crossing d
  let S₂ : Set ℝ := Icc x₀ 1 ∩ z ⁻¹' Iic 0
  have hS₂_ne : S₂.Nonempty := ⟨1, ⟨hx₀.2, le_rfl⟩, by simp [hz1]⟩
  have hS₂_bdd : BddBelow S₂ := ⟨x₀, fun x hx => hx.1.1⟩
  have hS₂_closed : IsClosed S₂ :=
    (hz_cont.mono (Icc_subset_Icc_left hx₀.1)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let d : ℝ := sInf S₂
  have hd_mem : d ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
  have hd_ge_x₀ : x₀ ≤ d := hd_mem.1.1
  have hd_le1 : d ≤ 1 := hd_mem.1.2
  have hzd_le : z d ≤ 0 := hd_mem.2
  have hx₀_lt_d : x₀ < d := lt_of_le_of_ne hd_ge_x₀ (fun heq => by rw [← heq] at hzd_le; linarith)
  have hz_pos_right : ∀ x ∈ Ico x₀ d, 0 < z x := by
    intro x hx
    by_contra hle
    push Not at hle
    have hx_mem : x ∈ S₂ := ⟨⟨hx.1, le_trans (le_of_lt hx.2) hd_le1⟩, hle⟩
    have := csInf_le hS₂_bdd hx_mem
    linarith [hx.2]
  have hcd : c < d := lt_trans hc_lt_x₀ hx₀_lt_d
  have hcd_sub : Icc c d ⊆ Icc 0 1 := Icc_subset_Icc hc_ge0 hd_le1
  have hz_pos_Ioo : ∀ x ∈ Ioo c d, 0 < z x := by
    intro x hx
    by_cases hle : x ≤ x₀
    · exact hz_pos_left x ⟨hx.1, hle⟩
    · exact hz_pos_right x ⟨le_of_not_ge hle, hx.2⟩
  have hne_c : (nhdsWithin c (Ioo c d)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (ne_of_lt hcd)]; exact ⟨le_rfl, le_of_lt hcd⟩)
  have hne_d : (nhdsWithin d (Ioo c d)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (ne_of_lt hcd)]; exact ⟨le_of_lt hcd, le_rfl⟩)
  -- z c = 0 and z d = 0
  have hzc_eq : z c = 0 := by
    apply le_antisymm hzc_le
    have htend : Tendsto z (nhdsWithin c (Ioo c d)) (nhds (z c)) :=
      (hz_cont c (hcd_sub ⟨le_rfl, le_of_lt hcd⟩)).mono_left
        (nhdsWithin_mono c (Ioo_subset_Icc_self.trans hcd_sub))
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun x hx => le_of_lt (hz_pos_Ioo x hx))
  have hzd_eq : z d = 0 := by
    apply le_antisymm hzd_le
    have htend : Tendsto z (nhdsWithin d (Ioo c d)) (nhds (z d)) :=
      (hz_cont d (hcd_sub ⟨le_of_lt hcd, le_rfl⟩)).mono_left
        (nhdsWithin_mono d (Ioo_subset_Icc_self.trans hcd_sub))
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun x hx => le_of_lt (hz_pos_Ioo x hx))
  -- v c ≥ 0 and v d ≤ 0
  have hvc_nonneg : 0 ≤ v c := by
    have hd_c : HasDerivWithinAt z (v c) (Ioo c d) c :=
      (hv c (hcd_sub ⟨le_rfl, le_of_lt hcd⟩)).1.mono (Ioo_subset_Icc_self.trans hcd_sub)
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd_c
    have hdiff_eq : Ioo c d \ {c} = Ioo c d := sdiff_eq_left.mpr (by simp)
    rw [hdiff_eq] at hd_c
    refine ge_of_tendsto hd_c (eventually_nhdsWithin_of_forall fun x hx => ?_)
    rw [slope_def_field, hzc_eq, sub_zero]
    exact div_nonneg (le_of_lt (hz_pos_Ioo x hx)) (sub_nonneg.mpr (le_of_lt hx.1))
  have hvd_nonpos : v d ≤ 0 := by
    have hd_d : HasDerivWithinAt z (v d) (Ioo c d) d :=
      (hv d (hcd_sub ⟨le_of_lt hcd, le_rfl⟩)).1.mono (Ioo_subset_Icc_self.trans hcd_sub)
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd_d
    have hdiff_eq : Ioo c d \ {d} = Ioo c d := sdiff_eq_left.mpr (by simp)
    rw [hdiff_eq] at hd_d
    refine le_of_tendsto hd_d (eventually_nhdsWithin_of_forall fun x hx => ?_)
    rw [slope_def_field, hzd_eq, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (le_of_lt (hz_pos_Ioo x hx)) (sub_nonpos.mpr (le_of_lt hx.2))
  -- Sturm-Picone Wronskian
  let W : ℝ → ℝ := fun x => v x * Real.sin (Real.pi * x) - Real.pi * z x * Real.cos (Real.pi * x)
  have hW_deriv : ∀ x ∈ Icc c d,
      HasDerivWithinAt W ((3 * z x / (1 + z x ^ 2)) * Real.sin (Real.pi * x)) (Icc c d) x := by
    intro x hx
    have hzx : HasDerivWithinAt z (v x) (Icc c d) x := (hv x (hcd_sub hx)).1.mono hcd_sub
    have hvx : HasDerivWithinAt v (fC (z x) x) (Icc c d) x := (hv x (hcd_sub hx)).2.mono hcd_sub
    have hmul : HasDerivWithinAt (fun t => Real.pi * t) Real.pi (Icc c d) x := by
      simpa using (hasDerivWithinAt_id x (Icc c d)).const_mul Real.pi
    have hsin : HasDerivWithinAt (fun t => Real.sin (Real.pi * t))
        (Real.cos (Real.pi * x) * Real.pi) (Icc c d) x :=
      (Real.hasDerivAt_sin (Real.pi * x)).comp_hasDerivWithinAt x hmul
    have hcos : HasDerivWithinAt (fun t => Real.cos (Real.pi * t))
        (-Real.sin (Real.pi * x) * Real.pi) (Icc c d) x :=
      (Real.hasDerivAt_cos (Real.pi * x)).comp_hasDerivWithinAt x hmul
    have hsub := (hvx.mul hsin).sub ((hzx.const_mul Real.pi).mul hcos)
    have heq : fC (z x) x * Real.sin (Real.pi * x) + v x * (Real.cos (Real.pi * x) * Real.pi) -
        (Real.pi * v x * Real.cos (Real.pi * x) +
          Real.pi * z x * (-Real.sin (Real.pi * x) * Real.pi)) =
        (3 * z x / (1 + z x ^ 2)) * Real.sin (Real.pi * x) := by
      simp only [fC]; ring
    rw [heq] at hsub
    exact hsub
  have hW_cont : ContinuousOn W (Icc c d) := fun x hx => (hW_deriv x hx).continuousWithinAt
  have hW_mono : StrictMonoOn W (Icc c d) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc c d) hW_cont (f' := fun x =>
      (3 * z x / (1 + z x ^ 2)) * Real.sin (Real.pi * x)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx ⊢
      exact (hW_deriv x (Ioo_subset_Icc_self hx)).mono Ioo_subset_Icc_self
    · intro x hx
      rw [interior_Icc] at hx
      have hzx_pos : 0 < z x := hz_pos_Ioo x hx
      have hsin_pos : 0 < Real.sin (Real.pi * x) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · exact mul_pos Real.pi_pos (lt_of_le_of_lt hc_ge0 hx.1)
        · have hx_lt1 : x < 1 := lt_of_lt_of_le hx.2 hd_le1
          nlinarith [Real.pi_pos]
      have hfrac_pos : 0 < 3 * z x / (1 + z x ^ 2) := by positivity
      exact mul_pos hfrac_pos hsin_pos
  have hW_lt : W c < W d :=
    hW_mono ⟨le_rfl, le_of_lt hcd⟩ ⟨le_of_lt hcd, le_rfl⟩ hcd
  have hWc_nonneg : 0 ≤ W c := by
    simp only [W, hzc_eq, mul_zero, zero_mul, sub_zero]
    apply mul_nonneg hvc_nonneg
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg (le_of_lt Real.pi_pos) hc_ge0
    · nlinarith [Real.pi_pos, hc_le_x₀, hx₀.2]
  have hWd_nonpos : W d ≤ 0 := by
    simp only [W, hzd_eq, mul_zero, zero_mul, sub_zero]
    apply mul_nonpos_of_nonpos_of_nonneg hvd_nonpos
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg (le_of_lt Real.pi_pos) (le_trans hx₀.1 hd_ge_x₀)
    · nlinarith [Real.pi_pos, hd_le1]
  linarith

lemma solution_unique (z : ℝ → ℝ) (hz : IsSolution fC 0 0 z) :
    Set.EqOn z (fun _ => 0) (Icc 0 1) := by
  intro x hx
  have h1 : z x ≤ 0 := solution_nonpos_on_Icc hz x hx
  have h2 : -z x ≤ 0 := solution_nonpos_on_Icc (isSolution_neg hz) x hx
  linarith

/-! ### Step 3: Elementary sine bounds and discrete shooting -/

lemma sin_ge_sub_cube (x : ℝ) (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  let g : ℝ → ℝ := fun t => Real.sin t - t + t ^ 3 / 6
  let g' : ℝ → ℝ := fun t => Real.cos t - 1 + t ^ 2 / 2
  have hg'_deriv : ∀ t, HasDerivAt g' (-Real.sin t + t) t := by
    intro t
    have h1 := (Real.hasDerivAt_cos t).sub (hasDerivAt_const t (1 : ℝ))
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have hpow := (hasDerivAt_pow 2 t).div_const 2
      have hval : ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t := by norm_num
      rwa [hval] at hpow
    have hadd := h1.add h2
    have hval : -Real.sin t - 0 + t = -Real.sin t + t := by ring
    rwa [hval] at hadd
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have h1 := (Real.hasDerivAt_sin t).sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
      have hpow := (hasDerivAt_pow 3 t).div_const 6
      have hval : ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6 = t ^ 2 / 2 := by norm_num; ring
      rwa [hval] at hpow
    exact h1.add h2
  have hg'_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g' t := by
    have hmono : MonotoneOn g' (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hg'_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hg'_deriv t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hg'_deriv t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      linarith [Real.sin_le ht0]
    intro t ht
    have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simpa [g'] using this
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hg_deriv t).deriv]
    exact hg'_nonneg t (interior_subset ht)
  have hgx := hg_mono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0)] at hgx
  linarith

lemma sin_pi_div_two_succ_gt (n : ℕ) (hn : 2 ≤ n) :
    (299 : ℝ) / (200 * (n + 1 : ℝ)) < Real.sin (Real.pi / (2 * (n + 1 : ℝ))) := by
  have hn1 : (3 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 1)
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  let x : ℝ := Real.pi / (2 * (n + 1 : ℝ))
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ 3.15 / 6 := by
    dsimp [x]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hcube : x - x ^ 3 / 6 ≤ Real.sin x := sin_ge_sub_cube x (le_of_lt hx_pos)
  have hx_gt : (3.14 : ℝ) / (2 * (n + 1 : ℝ)) < x := by
    dsimp [x]
    exact div_lt_div_of_pos_right hpi_gt (by positivity)
  have hfactor : (0.954 : ℝ) ≤ 1 - x ^ 2 / 6 := by nlinarith
  have h1 : x * 0.954 ≤ x - x ^ 3 / 6 := by nlinarith
  have h2 : (299 : ℝ) / (200 * (n + 1 : ℝ)) < (3.14 : ℝ) / (2 * (n + 1 : ℝ)) * 0.954 := by
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [show (3.14 : ℝ) / (2 * (n + 1 : ℝ)) * 0.954 = (3.14 * 0.954) / (2 * (n + 1 : ℝ)) by ring]
    rw [show (299 : ℝ) / (200 * (n + 1 : ℝ)) = (299 / 100 : ℝ) / (2 * (n + 1 : ℝ)) by
      field_simp; ring]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  nlinarith

lemma sin_pi_div_succ_gt_half (n : ℕ) (hn : 2 ≤ n) :
    Real.pi / (2 * (n + 1 : ℝ)) < Real.sin (Real.pi / (n + 1 : ℝ)) := by
  have hn1 : (3 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 1)
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  let y : ℝ := Real.pi / (n + 1 : ℝ)
  have hy_pos : 0 < y := by positivity
  have hy_le : y ≤ 1.05 := by
    dsimp [y]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hcube : y - y ^ 3 / 6 ≤ Real.sin y := sin_ge_sub_cube y (le_of_lt hy_pos)
  have hhalf : y / 2 < y - y ^ 3 / 6 := by
    have : y ^ 2 / 6 < 1 / 2 := by nlinarith
    nlinarith
  have heq : Real.pi / (2 * (n + 1 : ℝ)) = y / 2 := by dsimp [y]; field_simp
  linarith

/-! ### Discrete shooting sequence and linear recurrences -/

noncomputable def shoot (n : ℕ) (α : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => α
  | i + 2 =>
      let h : ℝ := 1 / (n + 1 : ℝ)
      2 * shoot n α (i + 1) - shoot n α i + h ^ 2 * fC (shoot n α (i + 1)) 0

lemma shoot_zero_eq (n : ℕ) : ∀ i, shoot n 0 i = 0
  | 0 => rfl
  | 1 => rfl
  | i + 2 => by
      simp only [shoot, shoot_zero_eq n (i + 1), shoot_zero_eq n i, fC_zero]
      ring

lemma shoot_continuous (n : ℕ) : ∀ i, Continuous (fun α => shoot n α i)
  | 0 => continuous_const
  | 1 => continuous_id
  | i + 2 => by
      have h1 := shoot_continuous n (i + 1)
      have h0 := shoot_continuous n i
      have hden : ∀ α : ℝ, 1 + (shoot n α (i + 1)) ^ 2 ≠ 0 := fun _ => by positivity
      have hfC : Continuous (fun α => fC (shoot n α (i + 1)) 0) := by
        unfold fC
        exact (continuous_const.mul h1).add ((continuous_const.mul h1).div
          (continuous_const.add (h1.pow 2)) hden)
      change Continuous (fun α =>
        2 * shoot n α (i + 1) - shoot n α i + (1 / (n + 1 : ℝ)) ^ 2 * fC (shoot n α (i + 1)) 0)
      exact ((continuous_const.mul h1).sub h0).add (continuous_const.mul hfC)

noncomputable def linRec (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | i + 2 => c * linRec c (i + 1) - linRec c i

lemma linRec_eq_sin_div (φ : ℝ) (hsin : Real.sin φ ≠ 0) :
    ∀ i, linRec (2 * Real.cos φ) i = Real.sin (i * φ) / Real.sin φ
  | 0 => by simp [linRec]
  | 1 => by simp [linRec, div_self hsin]
  | i + 2 => by
      rw [linRec, linRec_eq_sin_div φ hsin (i + 1), linRec_eq_sin_div φ hsin i]
      have htrig : Real.sin (((i + 2 : ℕ) : ℝ) * φ) + Real.sin ((i : ℝ) * φ) =
          2 * Real.cos φ * Real.sin (((i + 1 : ℕ) : ℝ) * φ) := by
        have h1 : (((i + 2 : ℕ) : ℝ) * φ) = (((i + 1 : ℕ) : ℝ) * φ) + φ := by push_cast; ring
        have h2 : ((i : ℝ) * φ) = (((i + 1 : ℕ) : ℝ) * φ) - φ := by push_cast; ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]
        ring
      rw [← mul_div_assoc, ← sub_div]
      congr 1
      linarith

lemma linRec_L_pos (n : ℕ) (hn : 2 ≤ n) :
    0 < linRec (2 - (1 / (n + 1 : ℝ)) ^ 2 * (Real.pi ^ 2 - 3)) (n + 1) := by
  have hn1 : (3 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 1)
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hrad_pos : 0 < Real.pi ^ 2 - 3 := by nlinarith
  let h : ℝ := 1 / (n + 1 : ℝ)
  let s : ℝ := h * Real.sqrt (Real.pi ^ 2 - 3) / 2
  have hsqrt_lt : Real.sqrt (Real.pi ^ 2 - 3) < 299 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  have hs_pos : 0 < s := by positivity
  have hs_lt_sin : s < Real.sin (Real.pi / (2 * (n + 1 : ℝ))) := by
    have h1 := sin_pi_div_two_succ_gt n hn
    have h2 : s < (299 : ℝ) / (200 * (n + 1 : ℝ)) := by
      dsimp [s, h]
      rw [show 1 / (n + 1 : ℝ) * Real.sqrt (Real.pi ^ 2 - 3) / 2 =
          Real.sqrt (Real.pi ^ 2 - 3) / (2 * (n + 1 : ℝ)) by field_simp]
      rw [show (299 : ℝ) / (200 * (n + 1 : ℝ)) = (299 / 100 : ℝ) / (2 * (n + 1 : ℝ)) by
        field_simp; ring]
      exact div_lt_div_of_pos_right hsqrt_lt (by positivity)
    linarith
  have hs_le1 : s ≤ 1 := le_trans (le_of_lt hs_lt_sin) (Real.sin_le_one _)
  let φ : ℝ := 2 * Real.arcsin s
  have hθ_le : Real.pi / (2 * (n + 1 : ℝ)) ≤ Real.pi / 2 := by
    apply div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num)
    nlinarith
  have harcsin_pos : 0 < Real.arcsin s := by
    rw [Real.arcsin_pos]
    exact hs_pos
  have harcsin_lt : Real.arcsin s < Real.pi / (2 * (n + 1 : ℝ)) := by
    have hθ_ge : -(Real.pi / 2) ≤ Real.pi / (2 * (n + 1 : ℝ)) := by
      have : 0 < Real.pi / (2 * (n + 1 : ℝ)) := by positivity
      linarith [Real.pi_pos]
    rw [← Real.arcsin_sin hθ_ge hθ_le]
    exact Real.arcsin_lt_arcsin (by linarith) hs_lt_sin (Real.sin_le_one _)
  have hφ_pos : 0 < φ := by dsimp [φ]; linarith
  have hφ_lt_pi : φ < Real.pi := by
    dsimp [φ]
    have h2θ : 2 * (Real.pi / (2 * (n + 1 : ℝ))) = Real.pi / (n + 1 : ℝ) := by field_simp
    have : Real.pi / (n + 1 : ℝ) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    linarith
  have hnφ_lt_pi : ((n + 1 : ℕ) : ℝ) * φ < Real.pi := by
    dsimp [φ]
    have hcast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
    rw [hcast]
    have : (n + 1 : ℝ) * (2 * (Real.pi / (2 * (n + 1 : ℝ)))) = Real.pi := by
      field_simp
    have hmul := mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left harcsin_lt (by norm_num : (0 : ℝ) < 2))
      (by positivity : (0 : ℝ) < (n + 1 : ℝ))
    linarith
  have hcos : 2 * Real.cos φ = 2 - h ^ 2 * (Real.pi ^ 2 - 3) := by
    dsimp [φ]
    rw [Real.cos_two_mul', Real.cos_sq', Real.sin_arcsin (by linarith) hs_le1]
    dsimp [s]
    have hsq : (Real.sqrt (Real.pi ^ 2 - 3)) ^ 2 = Real.pi ^ 2 - 3 :=
      Real.sq_sqrt (le_of_lt hrad_pos)
    calc 2 * (1 - (h * Real.sqrt (Real.pi ^ 2 - 3) / 2) ^ 2 -
            (h * Real.sqrt (Real.pi ^ 2 - 3) / 2) ^ 2)
        = 2 - h ^ 2 * (Real.sqrt (Real.pi ^ 2 - 3)) ^ 2 := by ring
      _ = 2 - h ^ 2 * (Real.pi ^ 2 - 3) := by rw [hsq]
  have hsinφ_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt_pi
  have hsin_nφ_pos : 0 < Real.sin (((n + 1 : ℕ) : ℝ) * φ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hφ_pos) hnφ_lt_pi
  rw [show 2 - (1 / (n + 1 : ℝ)) ^ 2 * (Real.pi ^ 2 - 3) = 2 * Real.cos φ from hcos.symm]
  rw [linRec_eq_sin_div φ (ne_of_gt hsinφ_pos) (n + 1)]
  exact div_pos hsin_nφ_pos hsinφ_pos

lemma linRec_M_neg (n : ℕ) (hn : 2 ≤ n) :
    linRec (2 - (1 / (n + 1 : ℝ)) ^ 2 * Real.pi ^ 2) (n + 1) < 0 := by
  have hn1 : (3 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 1)
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  let h : ℝ := 1 / (n + 1 : ℝ)
  let s : ℝ := Real.pi / (2 * (n + 1 : ℝ))
  have hs_pos : 0 < s := by positivity
  have hs_lt_sin : s < Real.sin (Real.pi / (n + 1 : ℝ)) := sin_pi_div_succ_gt_half n hn
  have hs_le1 : s ≤ 1 := le_trans (le_of_lt hs_lt_sin) (Real.sin_le_one _)
  let ψ : ℝ := 2 * Real.arcsin s
  have hθ_le : Real.pi / (n + 1 : ℝ) ≤ Real.pi / 2 := by
    apply div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num)
    linarith
  have hs_le_half_pi : s ≤ Real.pi / 2 := by
    dsimp [s]
    apply div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num)
    linarith
  have harcsin_pos : 0 < Real.arcsin s := Real.arcsin_pos.mpr hs_pos
  have harcsin_gt : s < Real.arcsin s := by
    have hsin_lt : Real.sin s < s := Real.sin_lt hs_pos
    calc s = Real.arcsin (Real.sin s) :=
          (Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ s) hs_le_half_pi).symm
      _ < Real.arcsin s := Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) hsin_lt hs_le1
  have harcsin_lt : Real.arcsin s < Real.pi / (n + 1 : ℝ) := by
    have hθ_ge : -(Real.pi / 2) ≤ Real.pi / (n + 1 : ℝ) := by
      have : 0 < Real.pi / (n + 1 : ℝ) := by positivity
      linarith [Real.pi_pos]
    rw [← Real.arcsin_sin hθ_ge hθ_le]
    exact Real.arcsin_lt_arcsin (by linarith) hs_lt_sin (Real.sin_le_one _)
  have hψ_pos : 0 < ψ := by dsimp [ψ]; linarith
  have hψ_lt_pi : ψ < Real.pi := by
    dsimp [ψ]
    have : 2 * (Real.pi / (n + 1 : ℝ)) < Real.pi := by
      rw [show 2 * (Real.pi / (n + 1 : ℝ)) = 2 * Real.pi / (n + 1 : ℝ) by ring]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    linarith
  have hpi_lt_nψ : Real.pi < ((n + 1 : ℕ) : ℝ) * ψ := by
    dsimp [ψ]
    have hcast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
    rw [hcast]
    have heq : (n + 1 : ℝ) * (2 * s) = Real.pi := by dsimp [s]; field_simp
    have hmul := mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left harcsin_gt (by norm_num : (0 : ℝ) < 2))
      (by positivity : (0 : ℝ) < (n + 1 : ℝ))
    linarith
  have hnψ_lt_2pi : ((n + 1 : ℕ) : ℝ) * ψ < 2 * Real.pi := by
    dsimp [ψ]
    have hcast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
    rw [hcast]
    have heq : (n + 1 : ℝ) * (2 * (Real.pi / (n + 1 : ℝ))) = 2 * Real.pi := by field_simp
    have hmul := mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left harcsin_lt (by norm_num : (0 : ℝ) < 2))
      (by positivity : (0 : ℝ) < (n + 1 : ℝ))
    linarith
  have hcos : 2 * Real.cos ψ = 2 - h ^ 2 * Real.pi ^ 2 := by
    dsimp [ψ]
    rw [Real.cos_two_mul', Real.cos_sq', Real.sin_arcsin (by linarith) hs_le1]
    dsimp [s, h]
    field_simp
    ring
  have hsinψ_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ_pos hψ_lt_pi
  have hsin_nψ_neg : Real.sin (((n + 1 : ℕ) : ℝ) * ψ) < 0 := by
    have hsub := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hpi_lt_nψ) (by linarith)
    rw [Real.sin_sub_pi] at hsub
    linarith
  rw [show 2 - (1 / (n + 1 : ℝ)) ^ 2 * Real.pi ^ 2 = 2 * Real.cos ψ from hcos.symm]
  rw [linRec_eq_sin_div ψ (ne_of_gt hsinψ_pos) (n + 1)]
  exact div_neg_of_neg_of_pos hsin_nψ_neg hsinψ_pos

lemma shoot_div_tendsto_L (n : ℕ) : ∀ i,
    Tendsto (fun α => shoot n α i / α) (nhdsWithin 0 (Ioi 0))
      (nhds (linRec (2 - (1 / (n + 1 : ℝ)) ^ 2 * (Real.pi ^ 2 - 3)) i))
  | 0 => by
      simp [shoot, linRec]
  | 1 => by
      have hev : (fun α : ℝ => shoot n α 1 / α) =ᶠ[nhdsWithin 0 (Ioi 0)] (fun _ => (1 : ℝ)) := by
        filter_upwards [self_mem_nhdsWithin] with α hα
        have hpos : 0 < α := hα
        simp only [shoot, div_self (ne_of_gt hpos)]
      simpa [linRec] using tendsto_const_nhds.congr' hev.symm
  | i + 2 => by
      have ih1 := shoot_div_tendsto_L n (i + 1)
      have ih0 := shoot_div_tendsto_L n i
      have hcont : Tendsto (fun α => shoot n α (i + 1)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have h0 : shoot n 0 (i + 1) = 0 := shoot_zero_eq n (i + 1)
        simpa [h0] using ((shoot_continuous n (i + 1)).continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hcoef : Tendsto (fun α => 3 / (1 + (shoot n α (i + 1)) ^ 2))
          (nhdsWithin 0 (Ioi 0)) (nhds 3) := by
        have hden : Tendsto (fun α => 1 + (shoot n α (i + 1)) ^ 2)
            (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hcont.pow 2)
        have hdiv : Tendsto (fun α => (3 : ℝ) / (1 + (shoot n α (i + 1)) ^ 2))
            (nhdsWithin 0 (Ioi 0)) (nhds (3 / 1)) :=
          (tendsto_const_nhds (x := (3 : ℝ))).div hden (by norm_num)
        simpa [div_one] using hdiv
      let h : ℝ := 1 / (n + 1 : ℝ)
      have hcomb := (((tendsto_const_nhds (x := 2 - h ^ 2 * Real.pi ^ 2)).mul ih1).sub ih0).add
        ((tendsto_const_nhds (x := h ^ 2)).mul (hcoef.mul ih1))
      have hlim : (2 - h ^ 2 * Real.pi ^ 2) *
          linRec (2 - h ^ 2 * (Real.pi ^ 2 - 3)) (i + 1) -
          linRec (2 - h ^ 2 * (Real.pi ^ 2 - 3)) i +
          h ^ 2 * (3 * linRec (2 - h ^ 2 * (Real.pi ^ 2 - 3)) (i + 1)) =
          linRec (2 - h ^ 2 * (Real.pi ^ 2 - 3)) (i + 2) := by
        simp only [linRec]; ring
      rw [hlim] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α hα
      have hα0 : α ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hα)
      simp only [shoot, fC, h]
      field_simp [hα0]
      ring

lemma shoot_sub_mul_M_bdd (n : ℕ) : ∀ i,
    ∃ K : ℝ, ∀ α : ℝ,
      |shoot n α i - α * linRec (2 - (1 / (n + 1 : ℝ)) ^ 2 * Real.pi ^ 2) i| ≤ K
  | 0 => ⟨0, fun α => by simp [shoot, linRec]⟩
  | 1 => ⟨0, fun α => by simp [shoot, linRec]⟩
  | i + 2 => by
      rcases shoot_sub_mul_M_bdd n (i + 1) with ⟨K₁, hK₁⟩
      rcases shoot_sub_mul_M_bdd n i with ⟨K₀, hK₀⟩
      let h : ℝ := 1 / (n + 1 : ℝ)
      let c : ℝ := 2 - h ^ 2 * Real.pi ^ 2
      refine ⟨|c| * K₁ + K₀ + h ^ 2 * (3 / 2), fun α => ?_⟩
      have hdiff : shoot n α (i + 2) - α * linRec c (i + 2) =
          c * (shoot n α (i + 1) - α * linRec c (i + 1)) -
            (shoot n α i - α * linRec c i) +
            h ^ 2 * (3 * shoot n α (i + 1) / (1 + (shoot n α (i + 1)) ^ 2)) := by
        simp only [shoot, fC, linRec, c, h]
        ring
      have hnl : |3 * shoot n α (i + 1) / (1 + (shoot n α (i + 1)) ^ 2)| ≤ 3 / 2 := by
        set y := shoot n α (i + 1)
        have hden : 0 < 1 + y ^ 2 := by positivity
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hden,
          div_le_iff₀ hden]
        have h2y : 2 * |y| ≤ 1 + y ^ 2 := by
          rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩
          · rw [hy]; nlinarith [sq_nonneg (y - 1)]
          · rw [hy]; nlinarith [sq_nonneg (y + 1)]
        linarith
      rw [hdiff]
      have h1 := abs_add_le
        (c * (shoot n α (i + 1) - α * linRec c (i + 1)) - (shoot n α i - α * linRec c i))
        (h ^ 2 * (3 * shoot n α (i + 1) / (1 + (shoot n α (i + 1)) ^ 2)))
      have h2 := abs_sub
        (c * (shoot n α (i + 1) - α * linRec c (i + 1)))
        (shoot n α i - α * linRec c i)
      rw [abs_mul] at h2
      rw [abs_mul, abs_of_nonneg (sq_nonneg h)] at h1
      have hm1 : |c| * |shoot n α (i + 1) - α * linRec c (i + 1)| ≤ |c| * K₁ :=
        mul_le_mul_of_nonneg_left (hK₁ α) (abs_nonneg c)
      have hm2 : h ^ 2 * |3 * shoot n α (i + 1) / (1 + (shoot n α (i + 1)) ^ 2)| ≤
          h ^ 2 * (3 / 2) :=
        mul_le_mul_of_nonneg_left hnl (sq_nonneg h)
      linarith [hK₀ α]

lemma exists_pos_discrete_solution (n : ℕ) (hn : 2 ≤ n) :
    ∃ α : ℝ, 0 < α ∧ shoot n α (n + 1) = 0 := by
  -- Small α₁ > 0 with shoot n α₁ (n + 1) > 0
  have hL_pos := linRec_L_pos n hn
  have htend0 := shoot_div_tendsto_L n (n + 1)
  have hev0 : ∀ᶠ α in nhdsWithin 0 (Ioi 0), 0 < shoot n α (n + 1) / α :=
    htend0.eventually (Ioi_mem_nhds hL_pos)
  have hne0 : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  rcases (hev0.and self_mem_nhdsWithin).exists with ⟨α₁, hdiv_pos, hα₁_pos⟩
  have hshoot₁_pos : 0 < shoot n α₁ (n + 1) := by
    have := mul_pos hdiv_pos hα₁_pos
    rwa [div_mul_cancel₀ _ (ne_of_gt hα₁_pos)] at this
  -- Large α₂ > α₁ with shoot n α₂ (n + 1) < 0
  have hM_neg := linRec_M_neg n hn
  rcases shoot_sub_mul_M_bdd n (n + 1) with ⟨K, hK⟩
  let M : ℝ := linRec (2 - (1 / (n + 1 : ℝ)) ^ 2 * Real.pi ^ 2) (n + 1)
  let α₂ : ℝ := max (α₁ + 1) ((|K| + 1) / (-M))
  have hα₁_le_α₂ : α₁ ≤ α₂ := le_trans (by linarith) (le_max_left _ _)
  have hα₂_ge : (|K| + 1) / (-M) ≤ α₂ := le_max_right _ _
  have hα₂_mul : |K| + 1 ≤ α₂ * (-M) := by
    rwa [div_le_iff₀ (neg_pos.mpr hM_neg)] at hα₂_ge
  have hshoot₂_neg : shoot n α₂ (n + 1) < 0 := by
    have hb := (abs_le.mp (hK α₂)).2
    have hK_le : K ≤ |K| := le_abs_self K
    linarith
  -- Apply Intermediate Value Theorem on [α₁, α₂]
  have hmem : (0 : ℝ) ∈ Icc (shoot n α₂ (n + 1)) (shoot n α₁ (n + 1)) :=
    ⟨le_of_lt hshoot₂_neg, le_of_lt hshoot₁_pos⟩
  rcases intermediate_value_Icc' hα₁_le_α₂ (shoot_continuous n (n + 1)).continuousOn hmem with
    ⟨α, hα_mem, hα_eq⟩
  exact ⟨α, lt_of_lt_of_le hα₁_pos hα_mem.1, hα_eq⟩

lemma shoot_isDiscreteSolution (n : ℕ) (α : ℝ) (h0 : shoot n α (n + 1) = 0) :
    IsDiscreteSolution fC 0 0 n (shoot n α) := by
  refine ⟨rfl, h0, fun i hi_pos hi_lt => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hsimp : k + 1 - 1 = k := by omega
  rw [hsimp]
  simp only [shoot, fC]
  ring

/-! ### Step 4: Discrete integration by parts and Discrete Picone lower bound -/

lemma discrete_ibp (u : ℕ → ℝ) (hu0 : u 0 = 0) :
    ∀ m : ℕ,
      ∑ k ∈ Finset.range m, u (k + 1) * (2 * u (k + 1) - u (k + 2) - u k) +
        u (m + 1) * (u (m + 1) - u m) =
      ∑ i ∈ Finset.range (m + 1), (u (i + 1) - u i) ^ 2
  | 0 => by simp [hu0]; ring
  | m + 1 => by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have ih := discrete_ibp u hu0 m
      linarith [show u (m + 1) * (2 * u (m + 1) - u (m + 2) - u m) +
          u (m + 2) * (u (m + 2) - u (m + 1)) -
          u (m + 1) * (u (m + 1) - u m) = (u (m + 2) - u (m + 1)) ^ 2 by ring]

lemma discrete_picone_aux (u w : ℕ → ℝ) (μ : ℝ)
    (hu0 : u 0 = 0) (hw0 : w 0 = 0)
    (hw_rec : ∀ k : ℕ, w (k + 2) + w k = (2 - μ) * w (k + 1)) :
    ∀ m : ℕ, 1 ≤ m → (∀ k, 1 ≤ k → k ≤ m → w k ≠ 0) →
      ∑ i ∈ Finset.range m, (u (i + 1) - u i) ^ 2 +
        (u m) ^ 2 * (1 - w (m + 1) / w m) -
        μ * ∑ k ∈ Finset.range m, (u (k + 1)) ^ 2 =
      ∑ i ∈ Finset.range (m - 1),
        w (i + 1) * w (i + 2) * (u (i + 2) / w (i + 2) - u (i + 1) / w (i + 1)) ^ 2
  | 0, hm, _ => by omega
  | 1, _, hw_ne => by
      have hw1 : w 1 ≠ 0 := hw_ne 1 le_rfl le_rfl
      have hrec0 : w 2 = (2 - μ) * w 1 := by
        have := hw_rec 0
        linarith
      simp only [Finset.range_one, Finset.sum_singleton, hu0, sub_zero, Nat.sub_self,
        Finset.range_zero, Finset.sum_empty]
      rw [hrec0]
      field_simp [hw1]
      ring
  | m + 2, _, hw_ne => by
      have ih := discrete_picone_aux u w μ hu0 hw0 hw_rec (m + 1) (by omega)
        (fun k hk1 hk2 => hw_ne k hk1 (by omega))
      have hwm1 : w (m + 1) ≠ 0 := hw_ne (m + 1) (by omega) (by omega)
      have hwm2 : w (m + 2) ≠ 0 := hw_ne (m + 2) (by omega) le_rfl
      have hrec : w (m + 3) + w (m + 1) = (2 - μ) * w (m + 2) := hw_rec (m + 1)
      have hsub : m + 2 - 1 = m + 1 := by omega
      have hsub' : m + 1 - 1 = m := by omega
      rw [hsub]
      rw [hsub'] at ih
      rw [Finset.sum_range_succ (f := fun i => (u (i + 1) - u i) ^ 2),
        Finset.sum_range_succ (f := fun k => (u (k + 1)) ^ 2),
        Finset.sum_range_succ (f := fun i =>
          w (i + 1) * w (i + 2) * (u (i + 2) / w (i + 2) - u (i + 1) / w (i + 1)) ^ 2)]
      have hstep :
          (u (m + 2) - u (m + 1)) ^ 2 + (u (m + 2)) ^ 2 * (1 - w (m + 3) / w (m + 2)) -
            (u (m + 1)) ^ 2 * (1 - w (m + 2) / w (m + 1)) - μ * (u (m + 2)) ^ 2 =
          w (m + 1) * w (m + 2) *
            (u (m + 2) / w (m + 2) - u (m + 1) / w (m + 1)) ^ 2 := by
        have hw3 : w (m + 3) = (2 - μ) * w (m + 2) - w (m + 1) := by linarith
        rw [hw3]
        field_simp [hwm1, hwm2]
        ring
      linarith

lemma discrete_picone_ineq (n : ℕ) (hn : 2 ≤ n) (u : ℕ → ℝ)
    (hu0 : u 0 = 0) (hun : u (n + 1) = 0) :
    4 * (Real.sin (Real.pi / (2 * (n + 1 : ℝ)))) ^ 2 *
        ∑ k ∈ Finset.range n, (u (k + 1)) ^ 2 ≤
      ∑ i ∈ Finset.range (n + 1), (u (i + 1) - u i) ^ 2 := by
  let θ : ℝ := Real.pi / (n + 1 : ℝ)
  let w : ℕ → ℝ := fun i => Real.sin ((i : ℝ) * θ)
  let μ : ℝ := 4 * (Real.sin (Real.pi / (2 * (n + 1 : ℝ)))) ^ 2
  have hw0 : w 0 = 0 := by simp [w]
  have hwn1 : w (n + 1) = 0 := by
    dsimp [w, θ]
    have hmul : ((n + 1 : ℕ) : ℝ) * (Real.pi / (n + 1 : ℝ)) = Real.pi := by
      push_cast; field_simp
    rw [hmul, Real.sin_pi]
  have hw_pos : ∀ k, 1 ≤ k → k ≤ n → 0 < w k := by
    intro k hk1 hkn
    dsimp [w, θ]
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      positivity
    · have hklt : (k : ℝ) < (n + 1 : ℝ) := by exact_mod_cast (by omega : k < n + 1)
      rw [show (k : ℝ) * (Real.pi / (n + 1 : ℝ)) = (k : ℝ) * Real.pi / (n + 1 : ℝ) by ring]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
  have hw_rec : ∀ k : ℕ, w (k + 2) + w k = (2 - μ) * w (k + 1) := by
    intro k
    dsimp [w, μ]
    have h1 : (((k + 2 : ℕ) : ℝ) * θ) = (((k + 1 : ℕ) : ℝ) * θ) + θ := by push_cast; ring
    have h2 : ((k : ℝ) * θ) = (((k + 1 : ℕ) : ℝ) * θ) - θ := by push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    have hcos : Real.cos θ = 1 - 2 * (Real.sin (Real.pi / (2 * (n + 1 : ℝ)))) ^ 2 := by
      have hθ : θ = 2 * (Real.pi / (2 * (n + 1 : ℝ))) := by dsimp [θ]; field_simp
      rw [hθ, Real.cos_two_mul', Real.cos_sq']
      ring
    rw [hcos]
    ring
  have hpic := discrete_picone_aux u w μ hu0 hw0 hw_rec n (by omega)
    (fun k hk1 hkn => ne_of_gt (hw_pos k hk1 hkn))
  have hrhs_nonneg : 0 ≤ ∑ i ∈ Finset.range (n - 1),
      w (i + 1) * w (i + 2) * (u (i + 2) / w (i + 2) - u (i + 1) / w (i + 1)) ^ 2 := by
    refine Finset.sum_nonneg fun i hi => ?_
    rw [Finset.mem_range] at hi
    have h1 : 0 < w (i + 1) := hw_pos (i + 1) (by omega) (by omega)
    have h2 : 0 < w (i + 2) := hw_pos (i + 2) (by omega) (by omega)
    positivity
  have hlast : (u n) ^ 2 * (1 - w (n + 1) / w n) = (u (n + 1) - u n) ^ 2 := by
    rw [hwn1, hun]
    simp
  rw [Finset.sum_range_succ]
  linarith

lemma maxError_gt_one (n : ℕ) (hn : 2 ≤ n) (u : ℕ → ℝ)
    (hsol : IsDiscreteSolution fC 0 0 n u) (hu1 : 0 < u 1) :
    1 < maxError (fun _ => 0) n u := by
  by_contra hle
  push Not at hle
  rcases hsol with ⟨hu0, hun, hode⟩
  have hsum_pos : 0 < ∑ k ∈ Finset.range n, (u (k + 1)) ^ 2 := by
    have hmem : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hterm : 0 < (u (0 + 1)) ^ 2 := by simpa using sq_pos_of_pos hu1
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun k => (u (k + 1)) ^ 2)
      (fun _ _ => sq_nonneg _) hmem)
  let h : ℝ := 1 / (n + 1 : ℝ)
  have hibp : ∑ i ∈ Finset.range (n + 1), (u (i + 1) - u i) ^ 2 =
      ∑ k ∈ Finset.range n,
        h ^ 2 * (Real.pi ^ 2 - 3 / (1 + (u (k + 1)) ^ 2)) * (u (k + 1)) ^ 2 := by
    have h1 := discrete_ibp u hu0 n
    rw [hun, zero_mul, add_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hk_ode := hode (k + 1) (by omega) (by omega)
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub] at hk_ode
    simp only [fC] at hk_ode
    have hrew : 2 * u (k + 1) - u (k + 2) - u k =
        -(h ^ 2 * (-(Real.pi ^ 2) * u (k + 1) + 3 * u (k + 1) / (1 + (u (k + 1)) ^ 2))) := by
      dsimp [h]; linarith
    rw [hrew]
    ring
  have hupper : ∑ i ∈ Finset.range (n + 1), (u (i + 1) - u i) ^ 2 ≤
      h ^ 2 * (Real.pi ^ 2 - 3 / 2) * ∑ k ∈ Finset.range n, (u (k + 1)) ^ 2 := by
    rw [hibp, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hk_mem : k + 1 ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
    have hbound : |u (k + 1)| ≤ 1 := by
      have hsup : |(0 : ℝ) - u (k + 1)| ≤ maxError (fun _ => 0) n u :=
        Finset.le_sup' (f := fun i => |(0 : ℝ) - u i|) hk_mem
      have habs : |u (k + 1)| = |(0 : ℝ) - u (k + 1)| := by simp
      rw [habs]
      exact le_trans hsup hle
    have hsq : (u (k + 1)) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hbound]
    have hfrac : (3 : ℝ) / 2 ≤ 3 / (1 + (u (k + 1)) ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hcoef : Real.pi ^ 2 - 3 / (1 + (u (k + 1)) ^ 2) ≤ Real.pi ^ 2 - 3 / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcoef (sq_nonneg h)
    exact mul_le_mul_of_nonneg_right hmul (sq_nonneg (u (k + 1)))
  have hlower := discrete_picone_ineq n hn u hu0 hun
  have hμ_le : 4 * (Real.sin (Real.pi / (2 * (n + 1 : ℝ)))) ^ 2 ≤
      h ^ 2 * (Real.pi ^ 2 - 3 / 2) :=
    le_of_mul_le_mul_right (le_trans hlower hupper) hsum_pos
  have hsin_gt := sin_pi_div_two_succ_gt n hn
  have hsin_sq : ((299 : ℝ) / (200 * (n + 1 : ℝ))) ^ 2 <
      (Real.sin (Real.pi / (2 * (n + 1 : ℝ)))) ^ 2 := by
    nlinarith [show (0 : ℝ) < (299 : ℝ) / (200 * (n + 1 : ℝ)) by positivity]
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcontra : h ^ 2 * (Real.pi ^ 2 - 3 / 2) <
      4 * (Real.sin (Real.pi / (2 * (n + 1 : ℝ)))) ^ 2 := by
    have hnum : (Real.pi ^ 2 - 3 / 2) < 4 * (299 / 200 : ℝ) ^ 2 := by nlinarith
    have hscaled : h ^ 2 * (Real.pi ^ 2 - 3 / 2) < h ^ 2 * (4 * (299 / 200 : ℝ) ^ 2) :=
      mul_lt_mul_of_pos_left hnum (by positivity)
    have heq : h ^ 2 * (4 * (299 / 200 : ℝ) ^ 2) =
        4 * ((299 : ℝ) / (200 * (n + 1 : ℝ))) ^ 2 := by
      dsimp [h]; field_simp
    linarith
  linarith

end OMA.P48724

open OMA.P48724 OMA.S_mo_48724 Filter Set Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48724.main) := by
  intro hmain
  have hchoice : ∀ n : ℕ, ∃ u : ℕ → ℝ,
      IsDiscreteSolution fC 0 0 n u ∧ (2 ≤ n → 1 < maxError (fun _ => 0) n u) := by
    intro n
    by_cases hn : 2 ≤ n
    · rcases exists_pos_discrete_solution n hn with ⟨α, hα_pos, hα_zero⟩
      have hsol := shoot_isDiscreteSolution n α hα_zero
      refine ⟨shoot n α, hsol, fun _ => maxError_gt_one n hn (shoot n α) hsol hα_pos⟩
    · refine ⟨fun _ => 0, ⟨rfl, rfl, fun _ _ _ => by simp [fC_zero]⟩, fun h => absurd h hn⟩
  choose u hu_sol hu_err using hchoice
  have htend : Tendsto (fun n => maxError (fun _ => 0) n (u n)) atTop (nhds 0) :=
    hmain fC fC_lipschitz 0 0 (fun _ => 0) zero_isSolution solution_unique u hu_sol
  have hev : ∀ᶠ n in atTop, maxError (fun _ => 0) n (u n) < 1 :=
    htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rcases (hev.and (eventually_ge_atTop 2)).exists with ⟨n, hlt, hn⟩
  linarith [hu_err n hn]
