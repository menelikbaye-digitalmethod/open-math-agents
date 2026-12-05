import OMAStatements.S_mo_485056
import Mathlib

open Filter Topology OMA.S_mo_485056

namespace OMA.P_mo_485056

private noncomputable def xStar : State := fun _ => (1 : ℝ) / 4

private noncomputable def L : State →L[ℝ] State :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin' !![(-1 : ℝ), 1, 0; 1, -2, 1; -1, 0, -3])

private noncomputable def linFlow (x₀ : State) (s : ℝ) : State :=
  xStar + (NormedSpace.exp (s • L)) (x₀ - xStar)

private def bary (x : State) : Fin 4 → ℝ
  | 0 => x 0
  | 1 => x 1
  | 2 => x 2
  | 3 => 1 - x 0 - x 1 - x 2

private lemma affineField_eq_L (x : State) : affineField x = L (x - xStar) := by
  ext i
  fin_cases i <;>
    simp [affineField, L, xStar, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    ring

private lemma exp_mul_exp_neg (s : ℝ) :
    NormedSpace.exp (s • L) * NormedSpace.exp ((-s) • L) = 1 := by
  let : NormedAlgebra ℚ (State →L[ℝ] State) := NormedAlgebra.restrictScalars ℚ ℝ _
  rw [← NormedSpace.exp_add_of_commute ((Commute.refl L).smul_left s |>.smul_right (-s)),
    ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

private lemma linFlow_zero (x₀ : State) : linFlow x₀ 0 = x₀ := by
  simp [linFlow]

private lemma hasDerivAt_linFlow (x₀ : State) (s : ℝ) :
    HasDerivAt (linFlow x₀) (affineField (linFlow x₀ s)) s := by
  have h1 : HasDerivAt (fun u => NormedSpace.exp (u • L)) (L * NormedSpace.exp (s • L)) s :=
    hasDerivAt_exp_smul_const' L s
  have h2 : HasDerivAt (fun u => (NormedSpace.exp (u • L)) (x₀ - xStar))
      ((L * NormedSpace.exp (s • L)) (x₀ - xStar)) s := by
    simpa [map_zero, add_zero] using h1.clm_apply (hasDerivAt_const s (x₀ - xStar))
  have h3 : HasDerivAt (linFlow x₀) ((L * NormedSpace.exp (s • L)) (x₀ - xStar)) s :=
    h2.const_add xStar
  have hEq : (L * NormedSpace.exp (s • L)) (x₀ - xStar) = affineField (linFlow x₀ s) := by
    rw [affineField_eq_L, linFlow, add_sub_cancel_left]
    rfl
  rwa [hEq] at h3

private lemma hasDerivAt_linFlow_coord (x₀ : State) (i : Fin 3) (s : ℝ) :
    HasDerivAt (fun u => linFlow x₀ u i) (affineField (linFlow x₀ s) i) s :=
  (hasDerivAt_pi.mp (hasDerivAt_linFlow x₀ s)) i

private lemma mem_simplex_iff_bary (x : State) :
    x ∈ simplex ↔ ∀ i : Fin 4, 0 ≤ bary x i := by
  simp only [simplex, Set.mem_ofPred_eq, Fin.sum_univ_three]
  constructor
  · rintro ⟨hnonneg, hsum⟩ i
    fin_cases i
    · exact hnonneg 0
    · exact hnonneg 1
    · exact hnonneg 2
    · dsimp [bary]; linarith
  · intro hb
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact hb 0
      · exact hb 1
      · exact hb 2
    · have h3 := hb 3
      dsimp [bary] at h3
      linarith

private lemma exists_lt_of_hasDerivAt_pos_left {f : ℝ → ℝ} {d t₁ : ℝ}
    (hf : HasDerivAt f d t₁) (hd : 0 < d) (ht₁ : 0 < t₁) :
    ∃ t ∈ Set.Ico 0 t₁, f t < f t₁ := by
  have hslope : Tendsto (slope f t₁) (𝓝[<] t₁) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsWithin_mono t₁ fun _ h => ne_of_lt h)
  have hpos : ∀ᶠ t in 𝓝[<] t₁, 0 < slope f t₁ t := hslope.eventually (lt_mem_nhds hd)
  have hIco : ∀ᶠ t in 𝓝[<] t₁, t ∈ Set.Ico 0 t₁ := Ico_mem_nhdsLT ht₁
  obtain ⟨t, ht_Ico, ht_slope⟩ := (hIco.and hpos).exists
  refine ⟨t, ht_Ico, ?_⟩
  rw [slope_def_field] at ht_slope
  have hneg : t - t₁ < 0 := sub_neg.mpr ht_Ico.2
  have : f t - f t₁ < 0 := by
    have := mul_neg_of_pos_of_neg ht_slope hneg
    rwa [div_mul_cancel₀ _ (ne_of_lt hneg)] at this
  linarith

private lemma exists_gt_of_hasDerivAt_pos_right {f : ℝ → ℝ} {d t₁ t₀ : ℝ}
    (hf : HasDerivAt f d t₁) (hd : 0 < d) (hlt : t₁ < t₀) :
    ∃ t ∈ Set.Ioc t₁ t₀, f t₁ < f t := by
  have hslope : Tendsto (slope f t₁) (𝓝[>] t₁) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsWithin_mono t₁ fun _ h => ne_of_gt h)
  have hpos : ∀ᶠ t in 𝓝[>] t₁, 0 < slope f t₁ t := hslope.eventually (lt_mem_nhds hd)
  have hIoc : ∀ᶠ t in 𝓝[>] t₁, t ∈ Set.Ioc t₁ t₀ := Ioc_mem_nhdsGT hlt
  obtain ⟨t, ht_Ioc, ht_slope⟩ := (hIoc.and hpos).exists
  refine ⟨t, ht_Ioc, ?_⟩
  rw [slope_def_field] at ht_slope
  have hgt : 0 < t - t₁ := sub_pos.mpr ht_Ioc.1
  have : 0 < f t - f t₁ := by
    have := mul_pos ht_slope hgt
    rwa [div_mul_cancel₀ _ (ne_of_gt hgt)] at this
  linarith

private lemma linFlow_mem_simplex {x₀ : State} (hx₀ : x₀ ∈ simplex) {s : ℝ} (hs : 0 ≤ s) :
    linFlow x₀ s ∈ simplex := by
  rw [mem_simplex_iff_bary]
  have hb₀ : ∀ i : Fin 4, 0 ≤ bary x₀ i := (mem_simplex_iff_bary x₀).mp hx₀
  have hpos_pert : ∀ δ > (0 : ℝ), ∀ u ≥ (0 : ℝ), ∀ i : Fin 4,
      0 < bary (linFlow x₀ u) i + δ * Real.exp u := by
    intro δ hδ
    let h : Fin 4 → ℝ → ℝ := fun i u => bary (linFlow x₀ u) i + δ * Real.exp u
    have hh_deriv : ∀ i : Fin 4, ∀ u : ℝ,
        HasDerivAt (h i)
          (match i with
           | 0 => -h 0 u + h 1 u + δ * Real.exp u
           | 1 => h 0 u - 2 * h 1 u + h 2 u + δ * Real.exp u
           | 2 => h 1 u - 2 * h 2 u + h 3 u + δ * Real.exp u
           | 3 => h 2 u - h 3 u + δ * Real.exp u) u := by
      intro i u
      have hd0 := hasDerivAt_linFlow_coord x₀ 0 u
      have hd1 := hasDerivAt_linFlow_coord x₀ 1 u
      have hd2 := hasDerivAt_linFlow_coord x₀ 2 u
      have hde := (Real.hasDerivAt_exp u).const_mul δ
      fin_cases i
      · refine (hd0.fun_add hde).congr_deriv ?_
        dsimp [h, bary, affineField]
        ring
      · refine (hd1.fun_add hde).congr_deriv ?_
        dsimp [h, bary, affineField]
        ring
      · refine (hd2.fun_add hde).congr_deriv ?_
        dsimp [h, bary, affineField]
        ring
      · have hd3 : HasDerivAt (fun v => 1 - linFlow x₀ v 0 - linFlow x₀ v 1 - linFlow x₀ v 2)
            (0 - affineField (linFlow x₀ u) 0 - affineField (linFlow x₀ u) 1 -
              affineField (linFlow x₀ u) 2) u :=
          (((hasDerivAt_const u (1 : ℝ)).fun_sub hd0).fun_sub hd1).fun_sub hd2
        refine (hd3.fun_add hde).congr_deriv ?_
        dsimp [h, bary, affineField]
        ring
    have hh_cont : ∀ i : Fin 4, Continuous (h i) := fun i =>
      continuous_iff_continuousAt.mpr fun u => (hh_deriv i u).continuousAt
    by_contra hnot
    push Not at hnot
    obtain ⟨s₀, hs₀, i₀, hi₀⟩ := hnot
    let A : Set ℝ := Set.Icc 0 s₀ ∩ ⋃ i : Fin 4, {t | h i t ≤ 0}
    have hA_nonempty : A.Nonempty := ⟨s₀, ⟨hs₀, le_rfl⟩, Set.mem_iUnion.mpr ⟨i₀, hi₀⟩⟩
    have hA_closed : IsClosed A :=
      isClosed_Icc.inter (isClosed_iUnion_of_finite fun i => isClosed_le (hh_cont i) continuous_const)
    have hA_bdd : BddBelow A := ⟨0, fun _ ht => ht.1.1⟩
    let t₁ := sInf A
    have ht₁_mem : t₁ ∈ A := hA_closed.csInf_mem hA_nonempty hA_bdd
    obtain ⟨⟨ht₁_0, ht₁_s₀⟩, ht₁_u⟩ := ht₁_mem
    obtain ⟨i, hi_le⟩ := Set.mem_iUnion.mp ht₁_u
    change h i t₁ ≤ 0 at hi_le
    have ht₁_pos : 0 < t₁ := by
      rcases eq_or_lt_of_le ht₁_0 with h0 | hpos
      · exfalso
        have : 0 < h i 0 := by
          simp only [h, linFlow_zero, Real.exp_zero, mul_one]
          linarith [hb₀ i]
        rw [← h0] at hi_le
        linarith
      · exact hpos
    have hlt_pos : ∀ t ∈ Set.Ico 0 t₁, ∀ j : Fin 4, 0 < h j t := by
      intro t ht j
      by_contra hle
      push Not at hle
      have ht_mem : t ∈ A := ⟨⟨ht.1, ht.2.le.trans ht₁_s₀⟩, Set.mem_iUnion.mpr ⟨j, hle⟩⟩
      have : t₁ ≤ t := csInf_le hA_bdd ht_mem
      linarith [ht.2]
    have hj_nonneg : ∀ j : Fin 4, 0 ≤ h j t₁ := by
      intro j
      have hlim : Tendsto (h j) (𝓝[<] t₁) (𝓝 (h j t₁)) :=
        (hh_cont j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto hlim
        (Filter.Eventually.mono (Ico_mem_nhdsLT ht₁_pos) fun t ht => (hlt_pos t ht j).le)
    have hi_eq : h i t₁ = 0 := le_antisymm hi_le (hj_nonneg i)
    have hd_pos : 0 < (match i with
        | 0 => -h 0 t₁ + h 1 t₁ + δ * Real.exp t₁
        | 1 => h 0 t₁ - 2 * h 1 t₁ + h 2 t₁ + δ * Real.exp t₁
        | 2 => h 1 t₁ - 2 * h 2 t₁ + h 3 t₁ + δ * Real.exp t₁
        | 3 => h 2 t₁ - h 3 t₁ + δ * Real.exp t₁) := by
      have hexp : 0 < δ * Real.exp t₁ := mul_pos hδ (Real.exp_pos t₁)
      fin_cases i <;>
        (have h0 := hj_nonneg 0; have h1 := hj_nonneg 1; have h2 := hj_nonneg 2;
         have h3 := hj_nonneg 3; dsimp at hi_eq ⊢; linarith)
    obtain ⟨t, ht_Ico, ht_lt⟩ := exists_lt_of_hasDerivAt_pos_left (hh_deriv i t₁) hd_pos ht₁_pos
    have := hlt_pos t ht_Ico i
    linarith
  intro i
  by_contra hneg
  push Not at hneg
  set δ := -bary (linFlow x₀ s) i / (2 * Real.exp s)
  have hδ : 0 < δ := div_pos (neg_pos.mpr hneg) (mul_pos two_pos (Real.exp_pos s))
  have hgt := hpos_pert δ hδ s hs i
  have hcalc : δ * Real.exp s = -bary (linFlow x₀ s) i / 2 := by
    dsimp [δ]
    field_simp
  linarith

private lemma hasDerivAt_speed_linFlow (x₀ : State) (s : ℝ) :
    HasDerivAt (fun u => speed (linFlow x₀ u))
      (linFlow x₀ s 0 + linFlow x₀ s 1 - speed (linFlow x₀ s)) s := by
  have hd0 := (hasDerivAt_linFlow_coord x₀ 0 s).const_mul 3
  have hd1 := (hasDerivAt_linFlow_coord x₀ 1 s).const_mul 2
  have hd2 := hasDerivAt_linFlow_coord x₀ 2 s
  refine (((hd0.fun_add hd1).fun_add hd2).sub_const 1).congr_deriv ?_
  dsimp [speed, affineField]
  ring

private lemma speed_linFlow_ge {x₀ : State} (hx₀ : x₀ ∈ simplex) {s : ℝ} (hs : 0 ≤ s) :
    speed x₀ ≤ Real.exp s * speed (linFlow x₀ s) := by
  let g : ℝ → ℝ := fun u => Real.exp u * speed (linFlow x₀ u)
  have hg_deriv : ∀ u : ℝ,
      HasDerivAt g (Real.exp u * (linFlow x₀ u 0 + linFlow x₀ u 1)) u := by
    intro u
    refine ((Real.hasDerivAt_exp u).fun_mul (hasDerivAt_speed_linFlow x₀ u)).congr_deriv ?_
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun u => (hg_deriv u).continuousAt).continuousOn
    · exact fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      rw [(hg_deriv u).deriv]
      have hmem := linFlow_mem_simplex hx₀ (Set.mem_Ioi.mp hu).le
      exact mul_nonneg (Real.exp_pos u).le (add_nonneg (hmem.1 0) (hmem.1 1))
  have hle := hmono Set.self_mem_Ici hs hs
  simpa [g, linFlow_zero] using hle

private lemma speed_linFlow_pos {x₀ : State} (hx₀ : x₀ ∈ simplex) (hsp : 0 < speed x₀)
    {s : ℝ} (hs : 0 ≤ s) : 0 < speed (linFlow x₀ s) := by
  have h1 := speed_linFlow_ge hx₀ hs
  have hexp : 0 < Real.exp s := Real.exp_pos s
  nlinarith

private lemma speed_linFlow_le {x₀ : State} (hx₀ : x₀ ∈ simplex) {s : ℝ} (hs : 0 ≤ s) :
    speed (linFlow x₀ s) ≤ 2 := by
  have hmem := linFlow_mem_simplex hx₀ hs
  have h0 : 0 ≤ linFlow x₀ s 0 := hmem.1 0
  have h1 : 0 ≤ linFlow x₀ s 1 := hmem.1 1
  have h2 : 0 ≤ linFlow x₀ s 2 := hmem.1 2
  have hsum : linFlow x₀ s 0 + linFlow x₀ s 1 + linFlow x₀ s 2 ≤ 1 := by
    simpa [Fin.sum_univ_three] using hmem.2
  simp only [speed]
  linarith

private lemma tendsto_linFlow (x₀ : State) :
    Tendsto (linFlow x₀) atTop (𝓝 xStar) := by
  let V : ℝ → ℝ := fun s => ∑ i : Fin 3, (linFlow x₀ s i - 1 / 4) ^ 2
  have hV_deriv : ∀ s : ℝ,
      HasDerivAt V (∑ i : Fin 3, 2 * (linFlow x₀ s i - 1 / 4) * affineField (linFlow x₀ s) i) s := by
    intro s
    have hterm : ∀ i : Fin 3,
        HasDerivAt (fun u => (linFlow x₀ u i - 1 / 4) ^ 2)
          (2 * (linFlow x₀ s i - 1 / 4) * affineField (linFlow x₀ s) i) s := by
      intro i
      have h1 := ((hasDerivAt_linFlow_coord x₀ i s).sub_const (1 / 4)).pow 2
      refine h1.congr_deriv ?_
      norm_num
    simpa [V] using HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
  have hV_ineq : ∀ s : ℝ,
      (1 / 2) * V s + ∑ i : Fin 3, 2 * (linFlow x₀ s i - 1 / 4) * affineField (linFlow x₀ s) i ≤ 0 := by
    intro s
    set z0 := linFlow x₀ s 0 - 1 / 4
    set z1 := linFlow x₀ s 1 - 1 / 4
    set z2 := linFlow x₀ s 2 - 1 / 4
    have h0 : linFlow x₀ s 0 = z0 + 1 / 4 := by dsimp [z0]; ring
    have h1 : linFlow x₀ s 1 = z1 + 1 / 4 := by dsimp [z1]; ring
    have h2 : linFlow x₀ s 2 = z2 + 1 / 4 := by dsimp [z2]; ring
    simp only [V, Fin.sum_univ_three, affineField, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h0, h1, h2]
    nlinarith [sq_nonneg (z0 - 4 / 3 * z1 + 2 / 3 * z2), sq_nonneg (z1 + 2 / 5 * z2), sq_nonneg z2]
  let W : ℝ → ℝ := fun s => Real.exp (s / 2) * V s
  have hW_deriv : ∀ s : ℝ,
      HasDerivAt W
        (Real.exp (s / 2) * ((1 / 2) * V s +
          ∑ i : Fin 3, 2 * (linFlow x₀ s i - 1 / 4) * affineField (linFlow x₀ s) i)) s := by
    intro s
    have hexp : HasDerivAt (fun u => Real.exp (u / 2)) (Real.exp (s / 2) * (1 / 2)) s := by
      have h := (Real.hasDerivAt_exp (s / 2)).comp s ((hasDerivAt_id s).div_const 2)
      simpa [Function.comp_def] using h
    refine (hexp.fun_mul (hV_deriv s)).congr_deriv ?_
    ring
  have hW_anti : Antitone W :=
    antitone_of_deriv_nonpos (fun s => (hW_deriv s).differentiableAt) fun s => by
      rw [(hW_deriv s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hV_ineq s)
  have hV_bound : ∀ s ≥ (0 : ℝ), V s ≤ V 0 * Real.exp (-(s / 2)) := by
    intro s hs
    have hle : W s ≤ W 0 := hW_anti hs
    simp only [W, zero_div, Real.exp_zero, one_mul] at hle
    calc V s = Real.exp (-(s / 2)) * (Real.exp (s / 2) * V s) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(s / 2)) * V 0 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = V 0 * Real.exp (-(s / 2)) := mul_comm _ _
  have hV_tendsto : Tendsto V atTop (𝓝 0) := by
    have hupper : Tendsto (fun s => V 0 * Real.exp (-(s / 2))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => -(s / 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const two_pos)
      have h2 := Real.tendsto_exp_atBot.comp h1
      simpa using h2.const_mul (V 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Eventually.of_forall fun s => Finset.sum_nonneg fun i _ => sq_nonneg _
    · exact eventually_ge_atTop 0 |>.mono fun s hs => hV_bound s hs
  rw [tendsto_pi_nhds]
  intro i
  have hsq : Tendsto (fun s => (linFlow x₀ s i - 1 / 4) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hV_tendsto ?_ ?_
    · exact Eventually.of_forall fun s => sq_nonneg _
    · exact Eventually.of_forall fun s =>
        Finset.single_le_sum (fun j _ => sq_nonneg (linFlow x₀ s j - 1 / 4)) (Finset.mem_univ i)
  have hnorm : Tendsto (fun s => ‖linFlow x₀ s i - xStar i‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun s => Real.sqrt ((linFlow x₀ s i - 1 / 4) ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq
    refine hsqrt.congr fun s => ?_
    simp [xStar, Real.sqrt_sq_eq_abs]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

private lemma exists_forward_solution {x₀ : State} (hx₀ : x₀ ∈ simplex) (hsp : 0 < speed x₀) :
    ∃ x : ℝ → State, IsForwardSolution x₀ x := by
  let φ : ℝ → ℝ := fun u => (speed (linFlow x₀ (max u 0)))⁻¹
  have hφ_pos : ∀ u : ℝ, 0 < φ u := fun u =>
    inv_pos.mpr (speed_linFlow_pos hx₀ hsp (le_max_right u 0))
  have hφ_ge : ∀ u : ℝ, (1 : ℝ) / 2 ≤ φ u := by
    intro u
    have hle := speed_linFlow_le hx₀ (le_max_right u 0)
    have hpos := speed_linFlow_pos hx₀ hsp (le_max_right u 0)
    rw [one_div]
    exact inv_anti₀ hpos hle
  have hlin_cont : Continuous (linFlow x₀) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_linFlow x₀ s).continuousAt
  have hspeed_cont : Continuous speed := by
    unfold speed
    fun_prop
  have hφ_cont : Continuous φ :=
    (hspeed_cont.comp (hlin_cont.comp (continuous_id.max continuous_const))).inv₀ fun u =>
      ne_of_gt (speed_linFlow_pos hx₀ hsp (le_max_right u 0))
  let τ : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, φ u
  have hτ_deriv : ∀ s : ℝ, HasDerivAt τ (φ s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right
      (hφ_cont.intervalIntegrable 0 s)
      (hφ_cont.stronglyMeasurable.stronglyMeasurableAtFilter)
      hφ_cont.continuousAt
  have hτ_zero : τ 0 = 0 := intervalIntegral.integral_same
  have hτ_mono : StrictMono τ :=
    strictMono_of_deriv_pos fun s => by rw [(hτ_deriv s).deriv]; exact hφ_pos s
  have hτ_sub_mono : Monotone (fun s => τ s - s / 2) := by
    apply monotone_of_deriv_nonneg
    · exact fun s => ((hτ_deriv s).fun_sub ((hasDerivAt_id s).div_const 2)).differentiableAt
    · intro s
      have hd : HasDerivAt (fun u => τ u - u / 2) (φ s - 1 / 2) s :=
        (hτ_deriv s).fun_sub ((hasDerivAt_id s).div_const 2)
      rw [hd.deriv]
      linarith [hφ_ge s]
  have hτ_top : Tendsto τ atTop atTop := by
    refine tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun s hs => ?_)
      (tendsto_id.atTop_div_const two_pos)
    have h := hτ_sub_mono hs
    simp only [hτ_zero, zero_div, sub_zero] at h
    dsimp only [id]
    linarith
  have hτ_bot : Tendsto τ atBot atBot := by
    refine tendsto_atBot_mono' atBot (eventually_le_atBot (0 : ℝ) |>.mono fun s hs => ?_)
      (tendsto_id.atBot_div_const two_pos)
    have h := hτ_sub_mono hs
    simp only [hτ_zero, zero_div, sub_zero] at h
    dsimp only [id]
    linarith
  have hτ_cont : Continuous τ :=
    continuous_iff_continuousAt.mpr fun s => (hτ_deriv s).continuousAt
  have hτ_surj : Function.Surjective τ := hτ_cont.surjective hτ_top hτ_bot
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective τ hτ_mono hτ_surj
  let σ : ℝ → ℝ := e.symm
  have hσ_cont : Continuous σ := e.toHomeomorph.symm.continuous
  have hτσ : ∀ t : ℝ, τ (σ t) = t := fun t => e.apply_symm_apply t
  have hσ_zero : σ 0 = 0 := by
    have : τ (σ 0) = τ 0 := by rw [hτσ, hτ_zero]
    exact hτ_mono.injective this
  have hσ_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ σ t := by
    intro t ht
    rw [← hσ_zero]
    exact e.symm.monotone ht
  have hσ_deriv : ∀ t : ℝ, HasDerivAt σ (φ (σ t))⁻¹ t := fun t =>
    HasDerivAt.of_local_left_inverse hσ_cont.continuousAt (hτ_deriv (σ t))
      (ne_of_gt (hφ_pos (σ t))) (Eventually.of_forall hτσ)
  refine ⟨fun t => linFlow x₀ (σ t), ?_, ?_⟩
  · simp [hσ_zero, linFlow_zero]
  · intro t ht
    have hcomp := (hasDerivAt_linFlow x₀ (σ t)).scomp t (hσ_deriv t)
    have hφ_inv : (φ (σ t))⁻¹ = speed (linFlow x₀ (σ t)) := by
      simp [φ, max_eq_left (hσ_nonneg t (Set.mem_Ici.mp ht))]
    rw [hφ_inv] at hcomp
    exact hcomp.hasDerivWithinAt

private lemma forward_solution_tendsto {x₀ : State} (hx₀ : x₀ ∈ simplex) (hsp : 0 < speed x₀)
    {x : ℝ → State} (hx : IsForwardSolution x₀ x) :
    Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨hx0, hxd⟩ := hx
  have hx_cont : ContinuousOn x (Set.Ici 0) :=
    fun t ht => (hxd t ht).continuousWithinAt
  have hspeed_cont : Continuous speed := by
    unfold speed
    fun_prop
  let u : ℝ → ℝ := fun r => speed (x (max r 0))
  have hu_cont : Continuous u :=
    hspeed_cont.comp (hx_cont.comp_continuous (continuous_id.max continuous_const) fun r =>
      le_max_right r 0)
  let S : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, u r
  have hS_deriv : ∀ t : ℝ, HasDerivAt S (u t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (hu_cont.intervalIntegrable 0 t)
      (hu_cont.stronglyMeasurable.stronglyMeasurableAtFilter)
      hu_cont.continuousAt
  have hS_zero : S 0 = 0 := intervalIntegral.integral_same
  have hx_eq : ∀ t ≥ (0 : ℝ), x t = linFlow x₀ (S t) := by
    let w : ℝ → State := fun t => (NormedSpace.exp ((-S t) • L)) (x t - xStar)
    have hw_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt w 0 (Set.Ici 0) t := by
      intro t ht
      have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
      have hnegS : HasDerivAt (fun r => -S r) (-speed (x t)) t := by
        have h := (hS_deriv t).fun_neg
        simpa [u, max_eq_left ht0] using h
      have hexp : HasDerivAt (fun r => NormedSpace.exp ((-S r) • L))
          ((-speed (x t)) • (NormedSpace.exp ((-S t) • L) * L)) t := by
        have h := (hasDerivAt_exp_smul_const L (-S t)).scomp t hnegS
        exact h
      have hxsub : HasDerivWithinAt (fun r => x r - xStar)
          (speed (x t) • L (x t - xStar)) (Set.Ici 0) t := by
        simpa [vectorField, affineField_eq_L] using (hxd t ht).sub_const xStar
      have hclm := hexp.hasDerivWithinAt.clm_apply hxsub
      have hzero :
          ((-speed (x t)) • (NormedSpace.exp ((-S t) • L) * L)) (x t - xStar) +
            (NormedSpace.exp ((-S t) • L)) (speed (x t) • L (x t - xStar)) = 0 := by
        simp [map_smul]
      rwa [hzero] at hclm
    have hw_const : ∀ t ∈ Set.Ici (0 : ℝ), w t = w 0 := by
      intro t ht
      exact Convex.is_const_of_fderivWithin_eq_zero (convex_Ici (0 : ℝ))
        (fun r hr => (hw_deriv r hr).differentiableWithinAt)
        (fun r hr => by
          rw [(hw_deriv r hr).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 r hr)]
          simp)
        ht Set.self_mem_Ici
    intro t ht
    have hwt : (NormedSpace.exp ((-S t) • L)) (x t - xStar) = x₀ - xStar := by
      have := hw_const t ht
      simpa [w, hS_zero, hx0] using this
    have hmul : (NormedSpace.exp (S t • L)) ((NormedSpace.exp ((-S t) • L)) (x t - xStar)) =
        x t - xStar := by
      change (NormedSpace.exp (S t • L) * NormedSpace.exp ((-S t) • L)) (x t - xStar) = _
      rw [exp_mul_exp_neg]
      rfl
    have hsub : x t - xStar = (NormedSpace.exp (S t • L)) (x₀ - xStar) := by
      rw [← hmul, hwt]
    simp only [linFlow]
    abel_nf at hsub ⊢
    rw [← hsub]
    abel
  have hS_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ S t := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₀, ht₀, hSt₀⟩ := hnot
    let B : Set ℝ := Set.Icc 0 t₀ ∩ {r | 0 ≤ S r}
    have hS_cont : Continuous S :=
      continuous_iff_continuousAt.mpr fun t => (hS_deriv t).continuousAt
    have hB_nonempty : B.Nonempty := ⟨0, ⟨le_rfl, ht₀⟩, by simp [hS_zero]⟩
    have hB_closed : IsClosed B := isClosed_Icc.inter (isClosed_le continuous_const hS_cont)
    have hB_bdd : BddAbove B := ⟨t₀, fun _ hr => hr.1.2⟩
    let t₁ := sSup B
    have ht₁_mem : t₁ ∈ B := hB_closed.csSup_mem hB_nonempty hB_bdd
    obtain ⟨⟨ht₁_0, ht₁_t₀⟩, hSt₁_ge⟩ := ht₁_mem
    change 0 ≤ S t₁ at hSt₁_ge
    have ht₁_lt : t₁ < t₀ := by
      rcases eq_or_lt_of_le ht₁_t₀ with heq | hlt
      · rw [heq] at hSt₁_ge; linarith
      · exact hlt
    have hright_neg : ∀ r ∈ Set.Ioc t₁ t₀, S r < 0 := by
      intro r hr
      by_contra hge
      push Not at hge
      have hr_mem : r ∈ B := ⟨⟨ht₁_0.trans hr.1.le, hr.2⟩, hge⟩
      have : r ≤ t₁ := le_csSup hB_bdd hr_mem
      linarith [hr.1]
    have hSt₁_le : S t₁ ≤ 0 := by
      have hlim : Tendsto S (𝓝[>] t₁) (𝓝 (S t₁)) :=
        hS_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto hlim
        (Filter.Eventually.mono (Ioc_mem_nhdsGT ht₁_lt) fun r hr => (hright_neg r hr).le)
    have hSt₁_eq : S t₁ = 0 := le_antisymm hSt₁_le hSt₁_ge
    have hS_deriv_t₁ : HasDerivAt S (speed x₀) t₁ := by
      have hd := hS_deriv t₁
      have hu_eq : u t₁ = speed x₀ := by
        simp [u, max_eq_left ht₁_0, hx_eq t₁ ht₁_0, hSt₁_eq, linFlow_zero]
      rwa [hu_eq] at hd
    obtain ⟨r, hr_Ioc, hr_gt⟩ := exists_gt_of_hasDerivAt_pos_right hS_deriv_t₁ hsp ht₁_lt
    have := hright_neg r hr_Ioc
    linarith
  have hE_mono : MonotoneOn (fun t => Real.exp (S t) - speed x₀ * t) (Set.Ici 0) := by
    have hE_deriv : ∀ t : ℝ,
        HasDerivAt (fun r => Real.exp (S r) - speed x₀ * r)
          (Real.exp (S t) * u t - speed x₀) t := by
      intro t
      have h1 : HasDerivAt (fun r => Real.exp (S r)) (Real.exp (S t) * u t) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (S t)).comp t (hS_deriv t)
      have h2 : HasDerivAt (fun r => speed x₀ * r) (speed x₀) t := by
        simpa using (hasDerivAt_id t).const_mul (speed x₀)
      exact h1.fun_sub h2
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hE_deriv t).continuousAt).continuousOn
    · exact fun t _ => (hE_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
      rw [(hE_deriv t).deriv]
      have hu_eq : u t = speed (linFlow x₀ (S t)) := by
        simp [u, max_eq_left ht0, hx_eq t ht0]
      rw [hu_eq]
      linarith [speed_linFlow_ge hx₀ (hS_nonneg t ht0)]
  have hS_top : Tendsto S atTop atTop := by
    have hlog : Tendsto (fun t : ℝ => Real.log (1 + speed x₀ * t)) atTop atTop := by
      have h1 : Tendsto (fun t : ℝ => 1 + speed x₀ * t) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop hsp)
      exact Real.tendsto_log_atTop.comp h1
    refine tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht => ?_) hlog
    have hle := hE_mono Set.self_mem_Ici ht ht
    simp only [hS_zero, Real.exp_zero, mul_zero, sub_zero] at hle
    have h1 : 1 + speed x₀ * t ≤ Real.exp (S t) := by linarith
    have hpos : 0 < 1 + speed x₀ * t := by nlinarith
    exact (Real.log_le_iff_le_exp hpos).mpr h1
  have hcomp : Tendsto (fun t => linFlow x₀ (S t)) atTop (𝓝 xStar) :=
    (tendsto_linFlow x₀).comp hS_top
  exact hcomp.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht => (hx_eq t ht).symm)

end OMA.P_mo_485056

theorem OMA.solution : type_of% @OMA.S_mo_485056.main := by
  intro x₀ hx₀ hsp
  exact ⟨OMA.P_mo_485056.exists_forward_solution hx₀ hsp,
    fun _ hx => OMA.P_mo_485056.forward_solution_tendsto hx₀ hsp hx⟩
