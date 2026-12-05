import OMAStatements.S_mo_231626
import Mathlib

open OMA.S_mo_231626
open scoped ContDiff

noncomputable section

private lemma contDiff_dx {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dx f) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp h1

private lemma contDiff_dy {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dy f) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp h1

private lemma hasDerivAt_x {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x y : ℝ) :
    HasDerivAt (fun t => f (t, y)) (dx f (x, y)) x := by
  have hdiff : HasFDerivAt f (fderiv ℝ f (x, y)) (x, y) :=
    ((contDiff_infty_iff_fderiv.mp hf).1 (x, y)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact hdiff.comp_hasDerivAt x hline

private lemma hasDerivAt_y {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x y : ℝ) :
    HasDerivAt (fun t => f (x, t)) (dy f (x, y)) y := by
  have hdiff : HasFDerivAt f (fderiv ℝ f (x, y)) (x, y) :=
    ((contDiff_infty_iff_fderiv.mp hf).1 (x, y)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact hdiff.comp_hasDerivAt y hline

private lemma dx_dy_eq_dy_dx {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    dx (dy f) p = dy (dx f) p := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hf).2).1 p
  have h1 : HasFDerivAt (dy f)
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p hf'.hasFDerivAt
  have h2 : HasFDerivAt (dx f)
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p hf'.hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ f p :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
  change fderiv ℝ (dy f) p (1, 0) = fderiv ℝ (dx f) p (0, 1)
  rw [h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hsymm.eq (1, 0) (0, 1)

private lemma eq_of_hasDerivAt_zero_Icc {g : ℝ → ℝ} {c d : ℝ}
    (hg : ∀ t ∈ Set.Icc c d, HasDerivAt g 0 t) :
    ∀ t₁ ∈ Set.Icc c d, ∀ t₂ ∈ Set.Icc c d, g t₁ = g t₂ := by
  have hle : ∀ t₁ ∈ Set.Icc c d, ∀ t₂ ∈ Set.Icc c d, t₁ < t₂ → g t₁ = g t₂ := by
    intro t₁ ht₁ t₂ ht₂ hlt
    have hcont : ContinuousOn g (Set.Icc t₁ t₂) := fun t ht =>
      (hg t ⟨le_trans ht₁.1 ht.1, le_trans ht.2 ht₂.2⟩).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt g 0 t := fun t ht =>
      hg t ⟨le_trans ht₁.1 (le_of_lt ht.1), le_trans (le_of_lt ht.2) ht₂.2⟩
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hlt hcont hderiv
    have hsub : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    have hnum : g t₂ - g t₁ = 0 := by
      have := (div_eq_zero_iff.mp hξ.symm).resolve_right hsub
      exact this
    linarith
  intro t₁ ht₁ t₂ ht₂
  rcases lt_trichotomy t₁ t₂ with h | rfl | h
  · exact hle t₁ ht₁ t₂ ht₂ h
  · rfl
  · exact (hle t₂ ht₂ t₁ ht₁ h).symm

private lemma dx_sub_affine {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (γ α β : ℝ) :
    dx (fun p : ℝ × ℝ => H p - (γ + α * p.1 + β * p.2)) = fun p => dx H p - α := by
  ext p
  have h1 := hasDerivAt_x hH p.1 p.2
  have h2 : HasDerivAt (fun t : ℝ => γ + α * t + β * p.2) α p.1 := by
    have ha : HasDerivAt (fun t : ℝ => α * t) (α * 1) p.1 :=
      (hasDerivAt_id p.1).const_mul α
    have hsum : HasDerivAt (fun t : ℝ => γ + α * t + β * p.2) (0 + α * 1 + 0) p.1 :=
      ((hasDerivAt_const p.1 γ).add ha).add (hasDerivAt_const p.1 (β * p.2))
    convert hsum using 1
    ring
  have hsub := h1.sub h2
  have hL : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ + α * q.1 + β * q.2) := by
    fun_prop
  have hu := hasDerivAt_x (hH.sub hL) p.1 p.2
  exact hu.unique hsub

private lemma dy_sub_affine {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (γ α β : ℝ) :
    dy (fun p : ℝ × ℝ => H p - (γ + α * p.1 + β * p.2)) = fun p => dy H p - β := by
  ext p
  have h1 := hasDerivAt_y hH p.1 p.2
  have h2 : HasDerivAt (fun t : ℝ => γ + α * p.1 + β * t) β p.2 := by
    have hb : HasDerivAt (fun t : ℝ => β * t) (β * 1) p.2 :=
      (hasDerivAt_id p.2).const_mul β
    have hsum : HasDerivAt (fun t : ℝ => γ + α * p.1 + β * t) (0 + β * 1) p.2 :=
      (hasDerivAt_const p.2 (γ + α * p.1)).add hb
    convert hsum using 1
    ring
  have hsub := h1.sub h2
  have hL : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ + α * q.1 + β * q.2) := by
    fun_prop
  have hu := hasDerivAt_y (hH.sub hL) p.1 p.2
  exact hu.unique hsub

private lemma dx_sub_const {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    dx (fun p => f p - c) = dx f := by
  ext p
  have h1 := hasDerivAt_x hf p.1 p.2
  have h2 := h1.sub (hasDerivAt_const p.1 c)
  have h3 := hasDerivAt_x (hf.sub (contDiff_const (c := c))) p.1 p.2
  simpa using h3.unique h2

private lemma dy_sub_const {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    dy (fun p => f p - c) = dy f := by
  ext p
  have h1 := hasDerivAt_y hf p.1 p.2
  have h2 := h1.sub (hasDerivAt_const p.2 c)
  have h3 := hasDerivAt_y (hf.sub (contDiff_const (c := c))) p.1 p.2
  simpa using h3.unique h2

private lemma ibp_x_zero {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {a : ℝ} (y : ℝ) (hba : f (a, y) = 0) (hbna : f (-a, y) = 0) :
    ∫ x in (-a)..a, f (x, y) * dx g (x, y) =
      -(∫ x in (-a)..a, dx f (x, y) * g (x, y)) := by
  have hu : ∀ x ∈ Set.uIcc (-a) a, HasDerivAt (fun t => f (t, y)) (dx f (x, y)) x :=
    fun x _ => hasDerivAt_x hf x y
  have hv : ∀ x ∈ Set.uIcc (-a) a, HasDerivAt (fun t => g (t, y)) (dx g (x, y)) x :=
    fun x _ => hasDerivAt_x hg x y
  have hu' : IntervalIntegrable (fun x => dx f (x, y)) MeasureTheory.volume (-a) a :=
    ((contDiff_dx hf).continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun x => dx g (x, y)) MeasureTheory.volume (-a) a :=
    ((contDiff_dx hg).continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  rw [hba, hbna] at h
  linarith

private lemma ibp_y_zero {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {b : ℝ} (x : ℝ) (hbb : f (x, b) = 0) (hbnb : f (x, -b) = 0) :
    ∫ y in (-b)..b, f (x, y) * dy g (x, y) =
      -(∫ y in (-b)..b, dy f (x, y) * g (x, y)) := by
  have hu : ∀ y ∈ Set.uIcc (-b) b, HasDerivAt (fun t => f (x, t)) (dy f (x, y)) y :=
    fun y _ => hasDerivAt_y hf x y
  have hv : ∀ y ∈ Set.uIcc (-b) b, HasDerivAt (fun t => g (x, t)) (dy g (x, y)) y :=
    fun y _ => hasDerivAt_y hg x y
  have hu' : IntervalIntegrable (fun y => dy f (x, y)) MeasureTheory.volume (-b) b :=
    ((contDiff_dy hf).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun y => dy g (x, y)) MeasureTheory.volume (-b) b :=
    ((contDiff_dy hg).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  rw [hbb, hbnb] at h
  linarith

private lemma swap_rect {F : ℝ × ℝ → ℝ} (hF : Continuous F) (a b : ℝ) :
    ∫ y in (-b)..b, ∫ x in (-a)..a, F (x, y) =
      ∫ x in (-a)..a, ∫ y in (-b)..b, F (x, y) := by
  have hint : MeasureTheory.IntegrableOn (Function.uncurry fun y x => F (x, y))
      (Set.uIoc (-b) b ×ˢ Set.uIoc (-a) a) := by
    have hcont : Continuous (Function.uncurry fun y x => F (x, y)) :=
      hF.comp (continuous_snd.prodMk continuous_fst)
    have hcomp : IsCompact (Set.uIcc (-b) b ×ˢ Set.uIcc (-a) a) :=
      isCompact_uIcc.prod isCompact_uIcc
    exact (hcont.continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  exact MeasureTheory.intervalIntegral_intervalIntegral_swap hint

private lemma eq_zero_of_double_integral_eq_zero {F : ℝ × ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hF : Continuous F)
    (hnn : ∀ p, 0 ≤ F p)
    (hint : ∫ y in (-b)..b, ∫ x in (-a)..a, F (x, y) = 0) :
    ∀ p ∈ Set.Icc (-a) a ×ˢ Set.Icc (-b) b, F p = 0 := by
  intro p hp
  by_contra hne
  have hpos : 0 < F p := lt_of_le_of_ne (hnn p) (Ne.symm hne)
  have hinner_pos : 0 < ∫ x in (-a)..a, F (x, p.2) := by
    apply intervalIntegral.integral_pos (by linarith)
    · exact (hF.comp (continuous_id.prodMk continuous_const)).continuousOn
    · intro x _; exact hnn (x, p.2)
    · exact ⟨p.1, hp.1, hpos⟩
  have houter_cont : Continuous (fun y => ∫ x in (-a)..a, F (x, y)) := by
    have hcu : Continuous (Function.uncurry fun y x => F (x, y)) :=
      hF.comp (continuous_snd.prodMk continuous_fst)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcu (-a) a
  have houter_pos : 0 < ∫ y in (-b)..b, ∫ x in (-a)..a, F (x, y) := by
    apply intervalIntegral.integral_pos (by linarith)
    · exact houter_cont.continuousOn
    · intro y _
      exact intervalIntegral.integral_nonneg (by linarith) (fun x _ => hnn (x, y))
    · exact ⟨p.2, hp.2, hinner_pos⟩
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_231626.main := by
  intro a b H ha hb hH hbih hS1 hS2 hS3 hS4
  -- Define u(x, y) = H(x, y) - (γ + α * x + β * y) anchored at (a, b)
  let α : ℝ := dx H (a, b)
  let β : ℝ := dy H (a, b)
  let γ : ℝ := H (a, b) - α * a - β * b
  let L : ℝ × ℝ → ℝ := fun p => γ + α * p.1 + β * p.2
  let u : ℝ × ℝ → ℝ := fun p => H p - L p
  have hL : ContDiff ℝ ∞ L := by fun_prop
  have hu : ContDiff ℝ ∞ u := hH.sub hL
  have hdx_u : dx u = fun p => dx H p - α := dx_sub_affine hH γ α β
  have hdy_u : dy u = fun p => dy H p - β := dy_sub_affine hH γ α β
  have hdx2_u : dx (dx u) = dx (dx H) := by
    rw [hdx_u]; exact dx_sub_const (contDiff_dx hH) α
  have hdy2_u : dy (dy u) = dy (dy H) := by
    rw [hdy_u]; exact dy_sub_const (contDiff_dy hH) β
  have hdxdy_u : dx (dy u) = dx (dy H) := by
    rw [hdy_u]; exact dx_sub_const (contDiff_dy hH) β
  have hdydx_u : dy (dx u) = dx (dy H) := by
    ext p
    rw [← dx_dy_eq_dy_dx hu p, hdxdy_u]
  have hbih_u : biharmonic u = biharmonic H := by
    ext p
    unfold biharmonic
    rw [hdx2_u, hdy2_u]
  -- Values at (a, b)
  have hu_ab : u (a, b) = 0 := by simp [u, L, γ]; ring
  have hdxu_ab : dx u (a, b) = 0 := by simp [hdx_u, α]
  have hdyu_ab : dy u (a, b) = 0 := by simp [hdy_u, β]
  have ha_mem : a ∈ Set.Icc (-a) a := ⟨by linarith, le_rfl⟩
  have hna_mem : -a ∈ Set.Icc (-a) a := ⟨le_rfl, by linarith⟩
  have hb_mem : b ∈ Set.Icc (-b) b := ⟨by linarith, le_rfl⟩
  have hnb_mem : -b ∈ Set.Icc (-b) b := ⟨le_rfl, by linarith⟩
  -- Propagate along S₁ (x = a, y ∈ [-b, b])
  have hdyu_S1 : ∀ y ∈ Set.Icc (-b) b, dy u (a, y) = 0 := by
    intro y hy
    have hconst := eq_of_hasDerivAt_zero_Icc (g := fun t => dy u (a, t)) (c := -b) (d := b)
      (fun t ht => by
        have h := hasDerivAt_y (contDiff_dy hu) a t
        rw [hdy2_u, (hS1 t ht).1] at h
        exact h)
    rw [hconst y hy b hb_mem, hdyu_ab]
  have hdxu_S1 : ∀ y ∈ Set.Icc (-b) b, dx u (a, y) = 0 := by
    intro y hy
    have hconst := eq_of_hasDerivAt_zero_Icc (g := fun t => dx u (a, t)) (c := -b) (d := b)
      (fun t ht => by
        have h := hasDerivAt_y (contDiff_dx hu) a t
        rw [hdydx_u, (hS1 t ht).2] at h
        exact h)
    rw [hconst y hy b hb_mem, hdxu_ab]
  have hu_S1 : ∀ y ∈ Set.Icc (-b) b, u (a, y) = 0 := by
    intro y hy
    have hconst := eq_of_hasDerivAt_zero_Icc (g := fun t => u (a, t)) (c := -b) (d := b)
      (fun t ht => by
        have h := hasDerivAt_y hu a t
        rw [hdyu_S1 t ht] at h
        exact h)
    rw [hconst y hy b hb_mem, hu_ab]
  -- Propagate along S₃ (x ∈ [-a, a], y = b)
  have hdxu_S3 : ∀ x ∈ Set.Icc (-a) a, dx u (x, b) = 0 := by
    intro x hx
    have hconst := eq_of_hasDerivAt_zero_Icc (g := fun t => dx u (t, b)) (c := -a) (d := a)
      (fun t ht => by
        have h := hasDerivAt_x (contDiff_dx hu) t b
        rw [hdx2_u, (hS3 t ht).1] at h
        exact h)
    rw [hconst x hx a ha_mem, hdxu_ab]
  have hdyu_S3 : ∀ x ∈ Set.Icc (-a) a, dy u (x, b) = 0 := by
    intro x hx
    have hconst := eq_of_hasDerivAt_zero_Icc (g := fun t => dy u (t, b)) (c := -a) (d := a)
      (fun t ht => by
        have h := hasDerivAt_x (contDiff_dy hu) t b
        rw [hdxdy_u, (hS3 t ht).2] at h
        exact h)
    rw [hconst x hx a ha_mem, hdyu_ab]
  have hu_S3 : ∀ x ∈ Set.Icc (-a) a, u (x, b) = 0 := by
    intro x hx
    have hconst := eq_of_hasDerivAt_zero_Icc (g := fun t => u (t, b)) (c := -a) (d := a)
      (fun t ht => by
        have h := hasDerivAt_x hu t b
        rw [hdxu_S3 t ht] at h
        exact h)
    rw [hconst x hx a ha_mem, hu_ab]
  -- Propagate along S₄ (x ∈ [-a, a], y = -b) from (a, -b) ∈ S₁
  have hdxu_S4 : ∀ x ∈ Set.Icc (-a) a, dx u (x, -b) = 0 := by
    intro x hx
    have hconst := eq_of_hasDerivAt_zero_Icc (g := fun t => dx u (t, -b)) (c := -a) (d := a)
      (fun t ht => by
        have h := hasDerivAt_x (contDiff_dx hu) t (-b)
        rw [hdx2_u, (hS4 t ht).1] at h
        exact h)
    rw [hconst x hx a ha_mem, hdxu_S1 (-b) hnb_mem]
  have hdyu_S4 : ∀ x ∈ Set.Icc (-a) a, dy u (x, -b) = 0 := by
    intro x hx
    have hconst := eq_of_hasDerivAt_zero_Icc (g := fun t => dy u (t, -b)) (c := -a) (d := a)
      (fun t ht => by
        have h := hasDerivAt_x (contDiff_dy hu) t (-b)
        rw [hdxdy_u, (hS4 t ht).2] at h
        exact h)
    rw [hconst x hx a ha_mem, hdyu_S1 (-b) hnb_mem]
  have hu_S4 : ∀ x ∈ Set.Icc (-a) a, u (x, -b) = 0 := by
    intro x hx
    have hconst := eq_of_hasDerivAt_zero_Icc (g := fun t => u (t, -b)) (c := -a) (d := a)
      (fun t ht => by
        have h := hasDerivAt_x hu t (-b)
        rw [hdxu_S4 t ht] at h
        exact h)
    rw [hconst x hx a ha_mem, hu_S1 (-b) hnb_mem]
  -- Propagate along S₂ (x = -a, y ∈ [-b, b]) from (-a, b) ∈ S₃
  have hdyu_S2 : ∀ y ∈ Set.Icc (-b) b, dy u (-a, y) = 0 := by
    intro y hy
    have hconst := eq_of_hasDerivAt_zero_Icc (g := fun t => dy u (-a, t)) (c := -b) (d := b)
      (fun t ht => by
        have h := hasDerivAt_y (contDiff_dy hu) (-a) t
        rw [hdy2_u, (hS2 t ht).1] at h
        exact h)
    rw [hconst y hy b hb_mem, hdyu_S3 (-a) hna_mem]
  have hdxu_S2 : ∀ y ∈ Set.Icc (-b) b, dx u (-a, y) = 0 := by
    intro y hy
    have hconst := eq_of_hasDerivAt_zero_Icc (g := fun t => dx u (-a, t)) (c := -b) (d := b)
      (fun t ht => by
        have h := hasDerivAt_y (contDiff_dx hu) (-a) t
        rw [hdydx_u, (hS2 t ht).2] at h
        exact h)
    rw [hconst y hy b hb_mem, hdxu_S3 (-a) hna_mem]
  have hu_S2 : ∀ y ∈ Set.Icc (-b) b, u (-a, y) = 0 := by
    intro y hy
    have hconst := eq_of_hasDerivAt_zero_Icc (g := fun t => u (-a, t)) (c := -b) (d := b)
      (fun t ht => by
        have h := hasDerivAt_y hu (-a) t
        rw [hdyu_S2 t ht] at h
        exact h)
    rw [hconst y hy b hb_mem, hu_S3 (-a) hna_mem]
  -- Smoothness of derivatives of u
  have hu_x : ContDiff ℝ ∞ (dx u) := contDiff_dx hu
  have hu_y : ContDiff ℝ ∞ (dy u) := contDiff_dy hu
  have hu_xx : ContDiff ℝ ∞ (dx (dx u)) := contDiff_dx hu_x
  have hu_xy : ContDiff ℝ ∞ (dx (dy u)) := contDiff_dx hu_y
  have hu_yy : ContDiff ℝ ∞ (dy (dy u)) := contDiff_dy hu_y
  have hu_xxx : ContDiff ℝ ∞ (dx (dx (dx u))) := contDiff_dx hu_xx
  have hu_xyy : ContDiff ℝ ∞ (dx (dy (dy u))) := contDiff_dx hu_yy
  have hu_yyy : ContDiff ℝ ∞ (dy (dy (dy u))) := contDiff_dy hu_yy
  have hu_xxxx : ContDiff ℝ ∞ (dx (dx (dx (dx u)))) := contDiff_dx hu_xxx
  have hu_xxyy : ContDiff ℝ ∞ (dx (dx (dy (dy u)))) := contDiff_dx hu_xyy
  have hu_yyyy : ContDiff ℝ ∞ (dy (dy (dy (dy u)))) := contDiff_dy hu_yyy
  -- biharmonic u = 0 on the closed rectangle [-a, a] × [-b, b] by continuity
  have hbih_cont : Continuous (biharmonic u) := by
    unfold biharmonic
    exact (hu_xxxx.continuous.add (continuous_const.mul hu_xxyy.continuous)).add hu_yyyy.continuous
  have hbih_closed : ∀ p ∈ Set.Icc (-a) a ×ˢ Set.Icc (-b) b, biharmonic u p = 0 := by
    have hcl : closure (Set.Ioo (-a) a ×ˢ Set.Ioo (-b) b) = Set.Icc (-a) a ×ˢ Set.Icc (-b) b := by
      rw [closure_prod_eq, closure_Ioo (by linarith), closure_Ioo (by linarith)]
    intro p hp
    have heq : Set.EqOn (biharmonic u) (fun _ => (0 : ℝ)) (Set.Ioo (-a) a ×ˢ Set.Ioo (-b) b) := by
      intro q hq
      rw [hbih_u]
      exact hbih q hq
    exact heq.closure hbih_cont continuous_const (hcl ▸ hp)
  -- Double integral of u * biharmonic u is 0
  have hint_zero : ∫ y in (-b)..b, ∫ x in (-a)..a, u (x, y) * biharmonic u (x, y) = 0 := by
    have hinner : ∀ y ∈ Set.uIcc (-b) b, ∫ x in (-a)..a, u (x, y) * biharmonic u (x, y) = 0 := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      have hcongr : Set.EqOn (fun x => u (x, y) * biharmonic u (x, y)) (fun _ => (0 : ℝ))
          (Set.uIcc (-a) a) := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        simp [hbih_closed (x, y) ⟨hx, hy⟩]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_zero]
  -- Term 1: ∫∫ u * ∂ₓ⁴ u = ∫∫ (∂ₓ² u)²
  have hT1 : ∫ y in (-b)..b, ∫ x in (-a)..a, u (x, y) * dx (dx (dx (dx u))) (x, y) =
      ∫ y in (-b)..b, ∫ x in (-a)..a, (dx (dx u) (x, y)) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp only
    rw [Set.uIcc_of_le (by linarith)] at hy
    rw [ibp_x_zero hu hu_xxx y (hu_S1 y hy) (hu_S2 y hy)]
    rw [ibp_x_zero hu_x hu_xx y (hdxu_S1 y hy) (hdxu_S2 y hy)]
    simp only [neg_neg, sq]
  -- Term 3: ∫∫ u * ∂ᵧ⁴ u = ∫∫ (∂ᵧ² u)²
  have hT3 : ∫ y in (-b)..b, ∫ x in (-a)..a, u (x, y) * dy (dy (dy (dy u))) (x, y) =
      ∫ y in (-b)..b, ∫ x in (-a)..a, (dy (dy u) (x, y)) ^ 2 := by
    rw [swap_rect (F := fun p => u p * dy (dy (dy (dy u))) p) (hu.continuous.mul hu_yyyy.continuous) a b]
    rw [swap_rect (F := fun p => (dy (dy u) p) ^ 2) (hu_yy.continuous.pow 2) a b]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [ibp_y_zero hu hu_yyy x (hu_S3 x hx) (hu_S4 x hx)]
    rw [ibp_y_zero hu_y hu_yy x (hdyu_S3 x hx) (hdyu_S4 x hx)]
    simp only [neg_neg, sq]
  -- Term 2: ∫∫ u * ∂ₓ² ∂ᵧ² u = ∫∫ (∂ₓ ∂ᵧ u)²
  have hT2 : ∫ y in (-b)..b, ∫ x in (-a)..a, u (x, y) * dx (dx (dy (dy u))) (x, y) =
      ∫ y in (-b)..b, ∫ x in (-a)..a, (dx (dy u) (x, y)) ^ 2 := by
    have hstep1 : ∫ y in (-b)..b, ∫ x in (-a)..a, u (x, y) * dx (dx (dy (dy u))) (x, y) =
        ∫ y in (-b)..b, -(∫ x in (-a)..a, dx u (x, y) * dx (dy (dy u)) (x, y)) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      exact ibp_x_zero hu hu_xyy y (hu_S1 y hy) (hu_S2 y hy)
    rw [hstep1, intervalIntegral.integral_neg]
    have hcomm : dx (dy (dy u)) = dy (dx (dy u)) := by
      ext p; exact dx_dy_eq_dy_dx hu_y p
    rw [hcomm]
    rw [swap_rect (F := fun p => dx u p * dy (dx (dy u)) p)
        (hu_x.continuous.mul (contDiff_dy hu_xy).continuous) a b]
    have hstep2 : ∫ x in (-a)..a, ∫ y in (-b)..b, dx u (x, y) * dy (dx (dy u)) (x, y) =
        ∫ x in (-a)..a, -(∫ y in (-b)..b, dy (dx u) (x, y) * dx (dy u) (x, y)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact ibp_y_zero hu_x hu_xy x (hdxu_S3 x hx) (hdxu_S4 x hx)
    rw [hstep2, intervalIntegral.integral_neg, neg_neg]
    have hcomm2 : ∀ p, dy (dx u) p * dx (dy u) p = (dx (dy u) p) ^ 2 := by
      intro p
      rw [← dx_dy_eq_dy_dx hu p, sq]
    simp_rw [hcomm2]
    exact (swap_rect (F := fun p => (dx (dy u) p) ^ 2) (hu_xy.continuous.pow 2) a b).symm
  -- Combine Terms 1, 2, 3
  have hsum_eq :
      ∫ y in (-b)..b, ∫ x in (-a)..a,
        ((dx (dx u) (x, y)) ^ 2 + 2 * (dx (dy u) (x, y)) ^ 2 + (dy (dy u) (x, y)) ^ 2) = 0 := by
    have hsplit : ∀ f₁ f₂ f₃ : ℝ × ℝ → ℝ,
        Continuous f₁ → Continuous f₂ → Continuous f₃ →
        ∫ y in (-b)..b, ∫ x in (-a)..a, (f₁ (x, y) + 2 * f₂ (x, y) + f₃ (x, y)) =
          (∫ y in (-b)..b, ∫ x in (-a)..a, f₁ (x, y)) +
          2 * (∫ y in (-b)..b, ∫ x in (-a)..a, f₂ (x, y)) +
          (∫ y in (-b)..b, ∫ x in (-a)..a, f₃ (x, y)) := by
      intro f₁ f₂ f₃ hf₁ hf₂ hf₃
      have hint_x (g : ℝ × ℝ → ℝ) (hg : Continuous g) (y : ℝ) :
          IntervalIntegrable (fun x => g (x, y)) MeasureTheory.volume (-a) a :=
        (hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      have hint_y (g : ℝ × ℝ → ℝ) (hg : Continuous g) :
          IntervalIntegrable (fun y => ∫ x in (-a)..a, g (x, y)) MeasureTheory.volume (-b) b := by
        have hcu : Continuous (Function.uncurry fun y x => g (x, y)) :=
          hg.comp (continuous_snd.prodMk continuous_fst)
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcu (-a) a).intervalIntegrable _ _
      have hinner : ∀ y, ∫ x in (-a)..a, (f₁ (x, y) + 2 * f₂ (x, y) + f₃ (x, y)) =
          (∫ x in (-a)..a, f₁ (x, y)) + 2 * (∫ x in (-a)..a, f₂ (x, y)) +
          (∫ x in (-a)..a, f₃ (x, y)) := by
        intro y
        rw [intervalIntegral.integral_add
            ((hint_x f₁ hf₁ y).add ((hint_x f₂ hf₂ y).const_mul 2)) (hint_x f₃ hf₃ y)]
        rw [intervalIntegral.integral_add (hint_x f₁ hf₁ y) ((hint_x f₂ hf₂ y).const_mul 2)]
        rw [intervalIntegral.integral_const_mul]
      simp_rw [hinner]
      rw [intervalIntegral.integral_add
          ((hint_y f₁ hf₁).add ((hint_y f₂ hf₂).const_mul 2)) (hint_y f₃ hf₃)]
      rw [intervalIntegral.integral_add (hint_y f₁ hf₁) ((hint_y f₂ hf₂).const_mul 2)]
      rw [intervalIntegral.integral_const_mul]
    have hL1 := hsplit
      (fun p => (dx (dx u) p) ^ 2)
      (fun p => (dx (dy u) p) ^ 2)
      (fun p => (dy (dy u) p) ^ 2)
      (hu_xx.continuous.pow 2) (hu_xy.continuous.pow 2) (hu_yy.continuous.pow 2)
    have hL2 := hsplit
      (fun p => u p * dx (dx (dx (dx u))) p)
      (fun p => u p * dx (dx (dy (dy u))) p)
      (fun p => u p * dy (dy (dy (dy u))) p)
      (hu.continuous.mul hu_xxxx.continuous)
      (hu.continuous.mul hu_xxyy.continuous)
      (hu.continuous.mul hu_yyyy.continuous)
    have hring : ∀ x y, u (x, y) * dx (dx (dx (dx u))) (x, y) +
        2 * (u (x, y) * dx (dx (dy (dy u))) (x, y)) +
        u (x, y) * dy (dy (dy (dy u))) (x, y) = u (x, y) * biharmonic u (x, y) := fun x y => by
      unfold biharmonic; ring
    rw [hL1, ← hT1, ← hT2, ← hT3, ← hL2]
    simp_rw [hring]
    exact hint_zero
  -- Conclude pointwise vanishing on Ω
  let E : ℝ × ℝ → ℝ := fun p =>
    (dx (dx u) p) ^ 2 + 2 * (dx (dy u) p) ^ 2 + (dy (dy u) p) ^ 2
  have hE_cont : Continuous E :=
    ((hu_xx.continuous.pow 2).add (continuous_const.mul (hu_xy.continuous.pow 2))).add
      (hu_yy.continuous.pow 2)
  have hE_nn : ∀ p, 0 ≤ E p := fun p => by
    dsimp only [E]; positivity
  have hE_zero := eq_zero_of_double_integral_eq_zero ha hb hE_cont hE_nn hsum_eq
  intro p hp
  have hp_cl : p ∈ Set.Icc (-a) a ×ˢ Set.Icc (-b) b :=
    ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩
  have hEp : (dx (dx u) p) ^ 2 + 2 * (dx (dy u) p) ^ 2 + (dy (dy u) p) ^ 2 = 0 :=
    hE_zero p hp_cl
  rw [← hdx2_u, ← hdy2_u, ← hdxdy_u]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (dx (dx u) p), sq_nonneg (dx (dy u) p), sq_nonneg (dy (dy u) p)]
  · nlinarith [sq_nonneg (dx (dx u) p), sq_nonneg (dx (dy u) p), sq_nonneg (dy (dy u) p)]
  · nlinarith [sq_nonneg (dx (dx u) p), sq_nonneg (dx (dy u) p), sq_nonneg (dy (dy u) p)]

end
