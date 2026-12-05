import OMAStatements.S_mo_435068
import Mathlib

open Set Filter Topology

theorem OMA.antiOn {f f' : ℝ → ℝ} {S : Set ℝ} {c d : ℝ} (hS : Icc c d ⊆ S)
    (hf : ∀ x ∈ Icc c d, HasDerivWithinAt f (f' x) S x)
    (h0 : ∀ x ∈ Ioo c d, f' x ≤ 0) : AntitoneOn f (Icc c d) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c d)
  · intro x hx; exact (hf x hx).continuousWithinAt.mono hS
  · intro x hx
    rw [interior_Icc] at hx ⊢
    exact (hf x (Ioo_subset_Icc_self hx)).mono (Ioo_subset_Icc_self.trans hS)
  · intro x hx; rw [interior_Icc] at hx; exact h0 x hx

theorem OMA.slopeRight {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b)
    (h : HasDerivWithinAt f f' (Icc a b) a) :
    Tendsto (fun y => (f y - f a) / (y - a)) (𝓝[>] a) (𝓝 f') := by
  have h1 : HasDerivWithinAt f f' (Ioi a) a := h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hab)
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi a) (lt_irrefl a)).mp h1
  refine h2.congr (fun y => ?_)
  rw [slope_def_field]

theorem OMA.slopeLeft {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b)
    (h : HasDerivWithinAt f f' (Icc a b) b) :
    Tendsto (fun y => (f y - f b) / (y - b)) (𝓝[<] b) (𝓝 f') := by
  have h1 : HasDerivWithinAt f f' (Iio b) b := h.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hab)
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio b) (lt_irrefl b)).mp h1
  refine h2.congr (fun y => ?_)
  rw [slope_def_field]

theorem OMA.mul_deriv {f g : ℝ → ℝ} {f' g' x : ℝ} {s : Set ℝ} (hf : HasDerivWithinAt f f' s x)
    (hg : HasDerivWithinAt g g' s x) :
    HasDerivWithinAt (fun y => f y * g y) (f' * g x + f x * g') s x := hf.mul hg

theorem OMA.sq_deriv {f : ℝ → ℝ} {f' x : ℝ} {s : Set ℝ} (h : HasDerivWithinAt f f' s x) :
    HasDerivWithinAt (fun y => f y ^ 2) (2 * f x * f') s x := by
  have e : (fun y => f y ^ 2) = (fun y => f y * f y) := by funext y; ring
  rw [e]
  exact (OMA.mul_deriv h h).congr_deriv (by ring)

theorem OMA.key_ineq (P D Q M : ℝ) (hM0 : 0 ≤ M) (h1 : -M ≤ Q) (h2 : Q ≤ M) :
    2 * P * D + 2 * D * (Q * P) - (2 + 2 * M) * (P ^ 2 + D ^ 2) ≤ 0 := by
  rcases le_or_gt 0 Q with hQ0 | hQ0
  · nlinarith [mul_nonneg hQ0 (sq_nonneg (P - D)), sq_nonneg (P - D),
      mul_nonneg (sub_nonneg.2 h2) (add_nonneg (sq_nonneg P) (sq_nonneg D)),
      mul_nonneg hM0 (add_nonneg (sq_nonneg P) (sq_nonneg D)), sq_nonneg P, sq_nonneg D]
  · nlinarith [mul_nonneg (neg_nonneg.2 hQ0.le) (sq_nonneg (P + D)), sq_nonneg (P - D),
      mul_nonneg (by linarith : (0:ℝ) ≤ M + Q) (add_nonneg (sq_nonneg P) (sq_nonneg D)),
      mul_nonneg hM0 (add_nonneg (sq_nonneg P) (sq_nonneg D)), sq_nonneg P, sq_nonneg D]

theorem OMA.solution : type_of% @OMA.S_mo_435068.main := by
  refine ⟨1, one_pos, ?_⟩
  intro ε hε _ u du v dv hu1 hu2 hv1 hv2 hpos hd
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_refl _, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_refl _⟩
  have hε2 : ε ^ 2 ≠ 0 := by positivity
  have hu : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt u (du x) (Icc (-1 : ℝ) 1) x :=
    fun x hx => (hd x hx).1
  have hdu : ∀ x ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt du (u x * (u x ^ 2 - 1) / ε ^ 2) (Icc (-1 : ℝ) 1) x :=
    fun x hx => (hd x hx).2.1
  have hv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt v (dv x) (Icc (-1 : ℝ) 1) x :=
    fun x hx => (hd x hx).2.2.1
  have hdv : ∀ x ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt dv ((3 * u x ^ 2 - 1) * v x / ε ^ 2) (Icc (-1 : ℝ) 1) x :=
    fun x hx => (hd x hx).2.2.2
  have hEd : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt
      (fun y => ε ^ 2 * du y ^ 2 - (u y ^ 2 - 1) ^ 2 / 2) 0 (Icc (-1 : ℝ) 1) x := by
    intro x hx
    have h1 := (OMA.sq_deriv (hdu x hx)).const_mul (ε ^ 2)
    have h2 := ((OMA.sq_deriv ((OMA.sq_deriv (hu x hx)).sub_const 1))).div_const 2
    refine (h1.sub h2).congr_deriv ?_
    field_simp
    ring
  have hEc : ∀ x ∈ Icc (-1 : ℝ) 1, ε ^ 2 * du x ^ 2 - (u x ^ 2 - 1) ^ 2 / 2
      = ε ^ 2 * du (-1) ^ 2 - (u (-1) ^ 2 - 1) ^ 2 / 2 := by
    intro x hx
    have hsub : Icc (-1 : ℝ) x ⊆ Icc (-1 : ℝ) 1 := fun y hy => ⟨hy.1, hy.2.trans hx.2⟩
    have ha := OMA.antiOn hsub (fun y hy => hEd y (hsub hy)) (fun _ _ => le_refl (0:ℝ))
    have hb := OMA.antiOn (f := fun y => -(ε ^ 2 * du y ^ 2 - (u y ^ 2 - 1) ^ 2 / 2))
      (f' := fun _ => -0) hsub (fun y hy => (hEd y (hsub hy)).neg) (fun _ _ => by norm_num)
    have h1 := ha ⟨le_refl _, hx.1⟩ ⟨hx.1, le_refl _⟩ hx.1
    have h2 := hb ⟨le_refl _, hx.1⟩ ⟨hx.1, le_refl _⟩ hx.1
    simp only at h1 h2
    linarith
  have hAB : du (-1) ^ 2 = du 1 ^ 2 := by
    have h := hEc 1 hp1
    rw [hu1, hu2] at h
    have h' : ε ^ 2 * (du 1 ^ 2 - du (-1) ^ 2) = 0 := by rw [mul_sub]; linarith
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' hε2
    · linarith
  have hA0 : 0 ≤ du (-1) := by
    have ht := OMA.slopeRight (by norm_num : (-1:ℝ) < 1) (hu (-1) hm1)
    apply ge_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1:ℝ) < 1)] with y hy
    rw [hu1, sub_zero]
    exact div_nonneg (hpos y hy).le (by linarith [hy.1])
  have hB0 : du 1 ≤ 0 := by
    have ht := OMA.slopeLeft (by norm_num : (-1:ℝ) < 1) (hu 1 hp1)
    apply le_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ) < 1)] with y hy
    rw [hu2, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hpos y hy).le (by linarith [hy.2])
  have hApos : 0 < du (-1) := by
    rcases eq_or_lt_of_le hA0 with h | h
    · exfalso
      have hc : ContinuousWithinAt u (Ioi (-1)) (-1) :=
        (hu (-1) hm1).continuousWithinAt.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT (by norm_num))
      have h1 : ∀ᶠ y in 𝓝[>] (-1:ℝ), u y < 1 :=
        Filter.Tendsto.eventually hc (gt_mem_nhds (by rw [hu1]; norm_num))
      obtain ⟨y, hy1, hy2⟩ := (h1.and (Ioo_mem_nhdsGT (by norm_num : (-1:ℝ) < 1))).exists
      have hEy := hEc y (Ioo_subset_Icc_self hy2)
      rw [hu1, ← h] at hEy
      have hy0 := hpos y hy2
      nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg (du y)), mul_pos hy0 hy0,
        mul_pos (mul_pos hy0 hy0) (show (0:ℝ) < 2 - u y ^ 2 by nlinarith)]
    · exact h
  have hA' : du (-1) ≠ 0 := hApos.ne'
  have hB : du 1 = -du (-1) := by
    have h1 : (du 1 + du (-1)) * (du 1 - du (-1)) = 0 := by ring_nf; linarith [hAB]
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · linarith
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun x => -v x - du x / du (-1) := ⟨_, rfl⟩
  obtain ⟨ψd, hψd⟩ : ∃ ψd : ℝ → ℝ,
      ψd = fun x => -dv x - (u x * (u x ^ 2 - 1) / ε ^ 2) / du (-1) := ⟨_, rfl⟩
  have hψD : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ψ (ψd x) (Icc (-1 : ℝ) 1) x := by
    intro x hx
    rw [hψ, hψd]
    exact ((hv x hx).neg).sub ((hdu x hx).div_const (du (-1)))
  have hψdD : ∀ x ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt ψd ((3 * u x ^ 2 - 1) / ε ^ 2 * ψ x) (Icc (-1 : ℝ) 1) x := by
    intro x hx
    rw [hψ, hψd]
    have h1 := (hdv x hx).neg
    have h2 := ((OMA.mul_deriv (hu x hx) ((OMA.sq_deriv (hu x hx)).sub_const 1)).div_const
      (ε ^ 2)).div_const (du (-1))
    refine (h1.sub h2).congr_deriv ?_
    dsimp only
    field_simp
    ring
  have hψm1 : ψ (-1) = 0 := by
    rw [hψ]; simp only [hv1]; field_simp; ring
  have hψ1 : ψ 1 = 1 := by
    rw [hψ]; simp only [hv2, hB]; field_simp; norm_num
  have hψdm1 : ψd (-1) = -dv (-1) := by
    rw [hψd]; simp [hu1]
  by_contra hcon
  have hβ : ψd (-1) ≤ 0 := by rw [hψdm1]; linarith [not_lt.mp hcon]
  rcases eq_or_lt_of_le hβ with hβ0 | hβneg
  · have hqc : ContinuousOn (fun x => (3 * u x ^ 2 - 1) / ε ^ 2) (Icc (-1 : ℝ) 1) := by
      intro x hx
      exact ((((hu x hx).continuousWithinAt.pow 2).const_mul 3).sub
        continuousWithinAt_const).div_const _
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hqc
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (-1) hm1)
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ,
        g = fun x => (ψ x ^ 2 + ψd x ^ 2) * Real.exp (-((2 + 2 * M) * x)) := ⟨_, rfl⟩
    have hgd : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt g
        ((2 * ψ x * ψd x + 2 * ψd x * ((3 * u x ^ 2 - 1) / ε ^ 2 * ψ x)) *
            Real.exp (-((2 + 2 * M) * x)) +
          (ψ x ^ 2 + ψd x ^ 2) * (Real.exp (-((2 + 2 * M) * x)) * (-(2 + 2 * M))))
        (Icc (-1 : ℝ) 1) x := by
      intro x hx
      rw [hg]
      have h1 := (OMA.sq_deriv (hψD x hx)).add (OMA.sq_deriv (hψdD x hx))
      have h2 : HasDerivWithinAt (fun y => Real.exp (-((2 + 2 * M) * y)))
          (Real.exp (-((2 + 2 * M) * x)) * (-(2 + 2 * M))) (Icc (-1 : ℝ) 1) x := by
        have h3 : HasDerivAt (fun y => -((2 + 2 * M) * y)) (-((2 + 2 * M) * 1)) x :=
          ((hasDerivAt_id x).const_mul (2 + 2 * M)).neg
        refine h3.exp.hasDerivWithinAt.congr_deriv ?_
        ring
      exact OMA.mul_deriv h1 h2
    have hga : AntitoneOn g (Icc (-1 : ℝ) 1) := OMA.antiOn (subset_refl _) hgd (by
      intro x hx
      have hb := hM x (Ioo_subset_Icc_self hx)
      rw [Real.norm_eq_abs, abs_le] at hb
      have hexp := Real.exp_pos (-((2 + 2 * M) * x))
      have key := OMA.key_ineq (ψ x) (ψd x) ((3 * u x ^ 2 - 1) / ε ^ 2) M hM0 hb.1 hb.2
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hexp.le key])
    have h := hga hm1 hp1 (by norm_num)
    rw [hg] at h
    simp only [hψm1, hβ0, hψ1] at h
    have he := Real.exp_pos (-((2 + 2 * M) * 1))
    nlinarith [mul_nonneg (sq_nonneg (ψd 1)) he.le]
  · have ht := OMA.slopeRight (by norm_num : (-1:ℝ) < 1) (hψD (-1) hm1)
    have hev : ∀ᶠ y in 𝓝[>] (-1:ℝ), (ψ y - ψ (-1)) / (y - -1) < 0 :=
      Filter.Tendsto.eventually ht (gt_mem_nhds hβneg)
    obtain ⟨w, hw, hws⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    have hw' : (-1:ℝ) < w := hw
    obtain ⟨x₁, hx₁a, hx₁w, hx₁b⟩ : ∃ x₁ : ℝ, -1 < x₁ ∧ x₁ < w ∧ x₁ < 1 := by
      have hm := lt_min hw' (show (-1:ℝ) < 0 by norm_num)
      refine ⟨(-1 + min w 0) / 2, ?_, ?_, ?_⟩
      · linarith
      · linarith [min_le_left w 0]
      · linarith [min_le_right w 0]
    have hneg : ∀ y ∈ Ioc (-1 : ℝ) x₁, ψ y < 0 := by
      intro y hy
      have hy' : y ∈ Ioo (-1) w := ⟨hy.1, lt_of_le_of_lt hy.2 hx₁w⟩
      have h1 : (ψ y - ψ (-1)) / (y - -1) < 0 := hws hy'
      rw [hψm1, sub_zero] at h1
      by_contra hc
      push Not at hc
      exact absurd h1 (not_lt.mpr (div_nonneg hc (by linarith [hy.1])))
    have hψc : ContinuousOn ψ (Icc (-1 : ℝ) 1) := fun x hx => (hψD x hx).continuousWithinAt
    have hTc : IsClosed (Icc x₁ 1 ∩ ψ ⁻¹' Ici 0) :=
      (hψc.mono (Icc_subset_Icc hx₁a.le le_rfl)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have hT1 : (1:ℝ) ∈ Icc x₁ 1 ∩ ψ ⁻¹' Ici 0 := ⟨⟨hx₁b.le, le_refl _⟩, by simp [hψ1]⟩
    have hTb : BddBelow (Icc x₁ 1 ∩ ψ ⁻¹' Ici 0) := ⟨x₁, fun y hy => hy.1.1⟩
    have hbT := hTc.csInf_mem ⟨1, hT1⟩ hTb
    obtain ⟨b, hb⟩ : ∃ b, b = sInf (Icc x₁ 1 ∩ ψ ⁻¹' Ici 0) := ⟨_, rfl⟩
    rw [← hb] at hbT
    have hlt : ∀ y ∈ Ico x₁ b, ψ y < 0 := by
      intro y hy
      by_contra hc
      push Not at hc
      have hyT : y ∈ Icc x₁ 1 ∩ ψ ⁻¹' Ici 0 := ⟨⟨hy.1, by linarith [hy.2, hbT.1.2]⟩, hc⟩
      have := csInf_le hTb hyT
      rw [← hb] at this
      linarith [hy.2]
    have hb1 : b ≤ 1 := hbT.1.2
    have hx₁b' : x₁ ≤ b := hbT.1.1
    have hψb : 0 ≤ ψ b := hbT.2
    have hle : ∀ y ∈ Ioo (-1 : ℝ) b, ψ y ≤ 0 := by
      intro y hy
      rcases le_or_gt y x₁ with h | h
      · exact (hneg y ⟨hy.1, h⟩).le
      · exact (hlt y ⟨h.le, hy.2⟩).le
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ = fun x => ψd x * u x - ψ x * du x := ⟨_, rfl⟩
    have hΦD : ∀ x ∈ Icc (-1 : ℝ) 1,
        HasDerivWithinAt Φ (2 * u x ^ 3 * ψ x / ε ^ 2) (Icc (-1 : ℝ) 1) x := by
      intro x hx
      rw [hΦ]
      refine ((OMA.mul_deriv (hψdD x hx) (hu x hx)).sub
        (OMA.mul_deriv (hψD x hx) (hdu x hx))).congr_deriv ?_
      field_simp
      ring
    have hΦa : AntitoneOn Φ (Icc (-1 : ℝ) b) :=
      OMA.antiOn (S := Icc (-1 : ℝ) 1) (fun y hy => ⟨hy.1, hy.2.trans hb1⟩)
        (fun y hy => hΦD y ⟨hy.1, hy.2.trans hb1⟩)
        (by
          intro y hy
          have h1 := hle y hy
          have h2 := hpos y ⟨hy.1, lt_of_lt_of_le hy.2 hb1⟩
          have h3 : 0 ≤ 2 * u y ^ 3 := by positivity
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h3 h1)
            (by positivity))
    have hΦm1 : Φ (-1) = 0 := by rw [hΦ]; simp [hu1, hψm1]
    have hbm1 : -1 ≤ b := by linarith
    rcases eq_or_lt_of_le hb1 with hbe | hblt
    · have h := hΦa ⟨le_refl _, hbm1⟩ ⟨hbm1, le_refl _⟩ hbm1
      rw [hbe, hΦm1, hΦ] at h
      simp only [hu2, hψ1, hB, mul_zero, one_mul, zero_sub, neg_neg] at h
      linarith
    · have hsub : Icc x₁ b ⊆ Icc (-1 : ℝ) 1 :=
        fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
      obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun x => ψ x / u x := ⟨_, rfl⟩
      have hRD : ∀ x ∈ Icc x₁ b, HasDerivWithinAt R
          ((ψd x * u x - ψ x * du x) / u x ^ 2) (Icc (-1 : ℝ) 1) x := by
        intro x hx
        have hux : u x ≠ 0 := (hpos x ⟨by linarith [hx.1], by linarith [hx.2]⟩).ne'
        rw [hR]
        exact (hψD x (hsub hx)).div (hu x (hsub hx)) hux
      have hRa : AntitoneOn R (Icc x₁ b) := OMA.antiOn hsub hRD (by
        intro y hy
        have hΦy : Φ y ≤ 0 := by
          have := hΦa ⟨le_refl _, hbm1⟩ ⟨by linarith [hy.1], hy.2.le⟩ (by linarith [hy.1])
          rw [hΦm1] at this; exact this
        rw [hΦ] at hΦy
        exact div_nonpos_of_nonpos_of_nonneg hΦy (sq_nonneg _))
      have h := hRa ⟨le_refl _, hx₁b'⟩ ⟨hx₁b', le_refl _⟩ hx₁b'
      rw [hR] at h
      have hux1 : 0 < u x₁ := hpos x₁ ⟨hx₁a, hx₁b⟩
      have hub : 0 < u b := hpos b ⟨by linarith, hblt⟩
      have h1 : ψ x₁ / u x₁ < 0 := div_neg_of_neg_of_pos (hneg x₁ ⟨hx₁a, le_refl _⟩) hux1
      have h2 : 0 ≤ ψ b / u b := div_nonneg hψb hub.le
      simp only at h
      linarith
