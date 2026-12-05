import OMAStatements.S_mo_508449

namespace Proof_S_mo_508449

open OMA.S_mo_508449
open Set Filter
open scoped Topology BigOperators RealInnerProductSpace

noncomputable def direction (i : Fin 2) : Plane := EuclideanSpace.single i 1

noncomputable def D {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : Fin 2) (f : Plane → V) (x : Plane) : V :=
  fderiv ℝ f x (direction i)

noncomputable def L {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Plane → V) (x : Plane) : V :=
  ∑ i : Fin 2, D i (D i f) x

noncomputable def heat (f : ℝ → Plane → ℝ) (t : ℝ) (x : Plane) : ℝ :=
  deriv (fun s => f s x) t - L (f t) x

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma D_contDiff {n m : WithTop ℕ∞} {f : Plane → V}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (i : Fin 2) :
    ContDiff ℝ m (D i f) :=
  (hf.fderiv_right hmn).clm_apply contDiff_const

lemma D_add {f g : Plane → V} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 2) :
    D i (fun x => f x + g x) = fun x => D i f x + D i g x := by
  funext x
  simp [D, fderiv_fun_add (hf x) (hg x)]

lemma D_sub {f g : Plane → V} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 2) :
    D i (fun x => f x - g x) = fun x => D i f x - D i g x := by
  funext x
  simp [D, fderiv_fun_sub (hf x) (hg x)]

lemma D_const_smul (c : ℝ) {f : Plane → V} (hf : Differentiable ℝ f) (i : Fin 2) :
    D i (fun x => c • f x) = fun x => c • D i f x := by
  funext x
  simp [D, ((hf x).hasFDerivAt.fun_const_smul c).fderiv]

lemma D_const (c : V) (i : Fin 2) :
    D i (fun _ => c) = fun _ => 0 := by
  funext x
  simp [D]

lemma D_inner {f g : Plane → Ambient} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (i : Fin 2) :
    D i (fun x => ⟪f x, g x⟫) =
      fun x => ⟪f x, D i g x⟫ + ⟪D i f x, g x⟫ := by
  funext x
  exact fderiv_inner_apply (𝕜 := ℝ) (hf x) (hg x) _

lemma L_add {f g : Plane → V} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Plane) :
    L (fun y => f y + g y) x = L f x + L g x := by
  unfold L
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [D_add (hf.differentiable (by decide)) (hg.differentiable (by decide)),
    D_add ((D_contDiff hf (m := 1) (by decide) i).differentiable (by decide))
      ((D_contDiff hg (m := 1) (by decide) i).differentiable (by decide))]

lemma L_sub {f g : Plane → V} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Plane) :
    L (fun y => f y - g y) x = L f x - L g x := by
  unfold L
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [D_sub (hf.differentiable (by decide)) (hg.differentiable (by decide)),
    D_sub ((D_contDiff hf (m := 1) (by decide) i).differentiable (by decide))
      ((D_contDiff hg (m := 1) (by decide) i).differentiable (by decide))]

lemma L_const_smul (c : ℝ) {f : Plane → V} (hf : ContDiff ℝ 2 f) (x : Plane) :
    L (fun y => c • f y) x = c • L f x := by
  unfold L
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [D_const_smul c (hf.differentiable (by decide)),
    D_const_smul c ((D_contDiff hf (m := 1) (by decide) i).differentiable (by decide))]

lemma L_const (c : V) (x : Plane) : L (fun _ => c) x = 0 := by
  simp [L, D_const]

lemma L_inner {f g : Plane → Ambient} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : Plane) :
    L (fun y => ⟪f y, g y⟫) x =
      ⟪f x, L g x⟫ + ⟪L f x, g x⟫ +
        2 * ∑ i : Fin 2, ⟪D i f x, D i g x⟫ := by
  have hfd := hf.differentiable (by decide)
  have hgd := hg.differentiable (by decide)
  unfold L
  simp only [inner_sum, sum_inner, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hfi := (D_contDiff hf (m := 1) (by decide) i).differentiable (by decide)
  have hgi := (D_contDiff hg (m := 1) (by decide) i).differentiable (by decide)
  rw [D_inner hfd hgd, D_add (hfd.inner ℝ hgi) (hfi.inner ℝ hgd),
    D_inner hfd hgi, D_inner hfi hgd]
  ring

lemma heat_inner {u v : ℝ → Plane → Ambient} {t : ℝ} {x : Plane} {p q : Ambient}
    (hu : ContDiff ℝ 2 (u t)) (hv : ContDiff ℝ 2 (v t))
    (hut : HasDerivAt (fun s => u s x) p t)
    (hvt : HasDerivAt (fun s => v s x) q t) :
    heat (fun s y => ⟪u s y, v s y⟫) t x =
      ⟪u t x, q - L (v t) x⟫ + ⟪p - L (u t) x, v t x⟫ -
        2 * ∑ i : Fin 2, ⟪D i (u t) x, D i (v t) x⟫ := by
  rw [heat, (hut.inner ℝ hvt).deriv, L_inner hu hv, inner_sub_right, inner_sub_left]
  ring

lemma heat_sub {f g : ℝ → Plane → ℝ} {t : ℝ} {x : Plane}
    (hf : ContDiff ℝ 2 (f t)) (hg : ContDiff ℝ 2 (g t))
    (hft : DifferentiableAt ℝ (fun s => f s x) t)
    (hgt : DifferentiableAt ℝ (fun s => g s x) t) :
    heat (fun s y => f s y - g s y) t x = heat f t x - heat g t x := by
  simp only [heat, deriv_fun_sub hft hgt, L_sub hf hg]
  ring

lemma heat_add {f g : ℝ → Plane → ℝ} {t : ℝ} {x : Plane}
    (hf : ContDiff ℝ 2 (f t)) (hg : ContDiff ℝ 2 (g t))
    (hft : DifferentiableAt ℝ (fun s => f s x) t)
    (hgt : DifferentiableAt ℝ (fun s => g s x) t) :
    heat (fun s y => f s y + g s y) t x = heat f t x + heat g t x := by
  simp only [heat, deriv_fun_add hft hgt, L_add hf hg]
  ring

lemma heat_mul_time {f : ℝ → Plane → ℝ} {g : ℝ → ℝ} {t : ℝ} {x : Plane}
    (hf : ContDiff ℝ 2 (f t)) (hft : DifferentiableAt ℝ (fun s => f s x) t)
    (hg : DifferentiableAt ℝ g t) :
    heat (fun s y => g s * f s y) t x =
      g t * heat f t x + deriv g t * f t x := by
  rw [heat, deriv_fun_mul hg hft]
  change _ + _ - L (fun y => g t • f t y) x = _
  rw [L_const_smul _ hf, heat, smul_eq_mul]
  ring

lemma heat_const (c t : ℝ) (x : Plane) : heat (fun _ _ => c) t x = 0 := by
  simp [heat, L_const]

lemma deriv_along {f : Plane → ℝ} (hf : Differentiable ℝ f) (x : Plane) (i : Fin 2) :
    (deriv fun s : ℝ => f (x + s • direction i)) =
      fun s : ℝ => D i f (x + s • direction i) := by
  funext s
  have hl : HasDerivAt (fun r : ℝ => x + r • direction i) (direction i) s := by
    simpa using ((hasDerivAt_id s).smul_const (direction i)).const_add x
  exact ((hf _).hasFDerivAt.comp_hasDerivAt s hl).deriv

lemma second_deriv_nonpos {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hmax : ∀ s, f s ≤ f 0) : deriv (deriv f) 0 ≤ 0 := by
  by_contra! hp
  have hm : IsLocalMax f 0 := Filter.Eventually.of_forall hmax
  have hpos := deriv_pos_right_of_sign_deriv <|
    nhdsWithin_le_nhds <| eventually_nhdsWithin_sign_eq_of_deriv_pos hp hm.deriv_eq_zero
  obtain ⟨y, hy, hy'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hpos
  obtain ⟨c, hc, he⟩ :=
    exists_deriv_eq_slope f hy hf.continuous.continuousOn hf.differentiableOn
  have h := hy' hc
  rw [he] at h
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax y))
    (sub_nonneg.mpr hy.le))) h

lemma L_nonpos_at_max {f : Plane → ℝ} (hf : ContDiff ℝ 2 f)
    {x : Plane} (hx : ∀ y, f y ≤ f x) : L f x ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  let g : ℝ → ℝ := fun s => f (x + s • direction i)
  have hg : Differentiable ℝ g := by
    exact (hf.differentiable (by decide)).comp
      (show Differentiable ℝ (fun s : ℝ => x + s • direction i) by fun_prop)
  have hmax : ∀ s, g s ≤ g 0 := by
    intro s
    simpa [g] using hx (x + s • direction i)
  have h := second_deriv_nonpos hg hmax
  unfold g at h
  rw [deriv_along (hf.differentiable (by decide)),
    deriv_along ((D_contDiff hf (m := 1) (by decide) i).differentiable (by decide))] at h
  simpa using h

lemma deriv_nonneg_at_right_max {f : ℝ → ℝ} {a t : ℝ} (ha : a < t)
    (hf : DifferentiableAt ℝ f t) (hmax : ∀ s ∈ Icc a t, f s ≤ f t) :
    0 ≤ deriv f t := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (hf.hasDerivAt.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [Ioo_mem_nhdsLT ha] with s hs
  exact (slope_comm f t s) ▸
    (slope_nonneg_iff_of_le hs.2.le).mpr (hmax s ⟨hs.1.le, hs.2.le⟩)

/-- A positive maximum of the ratio gives a contact point with a multiple of the supersolution. -/
lemma comparison {a b : ℝ} {z g p : ℝ → Plane → ℝ}
    (hzc : ContinuousOn (fun q : ℝ × Plane => z q.1 q.2) (Icc a b ×ˢ univ))
    (hgc : ContinuousOn (fun q : ℝ × Plane => g q.1 q.2) (Icc a b ×ˢ univ))
    (hg : ∀ t ∈ Icc a b, ∀ x, 1 / 4 ≤ g t x)
    (hz0 : ∀ x, z a x = 0)
    (htail : ∀ ε > 0, ∃ R : ℝ, ∀ t ∈ Icc a b, ∀ x, R ≤ ‖x‖ → z t x < ε)
    (hder : ∀ t ∈ Ioc a b, ∀ x, ContDiff ℝ 2 (z t) ∧ ContDiff ℝ 2 (g t) ∧
      DifferentiableAt ℝ (fun s => z s x) t ∧ DifferentiableAt ℝ (fun s => g s x) t)
    (hzheat : ∀ t ∈ Ioc a b, ∀ x, heat z t x ≤ p t x * z t x)
    (hgheat : ∀ t ∈ Ioc a b, ∀ x, p t x * g t x < heat g t x) :
    ∀ t ∈ Icc a b, ∀ x, z t x ≤ 0 := by
  intro t ht x
  by_contra! hz
  let ratio : ℝ × Plane → ℝ := fun q => z q.1 q.2 / g q.1 q.2
  have hgpos (s) (hs : s ∈ Icc a b) (y) : 0 < g s y :=
    lt_of_lt_of_le (by norm_num) (hg s hs y)
  have hpos : 0 < ratio (t, x) := div_pos hz (hgpos t ht x)
  obtain ⟨R, hR⟩ := htail (ratio (t, x) / 4) (by positivity)
  let K := Icc a b ×ˢ Metric.closedBall (0 : Plane) (max R ‖x‖)
  have hK : IsCompact K := isCompact_Icc.prod (ProperSpace.isCompact_closedBall _ _)
  have htx : (t, x) ∈ K := ⟨ht, by simp [Metric.mem_closedBall, dist_zero_right]⟩
  have hKsub : K ⊆ Icc a b ×ˢ univ := fun q hq => ⟨hq.1, mem_univ _⟩
  have hrc : ContinuousOn ratio K := (hzc.mono hKsub).div (hgc.mono hKsub)
    (fun q hq => (hgpos q.1 hq.1 q.2).ne')
  obtain ⟨⟨r, y⟩, hry, hm⟩ := hK.exists_isMaxOn ⟨_, htx⟩ hrc
  let m := ratio (r, y)
  have hratio : ratio (t, x) ≤ m := hm htx
  have hmpos : 0 < m := hpos.trans_le hratio
  have hm_all (s) (hs : s ∈ Icc a b) (w : Plane) : ratio (s, w) ≤ m := by
    by_cases hw : (s, w) ∈ K
    · exact hm hw
    · have hRw : R ≤ ‖w‖ := by
        apply (le_max_left R ‖x‖).trans
        by_contra! h
        apply hw
        exact ⟨hs, by simpa [Metric.mem_closedBall, dist_zero_right] using h.le⟩
      have hsmall := hR s hs w hRw
      have hle : ratio (t, x) / 4 ≤ ratio (t, x) * g s w := by
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left (hg s hs w) hpos.le
      exact ((div_lt_iff₀ (hgpos s hs w)).mpr (hsmall.trans_le hle)).le.trans hratio
  have hra : a < r := by
    apply lt_of_le_of_ne hry.1.1
    rintro rfl
    simp [m, ratio, hz0] at hmpos
  have hr : r ∈ Ioc a b := ⟨hra, hry.1.2⟩
  let H : ℝ → Plane → ℝ := fun s w => z s w - m * g s w
  have hH (s) (hs : s ∈ Icc a b) (w : Plane) : H s w ≤ 0 :=
    sub_nonpos.mpr ((div_le_iff₀ (hgpos s hs w)).mp (hm_all s hs w))
  have hHy : H r y = 0 := by
    have he := (div_eq_iff (hgpos r hry.1 y).ne').mp (show ratio (r, y) = m from rfl)
    exact sub_eq_zero.mpr he
  obtain ⟨hzs, hgs, hzt, hgt⟩ := hder r hr y
  have hms : ContDiff ℝ 2 (fun w => m * g r w) := contDiff_const.mul hgs
  have hmt : DifferentiableAt ℝ (fun s => m * g s y) r := (differentiableAt_const m).mul hgt
  have hHt := deriv_nonneg_at_right_max hra (hzt.sub hmt : DifferentiableAt ℝ (fun s => H s y) r)
    (fun s hs => by
      change H s y ≤ H r y
      rw [hHy]
      exact hH s ⟨hs.1, hs.2.trans hry.1.2⟩ y)
  have hHs := L_nonpos_at_max (hzs.sub hms : ContDiff ℝ 2 (H r))
    (x := y) (fun w => by
      change H r w ≤ H r y
      rw [hHy]
      exact hH r hry.1 w)
  have hnonneg : 0 ≤ heat H r y := sub_nonneg.mpr (hHs.trans hHt)
  have he : z r y = m * g r y := sub_eq_zero.mp hHy
  have hheat := heat_mul_time (g := fun _ => m) hgs hgt (differentiableAt_const m)
  change heat (fun s w => m * g s w) r y = _ at hheat
  simp only [deriv_const, zero_mul, add_zero] at hheat
  rw [show H = (fun s w => z s w - m * g s w) from rfl,
    heat_sub hzs hms hzt hmt, hheat] at hnonneg
  have hlt := mul_lt_mul_of_pos_left (hgheat r hr y) hmpos
  have hle := hzheat r hr y
  rw [he] at hle
  nlinarith only [hnonneg, hlt, hle]


noncomputable def gap (u v : ℝ → Plane → Ambient) (t : ℝ) (x : Plane) : ℝ :=
  1 - ⟪u t x, v t x⟫

noncomputable def projection (u : ℝ → Plane → Ambient) (f : Plane → Ambient)
    (t : ℝ) (x : Plane) : ℝ :=
  ⟪u t x, f x⟫

noncomputable def weight (u v : ℝ → Plane → Ambient) (f : Plane → Ambient)
    (t : ℝ) (x : Plane) : ℝ :=
  projection u f t x + projection v f t x - 3 / 2

noncomputable def potential (u v : ℝ → Plane → Ambient) (t : ℝ) (x : Plane) : ℝ :=
  energyDensity (u t) x + energyDensity (v t) x

lemma norm_north : ‖north‖ = 1 := by
  simp [north]

lemma gap_eq (u v : ℝ → Plane → Ambient) (t : ℝ) (x : Plane)
    (hu : ‖u t x‖ = 1) (hv : ‖v t x‖ = 1) :
    gap u v t x = ‖u t x - v t x‖ ^ 2 / 2 := by
  rw [gap, norm_sub_sq_real, hu, hv]
  ring

lemma gap_le_dist (u v : ℝ → Plane → Ambient) (t : ℝ) (x : Plane)
    (hu : ‖u t x‖ = 1) : gap u v t x ≤ ‖u t x - v t x‖ := by
  have h := real_inner_le_norm (u t x) (u t x - v t x)
  rwa [inner_sub_right, real_inner_self_eq_norm_sq, hu, one_pow, one_mul] at h

lemma gap_tail {T : ℝ} {u v : ℝ → Plane → Ambient}
    (hun : ∀ t ∈ Ico 0 T, ∀ x, ‖u t x‖ = 1)
    (hu : atNorthUniformly T u) (hv : atNorthUniformly T v) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ t ∈ Ico 0 T, ∀ x, R ≤ ‖x‖ → gap u v t x < ε := by
  obtain ⟨A, _, hA⟩ := hu (ε / 2) (by positivity)
  obtain ⟨B, _, hB⟩ := hv (ε / 2) (by positivity)
  refine ⟨max A B, fun t ht x hx => (gap_le_dist u v t x (hun t ht x)).trans_lt ?_⟩
  have ha := hA t ht x ((le_max_left A B).trans hx)
  have hb := hB t ht x ((le_max_right A B).trans hx)
  have h := norm_sub_le (u t x - north) (v t x - north)
  rw [sub_sub_sub_cancel_right] at h
  linarith

lemma energy_nonneg (f : Plane → Ambient) (x : Plane) : 0 ≤ energyDensity f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma two_inner_le (a b : Ambient) : 2 * ⟪a, b⟫ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  nlinarith only [norm_sub_sq_real a b, sq_nonneg ‖a - b‖]

lemma two_inner_le_young (a b : Ambient) : 2 * ⟪a, b⟫ ≤ ‖a‖ ^ 2 / 2 + 2 * ‖b‖ ^ 2 := by
  nlinarith only [real_inner_le_norm a b, sq_nonneg (‖a‖ - 2 * ‖b‖)]

/-- The gradient term in the equation for the gap is nonpositive by the squared distance identity. -/
lemma gap_heat {u v : ℝ → Plane → Ambient} {t : ℝ} {x : Plane}
    (hu : ContDiff ℝ 2 (u t)) (hv : ContDiff ℝ 2 (v t))
    (hut : HasDerivAt (fun s => u s x)
      (L (u t) x + energyDensity (u t) x • u t x) t)
    (hvt : HasDerivAt (fun s => v s x)
      (L (v t) x + energyDensity (v t) x • v t x) t) :
    heat (gap u v) t x ≤ potential u v t x * gap u v t x := by
  unfold gap
  rw [heat_sub contDiff_const (hu.inner ℝ hv) (differentiableAt_const 1)
    (hut.inner ℝ hvt).differentiableAt, heat_const, heat_inner hu hv hut hvt]
  simp only [add_sub_cancel_left, real_inner_smul_right, real_inner_smul_left]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) (fun i _ =>
    two_inner_le (D i (u t) x) (D i (v t) x))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  change 2 * (∑ i : Fin 2, ⟪D i (u t) x, D i (v t) x⟫) ≤
    energyDensity (u t) x + energyDensity (v t) x at h
  unfold potential
  linarith only [h]

lemma projection_heat {u : ℝ → Plane → Ambient} {f : Plane → Ambient} {t : ℝ}
    {x : Plane} (hu : ContDiff ℝ 2 (u t)) (hf : ContDiff ℝ 2 f) (hun : ‖u t x‖ = 1)
    (hut : HasDerivAt (fun s => u s x)
      (L (u t) x + energyDensity (u t) x • u t x) t) :
    energyDensity (u t) x * (projection u f t x - 1 / 2) -
      ‖L f x‖ - 2 * energyDensity f x ≤ heat (projection u f) t x := by
  unfold projection
  rw [heat_inner (v := fun _ => f) hu hf hut (hasDerivAt_const t (f x))]
  simp only [zero_sub, add_sub_cancel_left, inner_neg_right, real_inner_smul_left]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) (fun i _ =>
    two_inner_le_young (D i (u t) x) (D i f x))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, div_eq_mul_inv, ← Finset.sum_mul] at h
  change 2 * (∑ i : Fin 2, ⟪D i (u t) x, D i f x⟫) ≤
    energyDensity (u t) x * (2 : ℝ)⁻¹ + 2 * energyDensity f x at h
  have hL := real_inner_le_norm (u t x) (L f x)
  rw [hun, one_mul] at hL
  linarith only [h, hL]

lemma weight_lower {a b f : Ambient} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (haf : ‖a - f‖ < 1 / 8) (hbf : ‖b - f‖ < 1 / 8) :
    1 / 4 ≤ ⟪a, f⟫ + ⟪b, f⟫ - 3 / 2 := by
  have h₁ := real_inner_le_norm a (a - f)
  have h₂ := real_inner_le_norm b (b - f)
  rw [inner_sub_right, real_inner_self_eq_norm_sq, ha, one_pow, one_mul] at h₁
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hb, one_pow, one_mul] at h₂
  linarith

/-- The loss in the supersolution inequality depends only on the fixed reference map. -/
lemma weight_heat {u v : ℝ → Plane → Ambient} {f : Plane → Ambient} {t : ℝ}
    {x : Plane} (hu : ContDiff ℝ 2 (u t)) (hv : ContDiff ℝ 2 (v t))
    (hf : ContDiff ℝ 2 f) (hun : ‖u t x‖ = 1) (hvn : ‖v t x‖ = 1) (hfn : ‖f x‖ ≤ 1)
    (hut : HasDerivAt (fun s => u s x)
      (L (u t) x + energyDensity (u t) x • u t x) t)
    (hvt : HasDerivAt (fun s => v s x)
      (L (v t) x + energyDensity (v t) x • v t x) t) :
    potential u v t x * weight u v f t x - (2 * ‖L f x‖ + 4 * energyDensity f x) ≤
      heat (weight u v f) t x := by
  have h₁ : ContDiff ℝ 2 (projection u f t) := hu.inner ℝ hf
  have h₂ : ContDiff ℝ 2 (projection v f t) := hv.inner ℝ hf
  have h₃ : DifferentiableAt ℝ (fun s => projection u f s x) t :=
    (hut.inner ℝ (hasDerivAt_const t (f x))).differentiableAt
  have h₄ : DifferentiableAt ℝ (fun s => projection v f s x) t :=
    (hvt.inner ℝ (hasDerivAt_const t (f x))).differentiableAt
  have hU : projection u f t x ≤ 1 := by
    exact (real_inner_le_norm _ _).trans (by rw [hun, one_mul]; exact hfn)
  have hV : projection v f t x ≤ 1 := by
    exact (real_inner_le_norm _ _).trans (by rw [hvn, one_mul]; exact hfn)
  have hWu : weight u v f t x ≤ projection u f t x - 1 / 2 := by
    unfold weight
    linarith only [hV]
  have hWv : weight u v f t x ≤ projection v f t x - 1 / 2 := by
    unfold weight
    linarith only [hU]
  have hWu' := mul_le_mul_of_nonneg_left hWu (energy_nonneg (u t) x)
  have hWv' := mul_le_mul_of_nonneg_left hWv (energy_nonneg (v t) x)
  have hpu := projection_heat hu hf hun hut
  have hpv := projection_heat hv hf hvn hvt
  have hw : heat (weight u v f) t x =
      heat (projection u f) t x + heat (projection v f) t x := by
    change heat (fun s y => projection u f s y + projection v f s y - 3 / 2) t x = _
    rw [heat_sub (f := fun s y => projection u f s y + projection v f s y)
      (g := fun _ _ => (3 : ℝ) / 2) (t := t) (x := x)
      (h₁.add h₂) contDiff_const (h₃.add h₄) (differentiableAt_const _),
      heat_add h₁ h₂ h₃ h₄, heat_const, sub_zero]
  rw [hw, potential, add_mul]
  linarith only [hWu', hWv', hpu, hpv]

/-- Cut off the common time slice to the north pole so that the reference has bounded derivatives. -/
lemma reference {T a : ℝ} {u : ℝ → Plane → Ambient} (ha : a ∈ Ico 0 T)
    (hu : atNorthUniformly T u) (huc : ContDiff ℝ 2 (u a))
    (hun : ∀ x, ‖u a x‖ = 1) :
    ∃ (f : Plane → Ambient) (B : ℝ), ContDiff ℝ 2 f ∧ 0 ≤ B ∧
      (∀ x, ‖f x‖ ≤ 1) ∧ (∀ x, ‖u a x - f x‖ < 1 / 16) ∧
      (∀ x, 2 * ‖L f x‖ + 4 * energyDensity f x ≤ B) := by
  obtain ⟨R, hR, htail⟩ := hu (1 / 16) (by norm_num)
  let χ : ContDiffBump (0 : Plane) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let h : Plane → Ambient := fun x => χ x • (u a x - north)
  let f : Plane → Ambient := fun x => north + h x
  have hh : ContDiff ℝ 2 h := χ.contDiff.smul (huc.sub contDiff_const)
  have hf : ContDiff ℝ 2 f := contDiff_const.add hh
  have hhK : HasCompactSupport h := χ.hasCompactSupport.smul_right
  have hfD (i : Fin 2) : D i f = D i h := by
    unfold f
    rw [D_add (differentiable_const north) (hh.differentiable (by decide)), D_const]
    simp
  have hDK (i : Fin 2) : HasCompactSupport (D i f) := by
    rw [hfD]
    exact hhK.fderiv_apply ℝ (direction i)
  have hDDK (i : Fin 2) : HasCompactSupport (D i (D i f)) :=
    (hDK i).fderiv_apply ℝ (direction i)
  have hDc (i : Fin 2) : ContDiff ℝ 1 (D i f) := D_contDiff hf (by decide) i
  have hDDc (i : Fin 2) : Continuous (D i (D i f)) :=
    (D_contDiff (hDc i) (m := 0) (by decide) i).continuous
  have hLK : HasCompactSupport (L f) := by
    change HasCompactSupport (fun x => ∑ i : Fin 2, D i (D i f) x)
    simp only [Fin.sum_univ_two]
    exact (hDDK 0).add (hDDK 1)
  have hLc : Continuous (L f) := by
    change Continuous (fun x => ∑ i : Fin 2, D i (D i f) x)
    simp only [Fin.sum_univ_two]
    exact (hDDc 0).add (hDDc 1)
  have hEK : HasCompactSupport (energyDensity f) := by
    change HasCompactSupport (fun x => ∑ i : Fin 2, ‖D i f x‖ ^ 2)
    simp only [Fin.sum_univ_two, pow_two]
    exact ((hDK 0).norm.mul_right).add ((hDK 1).norm.mul_right)
  have hEc : Continuous (energyDensity f) := by
    change Continuous (fun x => ∑ i : Fin 2, ‖D i f x‖ ^ 2)
    simp only [Fin.sum_univ_two]
    exact ((hDc 0).continuous.norm.pow 2).add ((hDc 1).continuous.norm.pow 2)
  obtain ⟨A, hA⟩ := hLK.exists_bound_of_continuous hLc
  obtain ⟨E, hE⟩ := hEK.exists_bound_of_continuous hEc
  refine ⟨f, 2 * A + 4 * E, hf, ?_, ?_, ?_, ?_⟩
  · have hA0 := (norm_nonneg _).trans (hA 0)
    have hE0 := (norm_nonneg _).trans (hE 0)
    positivity
  · intro x
    have hc : 0 ≤ χ x := χ.nonneg
    have hd : 0 ≤ 1 - χ x := sub_nonneg.mpr χ.le_one
    have he : f x = χ x • u a x + (1 - χ x) • north := by
      simp only [f, h, smul_sub, sub_smul, one_smul]
      abel
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, hun, norm_north, Real.norm_of_nonneg hc,
      Real.norm_of_nonneg hd]
    ring_nf
    rfl
  · intro x
    have he : u a x - f x = (1 - χ x) • (u a x - north) := by
      simp only [f, h, sub_smul, one_smul]
      abel
    rw [he]
    by_cases hx : ‖x‖ ≤ R + 1
    · have hc : χ x = 1 := χ.one_of_mem_closedBall (by
        simpa [Metric.mem_closedBall, dist_zero_right, χ] using hx)
      simp [hc]
    · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr χ.le_one)]
      apply lt_of_le_of_lt _ (htail a ha x (by linarith))
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [χ.nonneg (x := x)])
  · intro x
    have hEx := (le_abs_self (energyDensity f x)).trans (hE x)
    linarith only [hA x, hEx]

/-- Compactness controls the change in time on a ball, and the uniform limit controls its exterior. -/
lemma uniform_time {T a b : ℝ} {u : ℝ → Plane → Ambient}
    (ha : a ∈ Icc 0 b) (hb : b < T)
    (hu : atNorthUniformly T u)
    (huc : ContinuousOn (fun p : ℝ × Plane => u p.1 p.2) (Ico 0 T ×ˢ univ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc 0 b, dist t a < δ → ∀ x, ‖u t x - u a x‖ < ε := by
  obtain ⟨R, _, hR⟩ := hu (ε / 2) (by positivity)
  let K := Icc 0 b ×ˢ Metric.closedBall (0 : Plane) R
  have hK : IsCompact K := isCompact_Icc.prod (ProperSpace.isCompact_closedBall _ _)
  have htT (t) (ht : t ∈ Icc 0 b) : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_lt hb⟩
  have hs : K ⊆ Ico 0 T ×ˢ univ := fun p hp => ⟨htT _ hp.1, mem_univ _⟩
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (huc.mono hs)) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro t ht hta x
  by_cases hx : ‖x‖ ≤ R
  · have hx' : x ∈ Metric.closedBall (0 : Plane) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have h := hdist (t, x) ⟨ht, hx'⟩ (a, x) ⟨ha, hx'⟩
    rw [dist_prod_same_right] at h
    simpa only [dist_eq_norm] using h hta
  · have h₁ := hR t (htT t ht) x (le_of_not_ge hx)
    have h₂ := hR a (htT a ha) x (le_of_not_ge hx)
    have h := norm_sub_le (u t x - north) (u a x - north)
    rw [sub_sub_sub_cancel_right] at h
    linarith only [h, h₁, h₂]

/-- Compare the two flows on a time interval where their values stay close to the same reference. -/
lemma interval_eq {T a b : ℝ} {u₀ : Plane → Ambient} {u v : ℝ → Plane → Ambient}
    {f : Plane → Ambient} {B : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T)
    (hu : classicalFlow T u₀ u) (hv : classicalFlow T u₀ v)
    (huN : atNorthUniformly T u) (hvN : atNorthUniformly T v) (he : u a = v a)
    (hf : ContDiff ℝ 2 f) (hB : 0 ≤ B) (hfn : ∀ x, ‖f x‖ ≤ 1)
    (hfB : ∀ x, 2 * ‖L f x‖ + 4 * energyDensity f x ≤ B)
    (huclose : ∀ t ∈ Icc a b, ∀ x, ‖u t x - f x‖ < 1 / 8)
    (hvclose : ∀ t ∈ Icc a b, ∀ x, ‖v t x - f x‖ < 1 / 8) :
    ∀ t ∈ Icc a b, u t = v t := by
  rcases hu with ⟨huc, _, hun, hus, _, _, hut⟩
  rcases hv with ⟨hvc, _, hvn, hvs, _, _, hvt⟩
  have hsub : Icc a b ⊆ Ico 0 T := fun _ ht => ⟨ha.trans ht.1, ht.2.trans_lt hb⟩
  have hsub' : Ioc a b ⊆ Ioo 0 T := fun _ ht => ⟨ha.trans_lt ht.1, ht.2.trans_lt hb⟩
  let C := 4 * (B + 1)
  let scale (s : ℝ) := Real.exp (C * (s - a))
  let g (s : ℝ) (x : Plane) := scale s * weight u v f s x
  have hsd (s : ℝ) : HasDerivAt scale (scale s * C) s := by
    simpa [scale] using (((hasDerivAt_id s).sub_const a).const_mul C).exp
  have hscale (s : ℝ) (hs : a ≤ s) : 1 ≤ scale s := by
    simpa [scale] using Real.exp_le_exp.mpr
      (show 0 ≤ C * (s - a) from mul_nonneg (by dsimp [C]; positivity) (sub_nonneg.mpr hs))
  have hw (s) (hs : s ∈ Icc a b) (x) : 1 / 4 ≤ weight u v f s x :=
    weight_lower (hun s (hsub hs) x) (hvn s (hsub hs) x) (huclose s hs x) (hvclose s hs x)
  have hg (s) (hs : s ∈ Icc a b) (x) : 1 / 4 ≤ g s x := by
    apply (hw s hs x).trans
    exact le_mul_of_one_le_left (by linarith only [hw s hs x]) (hscale s hs.1)
  have huv : ContinuousOn (fun p : ℝ × Plane => u p.1 p.2) (Icc a b ×ˢ univ) :=
    huc.mono fun p hp => ⟨hsub hp.1, hp.2⟩
  have hvv : ContinuousOn (fun p : ℝ × Plane => v p.1 p.2) (Icc a b ×ˢ univ) :=
    hvc.mono fun p hp => ⟨hsub hp.1, hp.2⟩
  have hfv : ContinuousOn (fun p : ℝ × Plane => f p.2) (Icc a b ×ˢ univ) :=
    (hf.continuous.comp continuous_snd).continuousOn
  have hzc : ContinuousOn (fun p : ℝ × Plane => gap u v p.1 p.2) (Icc a b ×ˢ univ) :=
    continuousOn_const.sub (huv.inner hvv)
  have hsc : Continuous (fun p : ℝ × Plane => scale p.1) :=
    ((show Differentiable ℝ scale from fun s => (hsd s).differentiableAt).continuous).comp
      continuous_fst
  have hgc : ContinuousOn (fun p : ℝ × Plane => g p.1 p.2) (Icc a b ×ˢ univ) :=
    hsc.continuousOn.mul (((huv.inner hfv).add (hvv.inner hfv)).sub continuousOn_const)
  have hz0 (x : Plane) : gap u v a x = 0 := by
    rw [gap_eq u v a x (hun a ⟨ha, hab.trans_lt hb⟩ x) (hvn a ⟨ha, hab.trans_lt hb⟩ x), he]
    simp
  have htail (ε : ℝ) (hε : 0 < ε) :
      ∃ R : ℝ, ∀ t ∈ Icc a b, ∀ x, R ≤ ‖x‖ → gap u v t x < ε := by
    obtain ⟨R, hR⟩ := gap_tail hun huN hvN hε
    exact ⟨R, fun t ht => hR t (hsub ht)⟩
  have hws (s) (hs : s ∈ Ioc a b) : ContDiff ℝ 2 (weight u v f s) :=
    (((hus s (hsub' hs)).inner ℝ hf).add ((hvs s (hsub' hs)).inner ℝ hf)).sub contDiff_const
  have hwt (s) (hs : s ∈ Ioc a b) (x : Plane) :
      DifferentiableAt ℝ (fun r => weight u v f r x) s := by
    have h₁ := ((hut s (hsub' hs) x).inner ℝ (hasDerivAt_const s (f x))).differentiableAt
    have h₂ := ((hvt s (hsub' hs) x).inner ℝ (hasDerivAt_const s (f x))).differentiableAt
    exact (h₁.add h₂).sub (differentiableAt_const _)
  have hder (s) (hs : s ∈ Ioc a b) (x : Plane) :
      ContDiff ℝ 2 (gap u v s) ∧ ContDiff ℝ 2 (g s) ∧
      DifferentiableAt ℝ (fun r => gap u v r x) s ∧
      DifferentiableAt ℝ (fun r => g r x) s :=
    ⟨contDiff_const.sub ((hus s (hsub' hs)).inner ℝ (hvs s (hsub' hs))),
      contDiff_const.mul (hws s hs),
      (differentiableAt_const _).sub
        (((hut s (hsub' hs) x).inner ℝ (hvt s (hsub' hs) x)).differentiableAt),
      (hsd s).differentiableAt.mul (hwt s hs x)⟩
  have hzheat (s) (hs : s ∈ Ioc a b) (x : Plane) :
      heat (gap u v) s x ≤ potential u v s x * gap u v s x :=
    gap_heat (hus s (hsub' hs)) (hvs s (hsub' hs)) (hut s (hsub' hs) x) (hvt s (hsub' hs) x)
  have hgheat (s) (hs : s ∈ Ioc a b) (x : Plane) :
      potential u v s x * g s x < heat g s x := by
    have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2⟩
    have h := weight_heat (hus s (hsub' hs)) (hvs s (hsub' hs)) hf
      (hun s (hsub hs') x) (hvn s (hsub hs') x) (hfn x) (hut s (hsub' hs) x) (hvt s (hsub' hs) x)
    have h₁ := mul_le_mul_of_nonneg_left (hw s hs' x) (show 0 ≤ C by dsimp [C]; positivity)
    have h₂ : potential u v s x * weight u v f s x <
        heat (weight u v f) s x + C * weight u v f s x := by
      calc
        _ ≤ heat (weight u v f) s x + B := by linarith only [h, hfB x]
        _ < _ := by
          dsimp [C] at h₁
          linarith only [h₁]
    unfold g
    rw [heat_mul_time (hws s hs) (hwt s hs x) (hsd s).differentiableAt, (hsd s).deriv]
    calc
      _ = scale s * (potential u v s x * weight u v f s x) := by ring
      _ < scale s * (heat (weight u v f) s x + C * weight u v f s x) :=
        mul_lt_mul_of_pos_left h₂ (Real.exp_pos _)
      _ = _ := by ring
  have hgap := comparison hzc hgc hg hz0 htail hder hzheat hgheat
  intro t ht
  funext x
  have h := hgap t ht x
  rw [gap_eq u v t x (hun t (hsub ht) x) (hvn t (hsub ht) x)] at h
  have hn : ‖u t x - v t x‖ ^ 2 = 0 := by
    linarith only [h, sq_nonneg ‖u t x - v t x‖]
  rw [pow_two, mul_eq_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (hn.elim id id))

lemma extend_eq {T a b : ℝ} {u₀ : Plane → Ambient} {u v : ℝ → Plane → Ambient}
    (ha : a ∈ Icc 0 b) (hb : b < T) (hu : classicalFlow T u₀ u) (hv : classicalFlow T u₀ v)
    (huN : atNorthUniformly T u) (hvN : atNorthUniformly T v)
    (huc : ContDiff ℝ 2 (u a)) (he : u a = v a) :
    ∃ δ > 0, ∀ t ∈ Icc a b, dist t a < δ → u t = v t := by
  have ha' : a ∈ Ico 0 T := ⟨ha.1, ha.2.trans_lt hb⟩
  obtain ⟨f, B, hf, hB, hfn, happrox, hfB⟩ := reference ha' huN huc (hu.2.2.1 a ha')
  obtain ⟨δu, hδu, huclose⟩ := uniform_time ha hb huN hu.1 (ε := 1 / 16) (by norm_num)
  obtain ⟨δv, hδv, hvclose⟩ := uniform_time ha hb hvN hv.1 (ε := 1 / 16) (by norm_num)
  refine ⟨min δu δv, lt_min hδu hδv, ?_⟩
  intro t ht hdist
  have helper (s) (hs : s ∈ Icc a t) : s ∈ Icc 0 b ∧ dist s a < min δu δv := by
    refine ⟨⟨ha.1.trans hs.1, hs.2.trans ht.2⟩, lt_of_le_of_lt ?_ hdist⟩
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1),
      abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact sub_le_sub_right hs.2 a
  refine interval_eq ha.1 ht.1 (ht.2.trans_lt hb) hu hv huN hvN he hf hB hfn hfB
    ?_ ?_ t (right_mem_Icc.mpr ht.1)
  · intro s hs x
    obtain ⟨hs', hd⟩ := helper s hs
    have hh := huclose s hs' (hd.trans_le (min_le_left _ _)) x
    have h := norm_sub_le (u s x - u a x) (f x - u a x)
    rw [sub_sub_sub_cancel_right, norm_sub_rev (f x)] at h
    linarith only [h, hh, happrox x]
  · intro s hs x
    obtain ⟨hs', hd⟩ := helper s hs
    have hh := hvclose s hs' (hd.trans_le (min_le_right _ _)) x
    rw [← he] at hh
    have h := norm_sub_le (v s x - u a x) (f x - u a x)
    rw [sub_sub_sub_cancel_right, norm_sub_rev (f x)] at h
    linarith only [h, hh, happrox x]

lemma equality_closed {T b : ℝ} {u v : ℝ → Plane → Ambient} (hb : b < T)
    (hu : ContinuousOn (fun p : ℝ × Plane => u p.1 p.2) (Ico 0 T ×ˢ univ))
    (hv : ContinuousOn (fun p : ℝ × Plane => v p.1 p.2) (Ico 0 T ×ˢ univ)) :
    IsClosed ({s | u s = v s} ∩ Icc 0 b) := by
  have h (x : Plane) : ContinuousOn (fun s => u s x - v s x) (Icc 0 b) := by
    have hc : ContinuousOn (fun s : ℝ => (s, x)) (Icc 0 b) := by fun_prop
    have hm : MapsTo (fun s : ℝ => (s, x)) (Icc 0 b) (Ico 0 T ×ˢ univ) :=
      fun s hs => ⟨⟨hs.1, hs.2.trans_lt hb⟩, mem_univ x⟩
    exact (hu.comp hc hm).sub (hv.comp hc hm)
  have hh (x : Plane) :
      IsClosed (Icc 0 b ∩ (fun s => u s x - v s x) ⁻¹' ({0} : Set Ambient)) :=
    (h x).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  convert isClosed_iInter hh using 1
  ext s
  simp [funext_iff, sub_eq_zero, and_comm, forall_and]

end Proof_S_mo_508449

open Proof_S_mo_508449 Set in
theorem OMA.solution : type_of% @OMA.S_mo_508449.main := by
  intro T _ u₀ h₀ _ _ _ u v hu hv huN hvN b hb
  let S : Set ℝ := {s | u s = v s}
  have hstart : 0 ∈ S := hu.2.1.trans hv.2.1.symm
  have hclosed : IsClosed (S ∩ Icc 0 b) := equality_closed hb.2 hu.1 hv.1
  have hprop (s) (hs : s ∈ S ∩ Ico 0 b) : S ∈ nhdsWithin s (Ioi s) := by
    have hsa : s ∈ Icc 0 b := ⟨hs.2.1, hs.2.2.le⟩
    have hcs : ContDiff ℝ 2 (u s) := by
      rcases eq_or_lt_of_le hs.2.1 with rfl | hp
      · rw [hu.2.1]
        exact h₀
      · exact hu.2.2.2.1 s ⟨hp, hs.2.2.trans hb.2⟩
    obtain ⟨δ, hδ, heq⟩ := extend_eq hsa hb.2 hu hv huN hvN hcs hs.1
    have hlt : s < min b (s + δ) := lt_min hs.2.2 (by linarith)
    apply Filter.mem_of_superset (Ioo_mem_nhdsGT hlt)
    intro t ht
    apply heq t ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
    have h := ht.2.trans_le (min_le_right b (s + δ))
    linarith
  exact hclosed.Icc_subset_of_forall_mem_nhdsWithin hstart hprop ⟨hb.1, le_rfl⟩
