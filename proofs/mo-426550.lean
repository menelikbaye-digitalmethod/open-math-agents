import OMAStatements.S_mo_426550

/-!
# Disproof of MO 426550

We construct a compact, connected metric subspace `X ⊆ UnitAddCircle × UnitAddCircle × ℂ`
whose first projection `q : X → UnitAddCircle` is a continuous, open, closed surjection
with every fiber homeomorphic to `UnitAddCircle` and having empty interior, yet `X` is
not locally connected at `(0, 0, 0)` and hence not homeomorphic to `UnitAddCircle × UnitAddCircle`.
-/

namespace MO426550Disproof

noncomputable def c (φ : UnitAddCircle) : ℂ :=
  ((AddCircle.homeomorphCircle one_ne_zero φ : Circle) : ℂ)

lemma continuous_c : Continuous c :=
  continuous_subtype_val.comp (AddCircle.homeomorphCircle one_ne_zero).continuous

lemma injective_c : Function.Injective c :=
  Subtype.val_injective.comp (AddCircle.homeomorphCircle one_ne_zero).injective

lemma norm_c (φ : UnitAddCircle) : ‖c φ‖ = 1 :=
  Circle.norm_coe _

lemma c_zero : c 0 = 1 := by
  simp [c, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero]

lemma c_coe (r : ℝ) : c (r : UnitAddCircle) = Complex.exp (2 * Real.pi * r * Complex.I) := by
  simp [c, AddCircle.homeomorphCircle_apply, AddCircle.toCircle]

lemma c_coe_im (r : ℝ) : (c (r : UnitAddCircle)).im = Real.sin (2 * Real.pi * r) := by
  rw [c_coe]
  have h : (2 * Real.pi * r * Complex.I : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

noncomputable def eps (t : UnitAddCircle) : ℝ := ‖c t - 1‖ / 2

lemma continuous_eps : Continuous eps :=
  ((continuous_c.sub continuous_const).norm).div_const 2

lemma eps_nonneg (t : UnitAddCircle) : 0 ≤ eps t := by
  unfold eps
  positivity

lemma eps_le_one (t : UnitAddCircle) : eps t ≤ 1 := by
  unfold eps
  have h : ‖c t - 1‖ ≤ ‖c t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
  rw [norm_c, norm_one] at h
  linarith

lemma eps_eq_zero_iff (t : UnitAddCircle) : eps t = 0 ↔ t = 0 := by
  unfold eps
  rw [div_eq_zero_iff]
  simp only [OfNat.ofNat_ne_zero, or_false, norm_eq_zero, sub_eq_zero, ← c_zero]
  exact injective_c.eq_iff

lemma eps_pos_iff (t : UnitAddCircle) : 0 < eps t ↔ t ≠ 0 := by
  have heq := eps_eq_zero_iff t
  rw [lt_iff_le_and_ne]
  exact ⟨fun h ht => h.2 (heq.mpr ht).symm, fun ht => ⟨eps_nonneg t, fun h => ht (heq.mp h.symm)⟩⟩

lemma eps_coe_of_mem_Icc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    eps (r : UnitAddCircle) = Real.sin (Real.pi * r) := by
  unfold eps
  rw [c_coe]
  have harg : (2 * Real.pi * r * Complex.I : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hnorm_sq : ‖(Real.cos (2 * Real.pi * r) : ℂ) + (Real.sin (2 * Real.pi * r) : ℂ) * Complex.I - 1‖ ^ 2 =
      (2 * Real.sin (Real.pi * r)) ^ 2 := by
    rw [Complex.sq_norm]
    have hsub : (Real.cos (2 * Real.pi * r) : ℂ) + (Real.sin (2 * Real.pi * r) : ℂ) * Complex.I - 1 =
        ((Real.cos (2 * Real.pi * r) - 1 : ℝ) : ℂ) + ((Real.sin (2 * Real.pi * r) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsub, Complex.normSq_add_mul_I]
    have hcos : Real.cos (2 * Real.pi * r) = 1 - 2 * Real.sin (Real.pi * r) ^ 2 := by
      rw [show 2 * Real.pi * r = 2 * (Real.pi * r) by ring, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * r)]
    have hsin : Real.sin (2 * Real.pi * r) = 2 * Real.sin (Real.pi * r) * Real.cos (Real.pi * r) := by
      rw [show 2 * Real.pi * r = 2 * (Real.pi * r) by ring, Real.sin_two_mul]
    rw [hcos, hsin]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * r)
    nlinarith
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * r) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hr0, Real.pi_pos]) (by nlinarith [hr1, Real.pi_pos])
  have hnorm_eq : ‖(Real.cos (2 * Real.pi * r) : ℂ) + (Real.sin (2 * Real.pi * r) : ℂ) * Complex.I - 1‖ =
      2 * Real.sin (Real.pi * r) := by
    nlinarith [norm_nonneg ((Real.cos (2 * Real.pi * r) : ℂ) + (Real.sin (2 * Real.pi * r) : ℂ) * Complex.I - 1)]
  rw [hnorm_eq]
  ring

noncomputable def a (t : UnitAddCircle) : ℝ := min 1 (max 0 (1 + 2 * Real.sin (1 / eps t)))

noncomputable def b (t : UnitAddCircle) : ℝ := min 1 (max 0 (1 - 2 * Real.sin (1 / eps t)))

lemma continuousAt_a {t : UnitAddCircle} (ht : t ≠ 0) : ContinuousAt a t := by
  have heps : eps t ≠ 0 := ((eps_pos_iff t).mpr ht).ne'
  have h1 : ContinuousAt (fun x => 1 / eps x) t := continuousAt_const.div continuous_eps.continuousAt heps
  have h2 : ContinuousAt (fun x => 1 + 2 * Real.sin (1 / eps x)) t :=
    continuousAt_const.add (continuousAt_const.mul (Real.continuous_sin.continuousAt.comp h1))
  exact (continuous_const.min (continuous_const.max continuous_id)).continuousAt.comp h2

lemma continuousAt_b {t : UnitAddCircle} (ht : t ≠ 0) : ContinuousAt b t := by
  have heps : eps t ≠ 0 := ((eps_pos_iff t).mpr ht).ne'
  have h1 : ContinuousAt (fun x => 1 / eps x) t := continuousAt_const.div continuous_eps.continuousAt heps
  have h2 : ContinuousAt (fun x => 1 - 2 * Real.sin (1 / eps x)) t :=
    continuousAt_const.sub (continuousAt_const.mul (Real.continuous_sin.continuousAt.comp h1))
  exact (continuous_const.min (continuous_const.max continuous_id)).continuousAt.comp h2

lemma a_eq_one_or_b_eq_one (t : UnitAddCircle) : a t = 1 ∨ b t = 1 := by
  unfold a b
  rcases le_total 0 (Real.sin (1 / eps t)) with h | h
  · left
    have h1 : 1 ≤ max 0 (1 + 2 * Real.sin (1 / eps t)) := by
      linarith [le_max_right (0 : ℝ) (1 + 2 * Real.sin (1 / eps t))]
    exact min_eq_left h1
  · right
    have h1 : 1 ≤ max 0 (1 - 2 * Real.sin (1 / eps t)) := by
      linarith [le_max_right (0 : ℝ) (1 - 2 * Real.sin (1 / eps t))]
    exact min_eq_left h1

lemma a_eq_zero_of_sin_eq_neg_one {t : UnitAddCircle} (h : Real.sin (1 / eps t) = -1) :
    a t = 0 := by
  unfold a
  rw [h]
  norm_num

lemma b_eq_zero_of_sin_eq_one {t : UnitAddCircle} (h : Real.sin (1 / eps t) = 1) :
    b t = 0 := by
  unfold b
  rw [h]
  norm_num

noncomputable def alpha (t φ : UnitAddCircle) : UnitAddCircle :=
  ((1 / 2 + a t * max 0 (c φ).im + b t * max 0 (-(c φ).im) : ℝ) : UnitAddCircle)

lemma tendsto_alpha {ι : Type*} {l : Filter ι} {tseq φseq : ι → UnitAddCircle}
    {t φ : UnitAddCircle} (ht_ne : t ≠ 0)
    (ht : Filter.Tendsto tseq l (nhds t)) (hφ : Filter.Tendsto φseq l (nhds φ)) :
    Filter.Tendsto (fun i => alpha (tseq i) (φseq i)) l (nhds (alpha t φ)) := by
  have ha : Filter.Tendsto (fun i => a (tseq i)) l (nhds (a t)) :=
    (continuousAt_a ht_ne).tendsto.comp ht
  have hb : Filter.Tendsto (fun i => b (tseq i)) l (nhds (b t)) :=
    (continuousAt_b ht_ne).tendsto.comp ht
  have hc_im : Filter.Tendsto (fun i => (c (φseq i)).im) l (nhds (c φ).im) :=
    (Complex.continuous_im.comp continuous_c).continuousAt.tendsto.comp hφ
  have hp1 : Filter.Tendsto (fun i => max 0 (c (φseq i)).im) l (nhds (max 0 (c φ).im)) :=
    tendsto_const_nhds.max hc_im
  have hp2 : Filter.Tendsto (fun i => max 0 (-(c (φseq i)).im)) l (nhds (max 0 (-(c φ).im))) :=
    tendsto_const_nhds.max hc_im.neg
  have hreal : Filter.Tendsto (fun i =>
      1 / 2 + a (tseq i) * max 0 (c (φseq i)).im + b (tseq i) * max 0 (-(c (φseq i)).im))
      l (nhds (1 / 2 + a t * max 0 (c φ).im + b t * max 0 (-(c φ).im))) :=
    (tendsto_const_nhds.add (ha.mul hp1)).add (hb.mul hp2)
  exact (QuotientAddGroup.continuous_mk).continuousAt.tendsto.comp hreal

lemma alpha_eq_half_of_im_eq_zero (t φ : UnitAddCircle) (h : (c φ).im = 0) :
    alpha t φ = ((1 / 2 : ℝ) : UnitAddCircle) := by
  unfold alpha
  rw [h]
  simp

lemma alpha_eq_half_of_a_eq_zero {t φ : UnitAddCircle} (ha : a t = 0) (him : 0 ≤ (c φ).im) :
    alpha t φ = ((1 / 2 : ℝ) : UnitAddCircle) := by
  unfold alpha
  rw [ha, zero_mul, add_zero, max_eq_left (neg_nonpos.mpr him), mul_zero, add_zero]

lemma alpha_eq_half_of_b_eq_zero {t φ : UnitAddCircle} (hb : b t = 0) (him : (c φ).im ≤ 0) :
    alpha t φ = ((1 / 2 : ℝ) : UnitAddCircle) := by
  unfold alpha
  rw [hb, zero_mul, add_zero, max_eq_left him, mul_zero, add_zero]

lemma surjective_alpha (t : UnitAddCircle) : Function.Surjective (alpha t) := by
  intro u
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
  let k : ℤ := ⌊x - 1 / 2⌋
  let y : ℝ := x - k
  have hy_mem : y ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
    have hk1 : (k : ℝ) ≤ x - 1 / 2 := Int.floor_le (x - 1 / 2)
    have hk2 : x - 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (x - 1 / 2)
    constructor <;> dsimp [y] <;> linarith
  have hy_eq : (y : UnitAddCircle) = (x : UnitAddCircle) := by
    have hx_eq : x = y + (k : ℝ) := by dsimp [y]; ring
    rw [hx_eq, QuotientAddGroup.mk_add]
    have hk_eq : ((k : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨k, by simp⟩
    rw [hk_eq, add_zero]
  rw [← hy_eq]
  rcases a_eq_one_or_b_eq_one t with ha | hb
  · have hcont : ContinuousOn (fun r : ℝ => 1 / 2 + Real.sin (2 * Real.pi * r)) (Set.Icc 0 (1 / 4)) :=
      (continuous_const.add (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn
    have h0 : 1 / 2 + Real.sin (2 * Real.pi * 0) = 1 / 2 := by simp
    have h1 : 1 / 2 + Real.sin (2 * Real.pi * (1 / 4)) = 3 / 2 := by
      rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      ring
    have hivt := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 4 by norm_num) hcont
    rw [h0, h1] at hivt
    obtain ⟨r, hr, hr_eq⟩ := hivt hy_mem
    refine ⟨(r : UnitAddCircle), ?_⟩
    unfold alpha
    rw [c_coe_im]
    have hsin_nonneg : 0 ≤ Real.sin (2 * Real.pi * r) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hr.1, Real.pi_pos]) (by nlinarith [hr.2, Real.pi_pos])
    rw [max_eq_right hsin_nonneg, max_eq_left (neg_nonpos.mpr hsin_nonneg), ha]
    have hreal : 1 / 2 + 1 * Real.sin (2 * Real.pi * r) + b t * 0 = y := by
      dsimp at hr_eq; linarith
    rw [hreal]
  · have hcont : ContinuousOn (fun r : ℝ => 1 / 2 - Real.sin (2 * Real.pi * r)) (Set.Icc (1 / 2) (3 / 4)) :=
      (continuous_const.sub (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn
    have h0 : 1 / 2 - Real.sin (2 * Real.pi * (1 / 2)) = 1 / 2 := by
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]
      ring
    have h1 : 1 / 2 - Real.sin (2 * Real.pi * (3 / 4)) = 3 / 2 := by
      rw [show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
      ring
    have hivt := intermediate_value_Icc (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num) hcont
    rw [h0, h1] at hivt
    obtain ⟨r, hr, hr_eq⟩ := hivt hy_mem
    refine ⟨(r : UnitAddCircle), ?_⟩
    unfold alpha
    rw [c_coe_im]
    have hsin_nonpos : Real.sin (2 * Real.pi * r) ≤ 0 := by
      have harg : Real.sin (2 * Real.pi * r) = -Real.sin (2 * Real.pi * r - Real.pi) := by
        rw [show 2 * Real.pi * r = (2 * Real.pi * r - Real.pi) + Real.pi by ring, Real.sin_add_pi]
        ring
      rw [harg]
      have hs : 0 ≤ Real.sin (2 * Real.pi * r - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hr.1, Real.pi_pos]) (by nlinarith [hr.2, Real.pi_pos])
      linarith
    rw [max_eq_left hsin_nonpos, max_eq_right (neg_nonneg.mpr hsin_nonpos), hb]
    have hreal : 1 / 2 + a t * 0 + 1 * -Real.sin (2 * Real.pi * r) = y := by
      dsimp at hr_eq; linarith
    rw [hreal]

def XSet : Set (UnitAddCircle × UnitAddCircle × ℂ) :=
  {p | (p.1 = 0 ∧ p.2.2 = 0) ∨
       (p.1 ≠ 0 ∧ ∃ φ : UnitAddCircle, p.2.1 = alpha p.1 φ ∧ p.2.2 = (eps p.1 : ℂ) * c φ)}

lemma norm_snd_snd_of_mem_XSet {p : UnitAddCircle × UnitAddCircle × ℂ} (hp : p ∈ XSet) :
    ‖p.2.2‖ = eps p.1 := by
  rcases hp with ⟨h1, h2⟩ | ⟨_, φ, _, h2⟩
  · rw [h1, h2, norm_zero, (eps_eq_zero_iff 0).mpr rfl]
  · rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (eps_nonneg _), norm_c, mul_one]

lemma isClosed_XSet : IsClosed XSet := by
  rw [← isSeqClosed_iff_isClosed]
  intro pseq p hpseq htend
  have hnorm_tend : Filter.Tendsto (fun n => ‖(pseq n).2.2‖) Filter.atTop (nhds ‖p.2.2‖) :=
    (continuous_norm.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp htend
  have heps_tend : Filter.Tendsto (fun n => eps (pseq n).1) Filter.atTop (nhds (eps p.1)) :=
    (continuous_eps.comp continuous_fst).continuousAt.tendsto.comp htend
  have hnorm_eq : (fun n => ‖(pseq n).2.2‖) = (fun n => eps (pseq n).1) := by
    ext n
    exact norm_snd_snd_of_mem_XSet (hpseq n)
  rw [hnorm_eq] at hnorm_tend
  have hnorm_p : ‖p.2.2‖ = eps p.1 := tendsto_nhds_unique hnorm_tend heps_tend
  by_cases hp1 : p.1 = 0
  · left
    refine ⟨hp1, ?_⟩
    rw [hp1, (eps_eq_zero_iff 0).mpr rfl, norm_eq_zero] at hnorm_p
    exact hnorm_p
  · right
    refine ⟨hp1, ?_⟩
    have h1_tend : Filter.Tendsto (fun n => (pseq n).1) Filter.atTop (nhds p.1) :=
      continuous_fst.continuousAt.tendsto.comp htend
    have hne : ∀ᶠ n in Filter.atTop, (pseq n).1 ≠ 0 :=
      h1_tend.eventually (isOpen_ne.mem_nhds hp1)
    rw [Filter.eventually_atTop] at hne
    obtain ⟨N, hN⟩ := hne
    have hchoice : ∀ n : ℕ, ∃ φ : UnitAddCircle,
        (pseq (n + N)).2.1 = alpha (pseq (n + N)).1 φ ∧
        (pseq (n + N)).2.2 = (eps (pseq (n + N)).1 : ℂ) * c φ := by
      intro n
      rcases hpseq (n + N) with ⟨h0, _⟩ | ⟨_, h⟩
      · exact False.elim (hN (n + N) (Nat.le_add_left N n) h0)
      · exact h
    choose φ hφ1 hφ2 using hchoice
    obtain ⟨φ₀, _, ψ, hψ_mono, hφ_tend⟩ :=
      isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (φ n))
    have hshift : Filter.Tendsto (fun k => pseq (ψ k + N)) Filter.atTop (nhds p) :=
      htend.comp (Filter.tendsto_add_atTop_nat N |>.comp hψ_mono.tendsto_atTop)
    refine ⟨φ₀, ?_, ?_⟩
    · have ha_tend : Filter.Tendsto (fun k => alpha (pseq (ψ k + N)).1 (φ (ψ k))) Filter.atTop (nhds (alpha p.1 φ₀)) :=
        tendsto_alpha hp1 (continuous_fst.continuousAt.tendsto.comp hshift) hφ_tend
      have h21_tend : Filter.Tendsto (fun k => (pseq (ψ k + N)).2.1) Filter.atTop (nhds p.2.1) :=
        (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hshift
      have heq_seq : (fun k => (pseq (ψ k + N)).2.1) = (fun k => alpha (pseq (ψ k + N)).1 (φ (ψ k))) := by
        ext k; exact hφ1 (ψ k)
      rw [heq_seq] at h21_tend
      exact tendsto_nhds_unique h21_tend ha_tend
    · have hprod_tend : Filter.Tendsto (fun k => (eps (pseq (ψ k + N)).1 : ℂ) * c (φ (ψ k)))
          Filter.atTop (nhds ((eps p.1 : ℂ) * c φ₀)) := by
        have h1 : Filter.Tendsto (fun k => (eps (pseq (ψ k + N)).1 : ℂ)) Filter.atTop (nhds (eps p.1 : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp
            ((continuous_eps.comp continuous_fst).continuousAt.tendsto.comp hshift)
        have h2 : Filter.Tendsto (fun k => c (φ (ψ k))) Filter.atTop (nhds (c φ₀)) :=
          continuous_c.continuousAt.tendsto.comp hφ_tend
        exact h1.mul h2
      have h22_tend : Filter.Tendsto (fun k => (pseq (ψ k + N)).2.2) Filter.atTop (nhds p.2.2) :=
        (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hshift
      have heq_seq : (fun k => (pseq (ψ k + N)).2.2) =
          (fun k => (eps (pseq (ψ k + N)).1 : ℂ) * c (φ (ψ k))) := by
        ext k; exact hφ2 (ψ k)
      rw [heq_seq] at h22_tend
      exact tendsto_nhds_unique h22_tend hprod_tend

abbrev X := ↥XSet

lemma compactSpace_X : CompactSpace X := by
  rw [← isCompact_iff_compactSpace]
  have hsub : XSet ⊆ Set.univ ×ˢ (Set.univ ×ˢ Metric.closedBall (0 : ℂ) 1) := by
    intro p hp
    refine ⟨Set.mem_univ _, Set.mem_univ _, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_snd_snd_of_mem_XSet hp]
    exact eps_le_one p.1
  have hcomp : IsCompact (Set.univ ×ˢ (Set.univ ×ˢ Metric.closedBall (0 : ℂ) 1) :
      Set (UnitAddCircle × UnitAddCircle × ℂ)) :=
    isCompact_univ.prod (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1))
  exact hcomp.of_isClosed_subset isClosed_XSet hsub

def q (x : X) : UnitAddCircle := x.val.1

lemma continuous_q : Continuous q :=
  continuous_fst.comp continuous_subtype_val

lemma coe_quarter_ne_zero : ((1 / 4 : ℝ) : UnitAddCircle) ≠ 0 := by
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hk
  have hk1 : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
  have hk0 : 0 < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
  omega

lemma coe_half_ne_zero : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hk
  have hk1 : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
  have hk0 : 0 < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
  omega

lemma coe_eq_of_mem_Ioo {r₁ r₂ : ℝ} (h1 : r₁ ∈ Set.Ioo (0 : ℝ) 1) (h2 : r₂ ∈ Set.Ioo (0 : ℝ) 1)
    (heq : (r₁ : UnitAddCircle) = (r₂ : UnitAddCircle)) : r₁ = r₂ := by
  have hsub : ((r₁ - r₂ : ℝ) : UnitAddCircle) = 0 := by
    rw [QuotientAddGroup.mk_sub, heq, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hsub
  obtain ⟨k, hk⟩ := hsub
  simp only [zsmul_eq_mul, mul_one] at hk
  have hk_lt : k < 1 := by exact_mod_cast (by linarith [h1.2, h2.1] : (k : ℝ) < 1)
  have hk_gt : -1 < k := by exact_mod_cast (by linarith [h1.1, h2.2] : (-1 : ℝ) < k)
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [Int.cast_zero] at hk
  linarith

lemma connectedSpace_X : ConnectedSpace X := by
  let S : Set X := {x | q x ≠ 0}
  have hS_ne : S.Nonempty :=
    ⟨⟨(((1 / 4 : ℝ) : UnitAddCircle), alpha ((1 / 4 : ℝ) : UnitAddCircle) 0,
        (eps ((1 / 4 : ℝ) : UnitAddCircle) : ℂ) * c 0),
      Or.inr ⟨coe_quarter_ne_zero, 0, rfl, rfl⟩⟩, coe_quarter_ne_zero⟩
  have hT_conn : IsConnected {t : UnitAddCircle | t ≠ 0} := by
    have himg : ((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 1 = {t : UnitAddCircle | t ≠ 0} := by
      ext t
      simp only [Set.mem_image, Set.mem_Ioo, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨r, hr, rfl⟩ h
        rw [AddCircle.coe_eq_zero_iff] at h
        obtain ⟨k, hk⟩ := h
        simp only [zsmul_eq_mul, mul_one] at hk
        have : (0 : ℤ) < k := by exact_mod_cast (by linarith [hr.1] : (0 : ℝ) < k)
        have : k < 1 := by exact_mod_cast (by linarith [hr.2] : (k : ℝ) < 1)
        omega
      · intro ht
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
        let r : ℝ := x - ⌊x⌋
        have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le x)
        have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
        have hreq : (r : UnitAddCircle) = (x : UnitAddCircle) := by
          have hx_eq : r + (⌊x⌋ : ℝ) = x := sub_add_cancel x (⌊x⌋ : ℝ)
          rw [← hx_eq, QuotientAddGroup.mk_add]
          have hk0 : ((⌊x⌋ : ℝ) : UnitAddCircle) = 0 := by
            rw [AddCircle.coe_eq_zero_iff]
            exact ⟨⌊x⌋, by simp⟩
          rw [hk0, add_zero]
        refine ⟨r, ⟨lt_of_le_of_ne hr0 ?_, hr1⟩, hreq⟩
        intro hr0'
        apply ht
        rw [← hreq, ← hr0']
        simp
    rw [← himg]
    exact (isConnected_Ioo (by norm_num : (0 : ℝ) < 1)).image _
      (QuotientAddGroup.continuous_mk).continuousOn
  have hS_preconn : IsPreconnected S := by
    let F : {t : UnitAddCircle // t ≠ 0} × UnitAddCircle → X :=
      fun p => ⟨(p.1.val, alpha p.1.val p.2, (eps p.1.val : ℂ) * c p.2),
        Or.inr ⟨p.1.prop, p.2, rfl, rfl⟩⟩
    have hF_cont : Continuous F := by
      refine Continuous.subtype_mk ?_ _
      refine (continuous_subtype_val.comp continuous_fst).prodMk ?_
      refine Continuous.prodMk ?_ ?_
      · rw [continuous_iff_continuousAt]
        intro ⟨t, φ⟩
        rw [ContinuousAt]
        exact tendsto_alpha t.prop
          ((continuous_subtype_val.comp continuous_fst).continuousAt.tendsto)
          continuous_snd.continuousAt.tendsto
      · exact (Complex.continuous_ofReal.comp
            (continuous_eps.comp (continuous_subtype_val.comp continuous_fst))).mul
          (continuous_c.comp continuous_snd)
    have hF_range : Set.range F = S := by
      ext x
      simp only [Set.mem_range, Prod.exists, Subtype.exists, S, Set.mem_ofPred_eq, q]
      constructor
      · rintro ⟨t, ht, φ, rfl⟩
        exact ht
      · intro hx
        rcases x.prop with ⟨h0, _⟩ | ⟨ht, φ, h1, h2⟩
        · exact False.elim (hx h0)
        · refine ⟨x.val.1, ht, φ, Subtype.ext ?_⟩
          ext
          · rfl
          · exact h1.symm
          · exact h2.symm
    have hdom_conn : ConnectedSpace ({t : UnitAddCircle // t ≠ 0} × UnitAddCircle) := by
      have : ConnectedSpace {t : UnitAddCircle // t ≠ 0} :=
        isConnected_iff_connectedSpace.mp hT_conn
      infer_instance
    rw [← hF_range, ← Set.image_univ]
    exact isPreconnected_univ.image F hF_cont.continuousOn
  have hclosure : closure S = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    by_cases hx : q x = 0
    · rw [mem_closure_iff_seq_limit]
      have hne_seq : ∀ n : ℕ, ((1 / (n + 2 : ℝ) : ℝ) : UnitAddCircle) ≠ 0 := by
        intro n h
        rw [AddCircle.coe_eq_zero_iff] at h
        obtain ⟨k, hk⟩ := h
        simp only [zsmul_eq_mul, mul_one] at hk
        have hpos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
        have hlt : (1 / (n + 2 : ℝ) : ℝ) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        have : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
        have : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
        omega
      have hφ_seq : ∀ n : ℕ, ∃ φ : UnitAddCircle,
          alpha ((1 / (n + 2 : ℝ) : ℝ) : UnitAddCircle) φ = x.val.2.1 :=
        fun n => surjective_alpha _ x.val.2.1
      choose φ hφ using hφ_seq
      let y : ℕ → X := fun n =>
        ⟨(((1 / (n + 2 : ℝ) : ℝ) : UnitAddCircle), x.val.2.1,
            (eps ((1 / (n + 2 : ℝ) : ℝ) : UnitAddCircle) : ℂ) * c (φ n)),
          Or.inr ⟨hne_seq n, φ n, (hφ n).symm, rfl⟩⟩
      refine ⟨y, fun n => hne_seq n, ?_⟩
      rw [tendsto_subtype_rng]
      have hx22 : x.val.2.2 = 0 := by
        rcases x.prop with ⟨_, h2⟩ | ⟨h0, _⟩
        · exact h2
        · exact False.elim (h0 hx)
      have ht_tend : Filter.Tendsto (fun n : ℕ => ((1 / (n + 2 : ℝ) : ℝ) : UnitAddCircle))
          Filter.atTop (nhds (0 : UnitAddCircle)) := by
        have hreal : Filter.Tendsto (fun n : ℕ => (1 / (n + 2 : ℝ) : ℝ)) Filter.atTop (nhds 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr
            (fun n => by dsimp; push_cast; ring_nf)
        exact ((QuotientAddGroup.continuous_mk).continuousAt.tendsto.comp hreal :
          Filter.Tendsto (fun n : ℕ => ((1 / (n + 2 : ℝ) : ℝ) : UnitAddCircle))
            Filter.atTop (nhds ((0 : ℝ) : UnitAddCircle)))
      have hw_tend : Filter.Tendsto
          (fun n : ℕ => (eps ((1 / (n + 2 : ℝ) : ℝ) : UnitAddCircle) : ℂ) * c (φ n))
          Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : (fun n : ℕ => ‖(eps ((1 / (n + 2 : ℝ) : ℝ) : UnitAddCircle) : ℂ) * c (φ n)‖) =
            (fun n : ℕ => eps ((1 / (n + 2 : ℝ) : ℝ) : UnitAddCircle)) := by
          ext n
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (eps_nonneg _), norm_c, mul_one]
        rw [hnorm]
        have heps0 : eps 0 = 0 := (eps_eq_zero_iff 0).mpr rfl
        rw [← heps0]
        exact continuous_eps.continuousAt.tendsto.comp ht_tend
      have hx_fst : x.val.1 = 0 := hx
      have hx_eq : x.val = (0, x.val.2.1, 0) := by
        ext <;> simp [hx_fst, hx22]
      rw [hx_eq]
      exact ht_tend.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hw_tend)
    · exact subset_closure hx
  rw [connectedSpace_iff_univ, ← hclosure]
  exact ⟨⟨Classical.choose hS_ne, subset_closure (Classical.choose_spec hS_ne)⟩, hS_preconn.closure⟩

lemma surjective_q : Function.Surjective q := by
  intro z
  by_cases hz : z = 0
  · refine ⟨⟨(0, 0, 0), Or.inl ⟨rfl, rfl⟩⟩, hz.symm⟩
  · refine ⟨⟨(z, alpha z 0, (eps z : ℂ) * c 0), Or.inr ⟨hz, 0, rfl, rfl⟩⟩, rfl⟩

lemma isClosedMap_q : IsClosedMap q := by
  have := compactSpace_X
  exact continuous_q.isClosedMap

lemma isOpenMap_q : IsOpenMap q := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro z hz
  rw [mem_nhds_iff]
  obtain ⟨x, hxU, rfl⟩ := hz
  by_cases hq0 : q x = 0
  · rw [hq0]
    rw [Metric.isOpen_iff] at hU
    obtain ⟨δ, hδ_pos, hball⟩ := hU x hxU
    have heps_cont : ContinuousAt eps 0 := continuous_eps.continuousAt
    rw [Metric.continuousAt_iff] at heps_cont
    obtain ⟨δ', hδ'_pos, hδ'_lt⟩ := heps_cont δ hδ_pos
    let r := min δ δ'
    have hr_pos : 0 < r := lt_min hδ_pos hδ'_pos
    refine ⟨Metric.ball 0 r, fun t ht => ?_, Metric.isOpen_ball, Metric.mem_ball_self hr_pos⟩
    rw [Metric.mem_ball] at ht
    by_cases ht0 : t = 0
    · rw [ht0]
      exact ⟨x, hxU, hq0⟩
    · obtain ⟨φ, hφ⟩ := surjective_alpha t x.val.2.1
      let y : X := ⟨(t, x.val.2.1, (eps t : ℂ) * c φ), Or.inr ⟨ht0, φ, hφ.symm, rfl⟩⟩
      have hx22 : x.val.2.2 = 0 := by
        rcases x.prop with ⟨_, h2⟩ | ⟨h0, _⟩
        · exact h2
        · exact False.elim (h0 hq0)
      have hdist : dist y x < δ := by
        change dist y.val x.val < δ
        have h1 : dist y.val.1 x.val.1 < δ := by
          dsimp [y]; rw [show x.val.1 = 0 from hq0]; exact lt_of_lt_of_le ht (min_le_left _ _)
        have h2 : dist y.val.2.1 x.val.2.1 < δ := by
          dsimp [y]; simpa using hδ_pos
        have h3 : dist y.val.2.2 x.val.2.2 < δ := by
          dsimp [y]
          rw [hx22, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (eps_nonneg _),
            norm_c, mul_one]
          have h := hδ'_lt (lt_of_lt_of_le ht (min_le_right _ _))
          rw [Real.dist_eq, (eps_eq_zero_iff 0).mpr rfl, sub_zero, abs_of_nonneg (eps_nonneg _)] at h
          exact h
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨h1, ?_⟩
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨h2, h3⟩
      exact ⟨y, hball hdist, rfl⟩
  · rcases x.prop with ⟨h0, _⟩ | ⟨_, φ, h1, h2⟩
    · exact False.elim (hq0 h0)
    · let g : UnitAddCircle → UnitAddCircle × UnitAddCircle × ℂ :=
        fun t => (t, alpha t φ, (eps t : ℂ) * c φ)
      have hg_cont : ContinuousAt g (q x) := by
        refine continuousAt_id.prodMk ?_
        refine ContinuousAt.prodMk ?_ ?_
        · rw [ContinuousAt]
          exact tendsto_alpha hq0 continuousAt_id.tendsto tendsto_const_nhds
        · exact (Complex.continuous_ofReal.continuousAt.comp continuous_eps.continuousAt).mul
            continuousAt_const
      have hgx : g (q x) = x.val := by
        ext
        · rfl
        · exact h1.symm
        · exact h2.symm
      have hU_pre : IsOpen {t : UnitAddCircle | ∃ ht : t ≠ 0,
          (⟨g t, Or.inr ⟨ht, φ, rfl, rfl⟩⟩ : X) ∈ U} := by
        rw [isOpen_iff_mem_nhds]
        intro t ⟨ht, htU⟩
        obtain ⟨V, hV_open, hVU⟩ := isOpen_induced_iff.mp hU
        rw [← hVU] at htU ⊢
        have hg_cont_t : ContinuousAt g t := by
          refine continuousAt_id.prodMk ?_
          refine ContinuousAt.prodMk ?_ ?_
          · rw [ContinuousAt]
            exact tendsto_alpha ht continuousAt_id.tendsto tendsto_const_nhds
          · exact (Complex.continuous_ofReal.continuousAt.comp continuous_eps.continuousAt).mul
              continuousAt_const
        have hmem1 : {s | s ≠ 0} ∈ nhds t := isOpen_ne.mem_nhds ht
        have hmem2 : g ⁻¹' V ∈ nhds t := hg_cont_t.preimage_mem_nhds (hV_open.mem_nhds htU)
        filter_upwards [hmem1, hmem2] with s hs1 hs2
        exact ⟨hs1, hs2⟩
      refine ⟨{t : UnitAddCircle | ∃ ht : t ≠ 0, (⟨g t, Or.inr ⟨ht, φ, rfl, rfl⟩⟩ : X) ∈ U}, ?_, hU_pre, hq0, ?_⟩
      · rintro t ⟨ht, htU⟩
        exact ⟨⟨g t, Or.inr ⟨ht, φ, rfl, rfl⟩⟩, htU, rfl⟩
      · convert hxU using 1
        exact Subtype.ext hgx

lemma fiber_homeo (z : UnitAddCircle) : Nonempty (↥(q ⁻¹' {z}) ≃ₜ UnitAddCircle) := by
  by_cases hz : z = 0
  · subst hz
    let f : UnitAddCircle → ↥(q ⁻¹' {(0 : UnitAddCircle)}) :=
      fun u => ⟨⟨(0, u, 0), Or.inl ⟨rfl, rfl⟩⟩, rfl⟩
    have hf_cont : Continuous f := by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.subtype_mk ?_ _
      exact continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have hf_inj : Function.Injective f := by
      intro u₁ u₂ h
      have h' := congrArg (fun p : ↥(q ⁻¹' {(0 : UnitAddCircle)}) => p.val.val.2.1) h
      exact h'
    have hf_surj : Function.Surjective f := by
      rintro ⟨⟨⟨t, u, w⟩, hx⟩, hq⟩
      change t = 0 at hq
      have hw : w = 0 := by
        rcases hx with ⟨_, h2⟩ | ⟨h0, _⟩
        · exact h2
        · exact False.elim (h0 hq)
      refine ⟨u, ?_⟩
      ext <;> simp [f, hq, hw]
    let e : UnitAddCircle ≃ ↥(q ⁻¹' {(0 : UnitAddCircle)}) :=
      Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    exact ⟨(hf_cont.homeoOfEquivCompactToT2 (f := e)).symm⟩
  · let f : UnitAddCircle → ↥(q ⁻¹' {z}) :=
      fun φ => ⟨⟨(z, alpha z φ, (eps z : ℂ) * c φ), Or.inr ⟨hz, φ, rfl, rfl⟩⟩, rfl⟩
    have hf_cont : Continuous f := by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.subtype_mk ?_ _
      refine continuous_const.prodMk ?_
      refine Continuous.prodMk ?_ ?_
      · rw [continuous_iff_continuousAt]
        intro φ
        rw [ContinuousAt]
        exact tendsto_alpha hz tendsto_const_nhds continuousAt_id.tendsto
      · exact continuous_const.mul continuous_c
    have hf_inj : Function.Injective f := by
      intro φ₁ φ₂ h
      have h' := congrArg (fun p : ↥(q ⁻¹' {z}) => p.val.val.2.2) h
      dsimp [f] at h'
      have heps : (eps z : ℂ) ≠ 0 := by
        exact_mod_cast ((eps_pos_iff z).mpr hz).ne'
      exact injective_c (mul_left_cancel₀ heps h')
    have hf_surj : Function.Surjective f := by
      rintro ⟨⟨⟨t, u, w⟩, hx⟩, hq⟩
      change t = z at hq
      subst hq
      rcases hx with ⟨h0, _⟩ | ⟨_, φ, h1, h2⟩
      · exact False.elim (hz h0)
      · refine ⟨φ, ?_⟩
        ext
        · rfl
        · exact h1.symm
        · exact h2.symm
    let e : UnitAddCircle ≃ ↥(q ⁻¹' {z}) := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    exact ⟨(hf_cont.homeoOfEquivCompactToT2 (f := e)).symm⟩

lemma interior_closure_fiber_empty (z : UnitAddCircle) : interior (closure (q ⁻¹' {z})) = ∅ := by
  have hclosed : IsClosed (q ⁻¹' {z}) := isClosed_singleton.preimage continuous_q
  rw [hclosed.closure_eq]
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hopen : IsOpen (q '' interior (q ⁻¹' {z})) := isOpenMap_q _ isOpen_interior
  have hz_mem : z ∈ q '' interior (q ⁻¹' {z}) := by
    have hqx : q x = z := Set.mem_singleton_iff.mp (Set.mem_preimage.mp (interior_subset hx))
    exact ⟨x, hx, hqx⟩
  have hsub : q '' interior (q ⁻¹' {z}) ⊆ {z} := by
    rintro y ⟨w, hw, rfl⟩
    exact Set.mem_singleton_iff.mp (Set.mem_preimage.mp (interior_subset hw))
  have hsing : IsOpen ({z} : Set UnitAddCircle) := by
    have : q '' interior (q ⁻¹' {z}) = {z} := Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hz_mem)
    rwa [← this]
  rw [Metric.isOpen_iff] at hsing
  obtain ⟨r, hr_pos, hr_ball⟩ := hsing z rfl
  let d : ℝ := min (r / 2) (1 / 4)
  have hd_pos : 0 < d := lt_min (by linarith) (by norm_num)
  have hd_lt1 : d < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hd_lt_r : dist (z + (d : UnitAddCircle)) z < r := by
    rw [dist_eq_norm, add_sub_cancel_left, QuotientAddGroup.norm_mk]
    have hle : Metric.infDist d (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) ≤ dist d 0 :=
      Metric.infDist_le_dist_of_mem (zero_mem _)
    rw [dist_zero_right, Real.norm_of_nonneg hd_pos.le] at hle
    linarith [min_le_left (r / 2) (1 / 4)]
  have hmem : z + (d : UnitAddCircle) ∈ ({z} : Set UnitAddCircle) := hr_ball hd_lt_r
  have hd_zero : (d : UnitAddCircle) = 0 := by
    simpa using (Set.mem_singleton_iff.mp hmem)
  rw [AddCircle.coe_eq_zero_iff] at hd_zero
  obtain ⟨k, hk⟩ := hd_zero
  simp only [zsmul_eq_mul, mul_one] at hk
  have : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
  have : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
  omega

lemma not_homeo_torus : ¬ Nonempty (X ≃ₜ UnitAddCircle × UnitAddCircle) := by
  rintro ⟨e⟩
  let p₀ : X := ⟨(0, 0, 0), Or.inl ⟨rfl, rfl⟩⟩
  let U : Set X := {x | x.val.2.1 ≠ ((1 / 2 : ℝ) : UnitAddCircle)}
  have hU_open : IsOpen U :=
    isOpen_ne.preimage (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  have hp₀U : p₀ ∈ U := by
    change (0 : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle)
    exact coe_half_ne_zero.symm
  let π : ℝ × ℝ → UnitAddCircle × UnitAddCircle :=
    Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)
  have hπ_cont : Continuous π :=
    (QuotientAddGroup.continuous_mk).prodMap (QuotientAddGroup.continuous_mk)
  have hπ_open : IsOpenMap π :=
    (QuotientAddGroup.isOpenMap_coe).prodMap (QuotientAddGroup.isOpenMap_coe)
  have hπ_surj : Function.Surjective π :=
    (QuotientAddGroup.mk_surjective).prodMap (QuotientAddGroup.mk_surjective)
  obtain ⟨⟨x₁, x₂⟩, hx⟩ := hπ_surj (e p₀)
  have hpre_open : IsOpen (π ⁻¹' (e '' U)) :=
    hπ_cont.isOpen_preimage _ (e.isOpenMap U hU_open)
  have hpre_mem : (x₁, x₂) ∈ π ⁻¹' (e '' U) := by
    rw [Set.mem_preimage, hx]
    exact ⟨p₀, hp₀U, rfl⟩
  rw [Metric.isOpen_iff] at hpre_open
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := hpre_open (x₁, x₂) hpre_mem
  let B : Set (ℝ × ℝ) := Set.Ioo (x₁ - ρ) (x₁ + ρ) ×ˢ Set.Ioo (x₂ - ρ) (x₂ + ρ)
  have hB_sub : B ⊆ π ⁻¹' (e '' U) := by
    intro ⟨y₁, y₂⟩ hy
    apply hρ_ball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor <;> rw [Real.dist_eq, abs_lt] <;> constructor <;> linarith [hy.1.1, hy.1.2, hy.2.1, hy.2.2]
  have hB_open : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hB_conn : IsPreconnected B :=
    (isPreconnected_Ioo).prod (isPreconnected_Ioo)
  let V : Set X := e.symm '' (π '' B)
  have hV_open : IsOpen V := e.symm.isOpenMap _ (hπ_open _ hB_open)
  have hV_conn : IsPreconnected V :=
    (hB_conn.image π hπ_cont.continuousOn).image e.symm e.symm.continuous.continuousOn
  have hp₀V : p₀ ∈ V := by
    refine ⟨e p₀, ⟨(x₁, x₂), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hx⟩, ?_⟩
    simp
  have hVU : V ⊆ U := by
    rintro y ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨u, hu, heu⟩ := hB_sub hw
    simpa [← heu] using hu
  have hqV_open : IsOpen (q '' V) := isOpenMap_q V hV_open
  have h0_mem : (0 : UnitAddCircle) ∈ q '' V := ⟨p₀, hp₀V, rfl⟩
  have hpre_qV : ((↑) : ℝ → UnitAddCircle) ⁻¹' (q '' V) ∈ nhds (0 : ℝ) :=
    (QuotientAddGroup.continuous_mk).continuousAt.preimage_mem_nhds (hqV_open.mem_nhds h0_mem)
  rw [Metric.mem_nhds_iff] at hpre_qV
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := hpre_qV
  let δ : ℝ := min δ₀ (1 / 4)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_qV : ∀ r ∈ Set.Ioo (0 : ℝ) δ, (r : UnitAddCircle) ∈ q '' V := by
    intro r hr
    apply hδ₀_ball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
    exact lt_of_lt_of_le hr.2 (min_le_left _ _)
  have hsin_pos : 0 < Real.sin (Real.pi * (δ / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hδ_pos, Real.pi_pos])
      (by nlinarith [hδ_le, Real.pi_pos])
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / Real.sin (Real.pi * (δ / 2)) / (2 * Real.pi) + 1)
  let y₂ : ℝ := 1 / (2 * Real.pi * (k + 1 : ℝ) + 3 * Real.pi / 2)
  let y₁ : ℝ := 1 / (2 * Real.pi * (k + 1 : ℝ) + Real.pi / 2)
  let y₃ : ℝ := 1 / (2 * Real.pi * (k + 1 : ℝ) - Real.pi / 2)
  have hk_large : 1 / Real.sin (Real.pi * (δ / 2)) < 2 * Real.pi * (k + 1 : ℝ) - Real.pi / 2 := by
    have h1 : 1 / Real.sin (Real.pi * (δ / 2)) < 2 * Real.pi * (k - 1 : ℝ) := by
      have h2 := (lt_sub_iff_add_lt.mpr hk)
      have hpi : 0 < 2 * Real.pi := by positivity
      calc 1 / Real.sin (Real.pi * (δ / 2))
          = 2 * Real.pi * (1 / Real.sin (Real.pi * (δ / 2)) / (2 * Real.pi)) := by field_simp
        _ < 2 * Real.pi * ((k : ℝ) - 1) := by gcongr
    nlinarith [Real.pi_pos]
  have hy2_pos : 0 < y₂ := by positivity
  have hy2_lt_y1 : y₂ < y₁ := by
    dsimp [y₂, y₁]
    gcongr
    linarith [Real.pi_pos]
  have hy1_lt_y3 : y₁ < y₃ := by
    dsimp [y₁, y₃]
    gcongr
    · have : 0 < 2 * Real.pi * (k + 1 : ℝ) - Real.pi / 2 := by nlinarith [Real.pi_pos]
      exact this
    · linarith [Real.pi_pos]
  have hy3_lt_sin : y₃ < Real.sin (Real.pi * (δ / 2)) := by
    dsimp [y₃]
    rw [div_lt_iff₀ (by nlinarith [Real.pi_pos])]
    have : 1 < Real.sin (Real.pi * (δ / 2)) * (2 * Real.pi * (k + 1 : ℝ) - Real.pi / 2) := by
      rw [← div_lt_iff₀' hsin_pos]
      exact hk_large
    linarith
  have hsin_le_one : Real.sin (Real.pi * (δ / 2)) ≤ 1 := Real.sin_le_one _
  let r₂ : ℝ := Real.arcsin y₂ / Real.pi
  let r₁ : ℝ := Real.arcsin y₁ / Real.pi
  let r₃ : ℝ := Real.arcsin y₃ / Real.pi
  have hr2_pos : 0 < r₂ := by
    dsimp [r₂]
    exact div_pos (Real.arcsin_pos.mpr hy2_pos) Real.pi_pos
  have hr2_lt_r1 : r₂ < r₁ := by
    dsimp [r₂, r₁]
    exact div_lt_div_of_pos_right (Real.arcsin_lt_arcsin (by linarith) hy2_lt_y1 (by linarith)) Real.pi_pos
  have hr1_lt_r3 : r₁ < r₃ := by
    dsimp [r₁, r₃]
    exact div_lt_div_of_pos_right (Real.arcsin_lt_arcsin (by linarith) hy1_lt_y3 (by linarith)) Real.pi_pos
  have hr3_lt_d2 : r₃ < δ / 2 := by
    dsimp [r₃]
    rw [div_lt_iff₀ Real.pi_pos, mul_comm (δ / 2) Real.pi]
    have harc : Real.arcsin (Real.sin (Real.pi * (δ / 2))) = Real.pi * (δ / 2) :=
      Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [hδ_le, Real.pi_pos])
    rw [← harc]
    exact Real.arcsin_lt_arcsin (by linarith) hy3_lt_sin hsin_le_one
  have heps_r2 : eps (r₂ : UnitAddCircle) = y₂ := by
    rw [eps_coe_of_mem_Icc hr2_pos.le (by linarith), show Real.pi * r₂ = Real.arcsin y₂ by
      dsimp [r₂]; field_simp, Real.sin_arcsin (by linarith) (by linarith)]
  have heps_r1 : eps (r₁ : UnitAddCircle) = y₁ := by
    rw [eps_coe_of_mem_Icc (by linarith) (by linarith), show Real.pi * r₁ = Real.arcsin y₁ by
      dsimp [r₁]; field_simp, Real.sin_arcsin (by linarith) (by linarith)]
  have heps_r3 : eps (r₃ : UnitAddCircle) = y₃ := by
    rw [eps_coe_of_mem_Icc (by linarith) (by linarith), show Real.pi * r₃ = Real.arcsin y₃ by
      dsimp [r₃]; field_simp, Real.sin_arcsin (by linarith) (by linarith)]
  have ha_r2 : a (r₂ : UnitAddCircle) = 0 := by
    apply a_eq_zero_of_sin_eq_neg_one
    rw [heps_r2]
    have hinv : 1 / y₂ = (3 * Real.pi / 2) + (k + 1 : ℕ) * (2 * Real.pi) := by
      dsimp [y₂]; push_cast; rw [one_div_one_div]; ring
    rw [hinv, Real.sin_add_nat_mul_two_pi]
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have ha_r3 : a (r₃ : UnitAddCircle) = 0 := by
    apply a_eq_zero_of_sin_eq_neg_one
    rw [heps_r3]
    have hinv : 1 / y₃ = (-Real.pi / 2) + (k + 1 : ℕ) * (2 * Real.pi) := by
      dsimp [y₃]; push_cast; rw [one_div_one_div]; ring
    rw [hinv, Real.sin_add_nat_mul_two_pi, neg_div, Real.sin_neg, Real.sin_pi_div_two]
  have hb_r1 : b (r₁ : UnitAddCircle) = 0 := by
    apply b_eq_zero_of_sin_eq_one
    rw [heps_r1]
    have hinv : 1 / y₁ = (Real.pi / 2) + (k + 1 : ℕ) * (2 * Real.pi) := by
      dsimp [y₁]; push_cast; rw [one_div_one_div]; ring
    rw [hinv, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  let Arc : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo r₂ r₃
  let K : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Icc r₂ r₃
  have hArc_open : IsOpen Arc := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hK_closed : IsClosed K :=
    (isCompact_Icc.image (QuotientAddGroup.continuous_mk)).isClosed
  let O₁ : Set X := {x | q x ∈ Arc ∧ 0 < x.val.2.2.im}
  let O₂ : Set X := {x | q x ∉ K} ∪ {x | x.val.2.2.im < 0}
  have hO₁ : IsOpen O₁ :=
    (hArc_open.preimage continuous_q).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
  have hO₂ : IsOpen O₂ :=
    (hK_closed.isOpen_compl.preimage continuous_q).union
      (isOpen_lt (Complex.continuous_im.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))) continuous_const)
  have hdisj : O₁ ∩ O₂ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨⟨hx1, hx2⟩, hx3 | hx3⟩
    · apply hx3
      obtain ⟨r, hr, hreq⟩ := hx1
      exact ⟨r, ⟨hr.1.le, hr.2.le⟩, hreq⟩
    · change x.val.2.2.im < 0 at hx3
      linarith
  have hV_sub : V ⊆ O₁ ∪ O₂ := by
    intro x hxV
    by_cases hxK : q x ∈ K
    · obtain ⟨r, hr, hqr⟩ := hxK
      have hq_ne : q x ≠ 0 := by
        rw [← hqr]
        intro h0
        rw [AddCircle.coe_eq_zero_iff] at h0
        obtain ⟨m, hm⟩ := h0
        simp only [zsmul_eq_mul, mul_one] at hm
        have hm0 : 0 < m := by exact_mod_cast (by linarith [hr.1] : (0 : ℝ) < m)
        have hm1 : m < 1 := by exact_mod_cast (by linarith [hr.2] : (m : ℝ) < 1)
        omega
      rcases x.prop with ⟨h0, _⟩ | ⟨_, φ, h1, h2⟩
      · exact False.elim (hq_ne h0)
      · have hx_im_ne : (c φ).im ≠ 0 := by
          intro him
          have hxU := hVU hxV
          apply hxU
          rw [h1, alpha_eq_half_of_im_eq_zero _ _ him]
        have heps_pos : 0 < eps (q x) := (eps_pos_iff _).mpr hq_ne
        have h_im_eq : x.val.2.2.im = eps (q x) * (c φ).im := by
          rw [h2, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          rfl
        rcases lt_or_gt_of_ne hx_im_ne with him_neg | him_pos
        · right
          right
          change x.val.2.2.im < 0
          rw [h_im_eq]
          exact mul_neg_of_pos_of_neg heps_pos him_neg
        · left
          refine ⟨⟨r, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, hqr⟩, ?_⟩
          · intro hr2
            have ha0 : a x.val.1 = 0 := by
              change a (q x) = 0
              rw [← hqr, ← hr2]
              exact ha_r2
            apply hVU hxV
            rw [h1, alpha_eq_half_of_a_eq_zero ha0 him_pos.le]
          · intro hr3
            have ha0 : a x.val.1 = 0 := by
              change a (q x) = 0
              rw [← hqr, hr3]
              exact ha_r3
            apply hVU hxV
            rw [h1, alpha_eq_half_of_a_eq_zero ha0 him_pos.le]
          · rw [h_im_eq]
            exact mul_pos heps_pos him_pos
    · right; left; exact hxK
  have hV2 : (V ∩ O₂).Nonempty := by
    refine ⟨p₀, hp₀V, Or.inl ?_⟩
    rintro ⟨r, hr, hr0⟩
    change (r : UnitAddCircle) = 0 at hr0
    rw [AddCircle.coe_eq_zero_iff] at hr0
    obtain ⟨m, hm⟩ := hr0
    simp only [zsmul_eq_mul, mul_one] at hm
    have hm0 : 0 < m := by exact_mod_cast (by linarith [hr.1] : (0 : ℝ) < m)
    have hm1 : m < 1 := by exact_mod_cast (by linarith [hr.2] : (m : ℝ) < 1)
    omega
  have hV1 : (V ∩ O₁).Nonempty := by
    obtain ⟨x₁, hx₁V, hqx₁⟩ := hδ_qV r₁ ⟨by linarith, by linarith⟩
    have hq_ne : q x₁ ≠ 0 := by
      rw [hqx₁]
      intro h0
      rw [AddCircle.coe_eq_zero_iff] at h0
      obtain ⟨m, hm⟩ := h0
      simp only [zsmul_eq_mul, mul_one] at hm
      have hm0 : 0 < m := by exact_mod_cast (by linarith [hr2_pos, hr2_lt_r1] : (0 : ℝ) < m)
      have hm1 : m < 1 := by exact_mod_cast (by linarith [hr1_lt_r3, hr3_lt_d2] : (m : ℝ) < 1)
      omega
    rcases x₁.prop with ⟨h0, _⟩ | ⟨_, φ, h1, h2⟩
    · exact False.elim (hq_ne h0)
    · have him_pos : 0 < (c φ).im := by
        by_contra hle
        push Not at hle
        have hb0 : b x₁.val.1 = 0 := by
          change b (q x₁) = 0
          rw [hqx₁]
          exact hb_r1
        apply hVU hx₁V
        rw [h1, alpha_eq_half_of_b_eq_zero hb0 hle]
      have h_im_pos : 0 < x₁.val.2.2.im := by
        rw [h2, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos ((eps_pos_iff _).mpr hq_ne) him_pos
      exact ⟨x₁, hx₁V, ⟨r₁, ⟨hr2_lt_r1, hr1_lt_r3⟩, hqx₁.symm⟩, h_im_pos⟩
  rcases hV_conn.subset_or_subset hO₁ hO₂ (Set.disjoint_iff_inter_eq_empty.mpr hdisj) hV_sub with hsub1 | hsub2
  · obtain ⟨x, hxV, hx2⟩ := hV2
    have hx_empty : x ∈ O₁ ∩ O₂ := ⟨hsub1 hxV, hx2⟩
    rw [hdisj] at hx_empty
    exact hx_empty
  · obtain ⟨x, hxV, hx1⟩ := hV1
    have hx_empty : x ∈ O₁ ∩ O₂ := ⟨hx1, hsub2 hxV⟩
    rw [hdisj] at hx_empty
    exact hx_empty

end MO426550Disproof

open MO426550Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426550.main) := by
  intro hmain
  have := compactSpace_X
  have := connectedSpace_X
  exact not_homeo_torus (hmain X q continuous_q surjective_q isOpenMap_q isClosedMap_q
    fiber_homeo interior_closure_fiber_empty)
