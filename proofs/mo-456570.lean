import OMAStatements.S_mo_456570

-- Problem: mo-456570 (statement written in this run, statements/mo-456570.lean)
-- Credit: @julianibarz

open Set MeasureTheory Metric Filter Topology Cardinal Module
open scoped ENNReal ContDiff NNReal Cardinal InnerProductSpace Interval
open OMA.S_mo_456570

namespace SleepingBagAux

lemma unitBall_bag : IsSleepingBag (closedBall (0 : Space 3) 1) := by
  intro curve hcurve
  refine ⟨LinearIsometryEquiv.refl ℝ _, -curve 0, by simp, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have h0 : (0 : ℝ) ∈ parameterInterval := ⟨le_rfl, zero_le_one⟩
  have hdist := eVariationOn.edist_le curve ht h0
  rw [hcurve.2.1] at hdist
  have hnorm : ‖curve t - curve 0‖ ≤ 1 := by
    rw [← dist_eq_norm, dist_edist]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hdist)
  simpa [sub_eq_add_neg] using hnorm

lemma bag_mono {X Y : Set (Space 3)} (h : X ⊆ Y) (hX : IsSleepingBag X) :
    IsSleepingBag Y := by
  intro curve hc
  obtain ⟨rot, tr, hdet, hs⟩ := hX curve hc
  exact ⟨rot, tr, hdet, hs.trans h⟩

-- Compact curve images in an open bag admit small translations and rotations.
lemma near_open_bag (ε : NNReal) (hε : 0 < ε) :
    ∃ U : Set (Space 3), IsOpen U ∧ IsSleepingBag U ∧
      volume U ≤ infimumVolume + (ε : ℝ≥0∞) := by
  have hfin : infimumVolume ≠ ⊤ := by
    apply ne_top_of_le_ne_top ((isCompact_closedBall (0 : Space 3) 1).measure_ne_top (μ := volume))
    apply sInf_le
    exact ⟨_, unitBall_bag, rfl⟩
  have hgre : infimumVolume < infimumVolume + (ε : ℝ≥0∞) := by
    exact ENNReal.lt_add_right hfin (by exact_mod_cast (ne_of_gt hε))
  obtain ⟨_, ⟨S, hS, rfl⟩, hs⟩ :=
    exists_lt_of_csInf_lt
      (show ((fun S : Set (Space 3) => volume S) '' {S | IsSleepingBag S}).Nonempty
        from ⟨_, _, unitBall_bag, rfl⟩) hgre
  obtain ⟨U, hSU, ho, hu⟩ := S.exists_isOpen_lt_of_lt (μ := volume) _ hs
  exact ⟨U, ho, bag_mono hSU hS, hu.le⟩

lemma compact_eventually_subset {X : Type*} [TopologicalSpace X]
    {K U : Set (Space 3)} (hK : IsCompact K) (hU : IsOpen U)
    {F : X → Space 3 → Space 3} (hF : Continuous (Function.uncurry F))
    {x : X} (hx : MapsTo (F x) K U) : ∀ᶠ y in 𝓝 x, MapsTo (F y) K U := by
  have hsub : {x} ×ˢ K ⊆ Function.uncurry F ⁻¹' U := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩
    change F p q ∈ U
    have hp' : p = x := mem_singleton_iff.mp hp
    exact hp'.symm ▸ hx hq
  obtain ⟨t, v, ht, _, hst, hKv, htu⟩ :=
    generalized_tube_lemma isCompact_singleton hK (hU.preimage hF) hsub
  exact Filter.mem_of_superset (ht.mem_nhds (hst (mem_singleton x)))
    (fun y hy z hz => htu (show (y, z) ∈ t ×ˢ v from ⟨hy, hKv hz⟩))

lemma card_mul_lt_continuum {a b : Cardinal} (ha : a < 𝔠) (hb : b < 𝔠) : a * b < 𝔠 :=
  (Cardinal.mul_le_max a b).trans_lt (max_lt (max_lt ha hb) aleph0_lt_continuum)

lemma card_add_lt_continuum {a b : Cardinal} (ha : a < 𝔠) (hb : b < 𝔠) : a + b < 𝔠 :=
  (Cardinal.add_le_max a b).trans_lt (max_lt (max_lt ha hb) aleph0_lt_continuum)

lemma small_union_countable {X I : Type} {f : I → Set X} (hI : #I < 𝔠)
    (hf : ∀ i, (f i).Countable) : #(⋃ i, f i) < 𝔠 := by
  refine (Cardinal.mk_iUnion_le f).trans_lt (card_mul_lt_continuum hI ?_)
  exact (ciSup_le' fun i => Cardinal.le_aleph0_iff_set_countable.mpr (hf i)).trans_lt
    aleph0_lt_continuum

lemma exists_interval_outside_small {s : Set ℝ} (hs : #s < 𝔠) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, t ∉ s := by
  by_contra! h
  exact hs.not_ge (Cardinal.mk_Ioo_real hab ▸ Cardinal.mk_le_mk_of_subset h)

lemma card_space_three_le : #(Space 3) ≤ 𝔠 := by
  refine (Cardinal.mk_le_of_injective (f := fun x : Space 3 => (x 0, x 1, x 2)) ?_).trans ?_
  · intro x y h
    ext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg (fun p => p.2.1) h
    · exact congrArg (fun p => p.2.2) h
  simp [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.continuum_mul_self]

lemma card_curve_restrictions_le : #(C(parameterInterval, Space 3)) ≤ 𝔠 := by
  have : Nonempty parameterInterval := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq parameterInterval
  refine (Cardinal.mk_le_of_injective (f := fun g : C(parameterInterval, Space 3) => g ∘ u) ?_).trans ?_
  · intro f g h
    apply ContinuousMap.ext
    intro x
    exact congrFun (hu.equalizer f.continuous g.continuous h) x
  rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id,
    ← Cardinal.continuum_power_aleph0]
  exact Cardinal.power_le_power_right card_space_three_le

noncomputable def mirror (x : Space 3) : Space 3 ≃ₗᵢ[ℝ] Space 3 :=
  (ℝ ∙ x)ᗮ.reflection

lemma mirror_apply (m x : Space 3) :
    mirror m x = x - (2 * ⟪m, x⟫_ℝ / ‖m‖ ^ 2) • m := by
  rw [mirror, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  rw [neg_sub, two_smul ℕ, ← two_smul ℝ, smul_smul, mul_div_assoc]
  rfl

lemma mirror_det {m : Space 3} (hm : m ≠ 0) :
    LinearMap.det (mirror m).toLinearEquiv.toLinearMap = -1 := by
  change LinearMap.det (ℝ ∙ m)ᗮ.reflection.toLinearMap = -1
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hm, pow_one]

noncomputable def axisRot (b c : Space 3) (t : ℝ) : Space 3 ≃ₗᵢ[ℝ] Space 3 :=
  (mirror b).trans (mirror (b + t • c))

lemma normal_sq_of_unit_pair {b c : Space 3} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hbc : ⟪b, c⟫_ℝ = 0) (t : ℝ) : ‖b + t • c‖ ^ 2 = 1 + t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have hcb : ⟪c,b⟫_ℝ = 0 := (real_inner_comm b c).trans hbc
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hcb, hbc, mul_zero, zero_add, add_zero, real_inner_self_eq_norm_sq, hb, hc,
    norm_smul, Real.norm_eq_abs, mul_one, sq_abs, one_pow]

lemma axisRot_det {b c : Space 3} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hbc : ⟪b, c⟫_ℝ = 0) (t : ℝ) :
    LinearMap.det (axisRot b c t).toLinearEquiv.toLinearMap = 1 := by
  have hb' : b ≠ 0 := by intro h; simp [h] at hb
  have hbt : b + t • c ≠ 0 := by
    intro he
    have h := normal_sq_of_unit_pair hb hc hbc t
    simp [he] at h
    nlinarith [sq_nonneg t]
  change LinearMap.det ((mirror (b + t • c)).toLinearEquiv.toLinearMap.comp
    (mirror b).toLinearEquiv.toLinearMap) = 1
  rw [LinearMap.det_comp, mirror_det hb', mirror_det hbt]
  norm_num

lemma axisRot_zero (b c : Space 3) (x : Space 3) : axisRot b c 0 x = x := by
  simp [axisRot, mirror]

lemma axisRot_continuous {b c : Space 3} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hbc : ⟪b, c⟫_ℝ = 0) : Continuous (fun p : ℝ × Space 3 => axisRot b c p.1 p.2) := by
  change Continuous (fun p : ℝ × Space 3 => mirror (b + p.1 • c) (mirror b p.2))
  simp only [mirror_apply (b + _ • c), normal_sq_of_unit_pair hb hc hbc]
  have hn : Continuous (fun p : ℝ × Space 3 => b + p.1 • c) :=
    continuous_const.add (continuous_fst.smul continuous_const)
  have hx : Continuous (fun p : ℝ × Space 3 => mirror b p.2) :=
    (mirror b).continuous.comp continuous_snd
  exact hx.sub (((continuous_const.mul (hn.inner hx)).div
    (continuous_const.add (continuous_fst.pow 2)) (fun p =>
      show (1 : ℝ) + p.1 ^ 2 ≠ 0 by positivity)).smul hn)

lemma axisRot_inner_numer {b c : Space 3} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hbc : ⟪b, c⟫_ℝ = 0) (t : ℝ) (n x : Space 3) :
    (1 + t ^ 2) * (⟪n, axisRot b c t x⟫_ℝ - ⟪n, x⟫_ℝ) =
      -2 * (⟪b,x⟫_ℝ * ⟪n,b⟫_ℝ + ⟪c,x⟫_ℝ * ⟪n,c⟫_ℝ) * t^2 +
      2 * (⟪b,x⟫_ℝ * ⟪n,c⟫_ℝ - ⟪c,x⟫_ℝ * ⟪n,b⟫_ℝ) * t := by
  change _ * (⟪n, mirror (b + t • c) (mirror b x)⟫_ℝ - _) = _
  rw [mirror_apply (b + t • c), normal_sq_of_unit_pair hb hc hbc, mirror_apply b x, hb]
  have hcb : ⟪c,b⟫_ℝ = 0 := (real_inner_comm b c).trans hbc
  simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hcb, real_inner_self_eq_norm_sq, hb,
    one_pow, div_one, mul_zero]
  field_simp [show 1 + t ^ 2 ≠ 0 by positivity]
  ring

lemma countable_quad_roots {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    {t : ℝ | a*t^2+b*t+c=0}.Countable := by
  by_cases hroot : ∃ t : ℝ, a*t^2+b*t+c=0
  · obtain ⟨s, hs⟩ := hroot
    apply (countable_singleton s |>.insert (-b/a-s)).mono
    intro t ht
    change a*t^2+b*t+c=0 at ht
    by_cases he : t = s
    · simp [he]
    have hf : (t-s) * (a*(t+s)+b)=0 := by nlinarith only [ht, hs]
    have hz := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr he)
    by_cases ha : a = 0
    · rw [ha, zero_mul, zero_add] at hz
      exact False.elim (h.elim (fun h => h ha) (fun h => h.elim (fun h => h hz)
        (fun h => h (by simpa [ha, hz] using hs))))
    · left
      apply (eq_sub_iff_add_eq).2
      apply (eq_div_iff ha).2
      linarith only [hz]
  · apply countable_empty.mono
    exact fun t ht => (hroot ⟨t, ht⟩).elim

-- For a suitable axis, incidence with a given plane is a nonzero quadratic equation.
lemma axisRot_plane_roots {b c : Space 3} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hbc : ⟪b, c⟫_ℝ = 0) (n x : Space 3) (r : ℝ)
    (hn : ⟪b,n⟫_ℝ ≠ 0 ∨ ⟪c,n⟫_ℝ ≠ 0) (hx : ⟪b,x⟫_ℝ ≠ 0 ∨ ⟪c,x⟫_ℝ ≠ 0) :
    {t : ℝ | ⟪n, axisRot b c t x⟫_ℝ = r}.Countable := by
  let d := r - ⟪n,x⟫_ℝ
  let A := -2 * (⟪b,x⟫_ℝ * ⟪n,b⟫_ℝ + ⟪c,x⟫_ℝ * ⟪n,c⟫_ℝ)
  let B := 2 * (⟪b,x⟫_ℝ * ⟪n,c⟫_ℝ - ⟪c,x⟫_ℝ * ⟪n,b⟫_ℝ)
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h
    have hN : 0 < ⟪n,b⟫_ℝ ^ 2 + ⟪n,c⟫_ℝ ^ 2 := by
      rw [real_inner_comm b n, real_inner_comm c n]
      rcases hn with h | h
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
    have hX : 0 < ⟪b,x⟫_ℝ ^ 2 + ⟪c,x⟫_ℝ ^ 2 := by
      rcases hx with h | h
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
    have hident : A^2+B^2 = 4*(⟪n,b⟫_ℝ^2+⟪n,c⟫_ℝ^2)*(⟪b,x⟫_ℝ^2+⟪c,x⟫_ℝ^2) := by
      dsimp [A, B]
      ring
    rw [h.1, h.2] at hident
    have hp := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hN) hX
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hident
    exact hp.ne' hident.symm
  have hnon : A-d ≠ 0 ∨ B ≠ 0 ∨ -d ≠ 0 := by
    by_contra! h
    have hd : d=0 := by linarith [h.2.2]
    exact hAB.elim (fun hn => hn (by linarith [h.1])) (fun hB => hB h.2.1)
  refine (countable_quad_roots hnon).mono (fun t ht => ?_)
  change (A-d)*t^2 + B*t + -d = 0
  have h := axisRot_inner_numer hb hc hbc t n x
  change ⟪n, axisRot b c t x⟫_ℝ = r at ht
  rw [ht] at h
  change (1+t^2)*d = A*t^2+B*t at h
  nlinarith only [h]

-- Critical values are null. Each regular point is isolated in its fiber.
lemma ae_countable_fibers {f : ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    ∀ᵐ y : ℝ ∂volume, {x ∈ s | f x = y}.Countable := by
  let C := {x ∈ s | deriv f x = 0}
  have hC : volume (f '' C) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fun _ => 0)
    · intro x hx
      have hd : HasDerivAt f 0 x := hx.2 ▸ (hf x hx.1).hasDerivAt
      simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hd.hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      simp
  have hC' : ∀ᵐ y : ℝ ∂volume, y ∉ f '' C := by
    rw [ae_iff]
    convert hC using 2
    ext y
    simp only [mem_ofPred_eq, not_not]
  filter_upwards [hC'] with y hy
  apply (countable_setOfPred_isolated_right_within (s := {x : ℝ | x ∈ s ∧ f x = y})).mono
  intro x hx
  have hn : deriv f x ≠ 0 := by
    intro hn
    exact hy ⟨x, ⟨hx.1, hn⟩, hx.2⟩
  have he := (hf x hx.1).hasDerivAt.eventually_ne (c := y) hn
  have hem : 𝓝[{x : ℝ | x ∈ s ∧ f x = y} ∩ Ioi x] x ≤ 𝓝[≠] x := by
    apply nhdsWithin_mono
    intro z hz
    exact mem_compl_singleton_iff.mpr (ne_of_gt hz.2)
  have hef := hem he
  refine ⟨hx, ?_⟩
  rw [← Filter.empty_mem_iff_bot]
  filter_upwards [hef, self_mem_nhdsWithin] with z hz hz'
  exact hz hz'.1.2

lemma piecewise_differentiable {d : ℕ} {γ : ℝ → Space d} (hγ : IsUnitCurve γ) :
    ∃ V : Set ℝ, V.Finite ∧ ∀ t ∈ parameterInterval \ V, DifferentiableAt ℝ γ t := by
  obtain ⟨m, b, hm, hb, hb₀, hb₁, hd⟩ := hγ.2.2
  refine ⟨range b, finite_range _, fun t ht => ?_⟩
  have hzero : b 0 < t := by
    rw [hb₀]
    exact lt_of_le_of_ne ht.1.1 (fun ht0 => ht.2 ⟨0, hb₀.trans ht0⟩)
  have hlast : t < b (Fin.last m) := by
    rw [hb₁]
    exact lt_of_le_of_ne ht.1.2 (fun ht1 => ht.2 ⟨Fin.last m, hb₁.trans ht1.symm⟩)
  have hel : ∃ j : Fin (m+1), t < b j := ⟨Fin.last m, hlast⟩
  let j := Fin.find (fun j => t < b j) hel
  have hj : t < b j := Fin.find_spec hel
  have hj0 : j ≠ 0 := by rintro hj'; rw [hj'] at hj; exact hj.not_gt hzero
  let i := j.pred hj0
  have hi : i.castSucc < j := by
    rw [← Fin.succ_pred j hj0]
    exact Fin.castSucc_lt_succ
  have hi' : b i.castSucc < t := by
    have := Fin.find_min hel hi
    exact lt_of_le_of_ne (le_of_not_gt this) (fun he => ht.2 ⟨_, he⟩)
  have ht' : t ∈ Ioo (b i.castSucc) (b i.succ) := ⟨hi', by simpa [i] using hj⟩
  exact ((hd i).differentiableOn (by simp) t (Ioo_subset_Icc_self ht')).differentiableAt
    (mem_of_superset (isOpen_Ioo.mem_nhds ht') Ioo_subset_Icc_self)

noncomputable def sphereSamples : Set (Space 3) :=
  {p | ∃ r : ℚ, 0 < r ∧ ‖p‖ ^ 2 = (r : ℝ)}

-- Solving the sphere equation for the translation gives two scalar branches.
lemma ae_sphere_intersections {g : ℝ → Space 3} {s V : Set ℝ} (hV : V.Countable)
    (hg : ∀ t ∈ s \ V, DifferentiableAt ℝ g t) :
    ∀ᵐ a : ℝ ∂volume,
      (((fun t => g t + a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) '' s) ∩
        sphereSamples).Countable := by
  let f (i : Fin 3) : ℝ → ℝ := fun t => g t i
  let w (r : ℚ) : ℝ → ℝ := fun t => (r : ℝ) - f 1 t ^ 2 - f 2 t ^ 2
  let p (r : ℚ) : ℝ → ℝ := fun t => Real.sqrt (w r t) - f 0 t
  let n (r : ℚ) : ℝ → ℝ := fun t => -Real.sqrt (w r t) - f 0 t
  have hf (i : Fin 3) (t : ℝ) (ht : t ∈ s \ V) : DifferentiableAt ℝ (f i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp t (hg t ht)
  have hw (r : ℚ) (t : ℝ) (ht : t ∈ s \ V) : DifferentiableAt ℝ (w r) t :=
    ((differentiableAt_const (r : ℝ)).sub ((hf 1 t ht).pow 2)).sub ((hf 2 t ht).pow 2)
  have hp (r : ℚ) : ∀ᵐ a : ℝ ∂volume,
      {t ∈ (s \ V) ∩ {t | 0 < w r t} | p r t = a}.Countable :=
    ae_countable_fibers fun t ht => ((hw r t ht.1).sqrt (ne_of_gt ht.2)).sub (hf 0 t ht.1)
  have hn (r : ℚ) : ∀ᵐ a : ℝ ∂volume,
      {t ∈ (s \ V) ∩ {t | 0 < w r t} | n r t = a}.Countable :=
    ae_countable_fibers fun t ht => (((hw r t ht.1).sqrt (ne_of_gt ht.2)).neg).sub (hf 0 t ht.1)
  have hz : ∀ᵐ a : ℝ ∂volume, {t ∈ s \ V | -f 0 t = a}.Countable :=
    ae_countable_fibers fun t ht => (hf 0 t ht).neg
  filter_upwards [ae_all_iff.mpr hp, ae_all_iff.mpr hn, hz] with a haP haN haZ
  let k : ℝ → Space 3 := fun t => g t + a • EuclideanSpace.single 0 1
  have hcount (r : ℚ) : {t ∈ s | ‖k t‖ ^ 2 = (r : ℝ)}.Countable := by
    apply (hV.union ((haZ.union (haP r)).union (haN r))).mono
    intro t ht
    by_cases htv : t ∈ V
    · exact Or.inl htv
    have hcompl : t ∈ s \ V := ⟨ht.1, htv⟩
    have he : (f 0 t + a) ^ 2 = w r t := by
      have h := ht.2
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h
      simp [k] at h
      dsimp [w, f]
      nlinarith
    right
    rcases (sq_nonneg (f 0 t + a)).lt_or_eq with hpos | hzero
    · have hwpos : 0 < w r t := he ▸ hpos
      have hsqrt : (Real.sqrt (w r t)) ^ 2 = (f 0 t + a) ^ 2 :=
        (Real.sq_sqrt hwpos.le).trans he.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqrt with h | h
      · exact Or.inl (Or.inr ⟨⟨hcompl, hwpos⟩, by dsimp [p]; linarith⟩)
      · exact Or.inr ⟨⟨hcompl, hwpos⟩, by dsimp [n]; linarith⟩
    · have h : f 0 t + a = 0 := sq_eq_zero_iff.mp hzero.symm
      exact Or.inl (Or.inl ⟨hcompl, by linarith⟩)
  apply (countable_iUnion (fun r : ℚ => (hcount r).image k)).mono
  rintro x ⟨⟨t, ht, rfl⟩, r, _, hr⟩
  exact mem_iUnion.mpr ⟨r, t, ⟨ht, hr⟩, rfl⟩

abbrev E3 := Space 3
abbrev Flat := AffineSubspace ℝ E3

lemma closed_flat (P : Flat) : IsClosed (P : Set E3) :=
  (P.isClosed_direction_iff).mp P.direction.closed_of_finiteDimensional

lemma flat_eq_of_le_of_dim_eq {P Q : Flat} (h : P ≤ Q)
    (hP : (P : Set E3).Nonempty) (hd : finrank ℝ P.direction = finrank ℝ Q.direction) : P = Q := by
  obtain ⟨p, hp⟩ := hP
  exact (AffineSubspace.eq_iff_direction_eq_of_mem hp (h hp)).2
    (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le h) hd)

lemma triple_rank_le_two (x y z : E3) :
    finrank ℝ (affineSpan ℝ ({x, y, z} : Set E3)).direction ≤ 2 := by
  rw [direction_affineSpan]
  exact (finrank_vectorSpan_insert_le_set ℝ ({y, z} : Set E3) x).trans
    (Nat.add_le_add_right (collinear_pair ℝ y z).finrank_le_one 1)

lemma exists_plane_normal (x y z : E3) :
    ∃ n : E3, n ≠ 0 ∧ ∀ p ∈ (affineSpan ℝ ({x,y,z} : Set E3) : Set E3),
      ⟪n,p⟫_ℝ = ⟪n,x⟫_ℝ := by
  let P : Flat := affineSpan ℝ ({x,y,z} : Set E3)
  have hP : P.direction ≠ ⊤ := by
    intro h
    have Hd := triple_rank_le_two x y z
    change finrank ℝ P.direction ≤ 2 at Hd
    rw [h, finrank_top, finrank_euclideanSpace_fin] at Hd
    omega
  have h' : P.directionᗮ ≠ ⊥ := by simpa [Submodule.orthogonal_eq_bot_iff] using hP
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h'
  refine ⟨n, hn0, fun p hp => ?_⟩
  have hx : x ∈ P := mem_affineSpan ℝ (by simp : x ∈ ({x,y,z} : Set E3))
  have hz := (Submodule.mem_orthogonal' _ n).mp hn (p - x) (P.vsub_mem_direction hp hx)
  rw [inner_sub_right] at hz
  linarith

lemma triple_spans_plane (P : Flat) (hP : finrank ℝ P.direction ≤ 2)
    {x y z : E3} (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (h : ¬ Collinear ℝ ({x,y,z} : Set E3)) : affineSpan ℝ ({x,y,z} : Set E3) = P := by
  have hle : affineSpan ℝ ({x,y,z} : Set E3) ≤ P := by
    rw [affineSpan_le]
    simp [insert_subset_iff, hx, hy, hz]
  apply flat_eq_of_le_of_dim_eq hle ⟨x, mem_affineSpan ℝ (by simp)⟩
  have hr : 1 < finrank ℝ (affineSpan ℝ ({x,y,z} : Set E3)).direction := by
    rw [direction_affineSpan]
    exact lt_of_not_ge (fun hh => h (collinear_iff_finrank_le_one.mpr hh))
  have hm := Submodule.finrank_mono (AffineSubspace.direction_le hle)
  omega

lemma collinear_of_triples {A : Set E3}
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, Collinear ℝ ({x,y,z} : Set E3)) : Collinear ℝ A := by
  by_cases he : ∃ x ∈ A, ∃ y ∈ A, x ≠ y
  · obtain ⟨x, hx, y, hy, hxy⟩ := he
    have hl : Collinear ℝ ((affineSpan ℝ ({x,y} : Set E3) : Flat) : Set E3) := by
      rw [Collinear, ← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
      exact collinear_pair ℝ x y
    apply hl.subset
    intro z hz
    have hc := h z hz x hx y hy
    exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxy
  · have hs : A.Subsingleton := by
      intro x hx y hy
      exact not_ne_iff.mp (fun hxy => he ⟨x,hx,y,hy,hxy⟩)
    rcases A.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · exact collinear_empty ℝ E3
    · exact (collinear_singleton ℝ x).subset (fun y hy => mem_singleton_iff.mpr (hs hy hx))

lemma line_from_collinear {A : Set E3} (hA : Collinear ℝ A) :
    ∃ P : Flat, finrank ℝ P.direction ≤ 1 ∧ A ⊆ (P : Set E3) := by
  exact ⟨affineSpan ℝ A, by rw [direction_affineSpan]; exact hA.finrank_le_one,
    subset_affineSpan ℝ A⟩

-- Before the first stage with a noncollinear triple, all samples in the plane are collinear.
-- That triple prevents any later stage from contributing samples to the plane.
lemma sample_union_in_curve_and_line {I : Type*} [LinearOrder I] [WellFoundedLT I]
    {K : I → Set E3} {D : Set E3}
    (havoid : ∀ i, ∀ x ∈ ⋃ j : Iio i, K j.1 ∩ D,
      ∀ y ∈ ⋃ j : Iio i, K j.1 ∩ D, ∀ z ∈ ⋃ j : Iio i, K j.1 ∩ D,
        Disjoint (K i ∩ D) (affineSpan ℝ ({x,y,z} : Set E3) : Set E3))
    (P : Flat) (hP : finrank ℝ P.direction ≤ 2) :
    ∃ (K₀ : Option I) (L : Flat), finrank ℝ L.direction ≤ 1 ∧
       (⋃ i, K i ∩ D) ∩ (P : Set E3) ⊆
        (K₀.elim ∅ K) ∪ (L : Set E3) := by
  classical
  let A : I → Set E3 := fun i => (K i ∩ D) ∩ (P : Set E3)
  let B (i : I) := ⋃ j : Iic i, A j.1
  let C (i : I) := ⋃ j : Iio i, A j.1
  have hsplit : (⋃ i, K i ∩ D) ∩ (P : Set E3) = ⋃ i, A i := by
    rw [iUnion_inter]
  rw [hsplit]
  by_cases hb : ∃ i, ¬ Collinear ℝ (B i)
  · let i := WellFounded.min wellFounded_lt {i | ¬ Collinear ℝ (B i)} hb
    have hi : ¬ Collinear ℝ (B i) := WellFounded.min_mem wellFounded_lt _ hb
    have hearly (j : I) (hj : j < i) : Collinear ℝ (B j) := by
      by_contra hc
      exact (WellFounded.not_lt_min wellFounded_lt {i | ¬ Collinear ℝ (B i)} hc) hj
    have hc : Collinear ℝ (C i) := by
      apply collinear_of_triples
      intro x hx y hy z hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hy
      obtain ⟨l, hl⟩ := mem_iUnion.mp hz
      let m := max j.1 (max k.1 l.1)
      have hm : m < i := max_lt j.2 (max_lt k.2 l.2)
      apply (hearly m hm).subset
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_iUnion.mpr ⟨⟨j.1, le_max_left _ _⟩, hj⟩,
        mem_iUnion.mpr ⟨⟨k.1, (le_max_left _ _).trans (le_max_right _ _)⟩, hk⟩,
        mem_iUnion.mpr ⟨⟨l.1, (le_max_right _ _).trans (le_max_right _ _)⟩, hl⟩⟩
    obtain ⟨L, hL, hCL⟩ := line_from_collinear hc
    have htr : ∃ x ∈ B i, ∃ y ∈ B i, ∃ z ∈ B i, ¬ Collinear ℝ ({x,y,z} : Set E3) := by
      by_contra! hh
      exact hi (collinear_of_triples hh)
    obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := htr
    have hBP : B i ⊆ (P : Set E3) := by
      rintro v hv
      obtain ⟨j,hj⟩ := mem_iUnion.mp hv
      exact hj.2
    have hspan : affineSpan ℝ ({x,y,z} : Set E3) = P :=
      triple_spans_plane P hP (hBP hx) (hBP hy) (hBP hz) hxyz
    refine ⟨some i, L, hL, ?_⟩
    intro p hp
    obtain ⟨j, hj⟩ := mem_iUnion.mp hp
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact Or.inr (hCL (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩))
    · exact Or.inl hj.1.1
    · have hsmall : B i ⊆ ⋃ k : Iio j, K k.1 ∩ D := by
        intro v hv
        obtain ⟨k,hk⟩ := mem_iUnion.mp hv
        exact mem_iUnion.mpr ⟨⟨k.1, k.2.trans_lt hij⟩,hk.1⟩
      exact False.elim (disjoint_left.mp (havoid j x (hsmall hx) y (hsmall hy) z (hsmall hz))
        hj.1 (hspan.symm ▸ hj.2))
  · have hn : ∀ i, Collinear ℝ (B i) := by simpa using hb
    have hc : Collinear ℝ (⋃ i, A i) := by
      apply collinear_of_triples
      intro x hx y hy z hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hy
      obtain ⟨l, hl⟩ := mem_iUnion.mp hz
      apply (hn (max j (max k l))).subset
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_iUnion.mpr ⟨⟨j, le_max_left _ _⟩, hj⟩,
        mem_iUnion.mpr ⟨⟨k, (le_max_left _ _).trans (le_max_right _ _)⟩, hk⟩,
        mem_iUnion.mpr ⟨⟨l, (le_max_right _ _).trans (le_max_right _ _)⟩, hl⟩⟩
    obtain ⟨L, hL, hCL⟩ := line_from_collinear hc
    exact ⟨none, L, hL, fun _ hp => Or.inr (hCL hp)⟩

noncomputable def coordUnit (d : ℕ) (i : Fin d) : Space d := EuclideanSpace.single i 1

lemma norm_coordUnit {d : ℕ} (i : Fin d) : ‖coordUnit d i‖ = 1 := by
  simp [coordUnit]

lemma inner_coordUnit {d : ℕ} (i : Fin d) (x : Space d) : ⟪coordUnit d i,x⟫_ℝ = x i := by
  simp [coordUnit, EuclideanSpace.inner_single_left]

noncomputable def axisTangent (t : ℝ) : Space 3 :=
  let u := coordUnit 3 1 + t • coordUnit 3 2
  ‖u‖⁻¹ • u

lemma axis_tangent_invariants (t : ℝ) :
    ‖axisTangent t‖ = 1 ∧ ⟪coordUnit 3 0,axisTangent t⟫_ℝ = 0 := by
  have h12 : ⟪coordUnit 3 1, coordUnit 3 2⟫_ℝ = 0 := by
    rw [inner_coordUnit]
    simp [coordUnit]
  have hne : ‖coordUnit 3 1 + t • coordUnit 3 2‖ ≠ 0 := by
    have := normal_sq_of_unit_pair (norm_coordUnit (1 : Fin 3)) (norm_coordUnit (2 : Fin 3)) h12 t
    intro hz
    rw [hz] at this
    nlinarith [sq_nonneg t]
  constructor
  · rw [axisTangent, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ hne
  · rw [axisTangent, real_inner_smul_right, inner_add_right, real_inner_smul_right]
    simp only [inner_coordUnit]
    simp [coordUnit]

lemma axis_tangent_bad_countable {x : Space 3} (hx : x ≠ 0) :
    {t : ℝ | ⟪coordUnit 3 0,x⟫_ℝ = 0 ∧ ⟪axisTangent t,x⟫_ℝ = 0}.Countable := by
  by_cases h0 : x 0 = 0
  · have h12 : x 2 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      apply hx
      ext i
      fin_cases i
      · exact h0
      · exact h.2
      · exact h.1
    apply (countable_quad_roots (a := 0) (b := x 2) (c := x 1) (Or.inr h12)).mono
    intro t ht
    have he := ht.2
    rw [axisTangent, real_inner_smul_left, mul_eq_zero] at he
    have hne : ‖coordUnit 3 1 + t • coordUnit 3 2‖ ≠ 0 := by
      intro he
      have h := congrArg (fun v : Space 3 => v 1) (norm_eq_zero.mp he)
      simp [coordUnit] at h
    have he' := he.resolve_left (inv_ne_zero hne)
    rw [inner_add_left, real_inner_smul_left, inner_coordUnit, inner_coordUnit] at he'
    change 0 * t^2 + x 2 * t + x 1 = 0
    linarith
  · apply countable_empty.mono
    intro t ht
    exact False.elim (h0 ((inner_coordUnit (0 : Fin 3) x).symm.trans ht.1))

lemma rotate_avoiding_planes {J : Type} (hJ : #J < 𝔠)
    (n : J → Space 3) (r : J → ℝ) (hn : ∀ j, n j ≠ 0)
    {A K U : Set (Space 3)} (hA : A.Countable) (hA0 : 0 ∉ A)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ R : Space 3 ≃ₗᵢ[ℝ] Space 3,
      LinearMap.det R.toLinearEquiv.toLinearMap = 1 ∧ MapsTo R K U ∧
      ∀ x ∈ A, ∀ j, ⟪n j,R x⟫_ℝ ≠ r j := by
  let b := coordUnit 3 0
  let v : J ⊕ A → Space 3 := Sum.elim n Subtype.val
  have hv (j : J ⊕ A) : v j ≠ 0 := by
    cases j with
    | inl j => exact hn j
    | inr x => exact fun hx => hA0 (hx ▸ x.2)
  have hA' : #A < 𝔠 := (Cardinal.le_aleph0_iff_set_countable.mpr hA).trans_lt aleph0_lt_continuum
  let bad := ⋃ j : J ⊕ A, {t : ℝ | ⟪b,v j⟫_ℝ = 0 ∧ ⟪axisTangent t,v j⟫_ℝ = 0}
  have hbcard : #bad < 𝔠 := by
    apply small_union_countable
    · simpa [Cardinal.mk_sum] using card_add_lt_continuum hJ hA'
    · exact fun j => axis_tangent_bad_countable (hv j)
  obtain ⟨a, _, ha⟩ := exists_interval_outside_small hbcard (zero_lt_one : (0:ℝ) < 1)
  let c := axisTangent a
  have hb : ‖b‖ = 1 := norm_coordUnit _
  have ⟨hc, hbc⟩ := axis_tangent_invariants a
  have hgood (j : J ⊕ A) : ⟪b,v j⟫_ℝ ≠ 0 ∨ ⟪c,v j⟫_ℝ ≠ 0 := by
    by_contra! h
    exact ha (mem_iUnion.mpr ⟨j, h⟩)
  have hev : ∀ᶠ t : ℝ in 𝓝 0, MapsTo (axisRot b c t) K U :=
    compact_eventually_subset hK hU (axisRot_continuous hb hc hbc)
      (fun x hx => by simpa [axisRot_zero] using hKU hx)
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev
  let badRot := ⋃ i : J × A, {t : ℝ | ⟪n i.1,axisRot b c t i.2.1⟫_ℝ = r i.1}
  have hbRot : #badRot < 𝔠 := by
    apply small_union_countable
    · simpa [Cardinal.mk_prod] using card_mul_lt_continuum hJ hA'
    · intro i
      exact axisRot_plane_roots hb hc hbc _ _ _ (hgood (Sum.inl i.1)) (hgood (Sum.inr i.2))
  obtain ⟨t, ht, ht'⟩ := exists_interval_outside_small hbRot (hlu.1.trans hlu.2)
  refine ⟨axisRot b c t, axisRot_det hb hc hbc t, hsub ht, fun x hx j he => ?_⟩
  exact ht' (mem_iUnion.mpr ⟨(j,⟨x,hx⟩), he⟩)

def PlacedIn (U : Set E3) (γ : ℝ → E3) (K : Set E3) : Prop :=
  K ⊆ U ∧ ∃ R : E3 ≃ₗᵢ[ℝ] E3, ∃ a : E3,
    LinearMap.det R.toLinearEquiv.toLinearMap = 1 ∧
    K = (fun t => R (γ t) + a) '' parameterInterval

def AvoidsTriples (K A : Set E3) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    Disjoint (K ∩ sphereSamples) (affineSpan ℝ ({x,y,z} : Set E3) : Set E3)

lemma sample_rot_mem (R : E3 ≃ₗᵢ[ℝ] E3) (x : E3) : R x ∈ sphereSamples ↔ x ∈ sphereSamples := by
  simp only [sphereSamples, mem_ofPred_eq, LinearIsometryEquiv.norm_map]

lemma exists_good_placement {U : Set E3} (hU : IsOpen U) (hbag : IsSleepingBag U)
    {γ : ℝ → E3} (hγ : IsUnitCurve γ) {A : Set E3} (hA : #A < 𝔠) :
    ∃ K, PlacedIn U γ K ∧ (K ∩ sphereSamples).Countable ∧ AvoidsTriples K A := by
  classical
  obtain ⟨R, b, hR, hRU⟩ := hbag γ hγ
  let g : ℝ → E3 := fun t => R (γ t) + b
  have hcg : ContinuousOn g parameterInterval := (R.continuous.comp_continuousOn hγ.1).add continuousOn_const
  have hk : IsCompact (g '' parameterInterval) := isCompact_Icc.image_of_continuousOn hcg
  let e := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hev : ∀ᶠ a : ℝ in 𝓝 0, MapsTo (fun q : E3 => q + a • e) (g '' parameterInterval) U :=
    compact_eventually_subset hk hU (continuous_snd.add (continuous_fst.smul continuous_const))
      (fun x hx => by simpa using hRU hx)
  obtain ⟨V, hV, hVγ⟩ := piecewise_differentiable hγ
  have hgd : ∀ t ∈ parameterInterval \ V, DifferentiableAt ℝ g t := by
    intro t ht
    exact (R.toContinuousLinearEquiv.differentiableAt.comp t (hVγ t ht)).add (differentiableAt_const b)
  obtain ⟨l,u,hlu,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev
  have hfreq : ∃ᵐ a : ℝ ∂volume, a ∈ Ioo l u := frequently_ae_iff.mpr (by
    rw [show {a : ℝ | a ∈ Ioo l u} = Ioo l u from rfl, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hlu.1.trans hlu.2))).ne')
  obtain ⟨a, ha, haCount⟩ := (hfreq.and_eventually (ae_sphere_intersections hV.countable hgd)).exists
  let f : ℝ → E3 := fun t => g t + a • e
  let K := f '' parameterInterval
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn (hcg.add continuousOn_const)
  have hKU : K ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hsub ha (mem_image_of_mem g ht)
  let J := A × A × A
  have hJ : #J < 𝔠 := by
    simpa [J, Cardinal.mk_prod] using card_mul_lt_continuum hA (card_mul_lt_continuum hA hA)
  choose n hn hnPlane using fun j : J => exists_plane_normal j.1.1 j.2.1.1 j.2.2.1
  have h0 : (0 : E3) ∉ K ∩ sphereSamples := by
    rintro ⟨_, r, hr, he⟩
    have h : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    simp at he
    exact h.ne' he.symm
  obtain ⟨R', hR', hR'U, hav⟩ := rotate_avoiding_planes hJ n (fun j => ⟪n j,j.1.1⟫_ℝ)
    hn haCount h0 hK hU hKU
  let K' := R' '' K
  have hK' : K' ∩ sphereSamples = R' '' (K ∩ sphereSamples) := by
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hs⟩
      exact ⟨p, ⟨hp, (sample_rot_mem R' p).mp hs⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_image_of_mem _ hp.1, (sample_rot_mem R' p).mpr hp.2⟩
  refine ⟨K', ⟨?_, R.trans R', R' (b + a • e), ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hR'U hx
  · change LinearMap.det (R'.toLinearEquiv.toLinearMap.comp R.toLinearEquiv.toLinearMap) = 1
    rw [LinearMap.det_comp, hR, hR', mul_one]
  · change R' '' (f '' parameterInterval) = _
    rw [image_image]
    congr 1
    funext t
    change R' (R (γ t) + b + a • e) = R' (R (γ t)) + R' (b + a • e)
    rw [add_assoc, map_add]
  · rw [hK']
    exact haCount.image _
  · intro x hx y hy z hz
    rw [hK']
    apply disjoint_left.mpr
    rintro _ ⟨p, hp, rfl⟩ hmem
    exact hav p hp (⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩) (hnPlane (⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩) (R' p) hmem)

-- Every initial segment contributes fewer than continuum many sample points.
lemma choose_placements {I : Type} [LinearOrder I] [WellFoundedLT I]
    (hI : ∀ i : I, #(Iio i) < 𝔠) {U : Set E3} (hU : IsOpen U) (hbag : IsSleepingBag U)
    (γ : I → ℝ → E3) (hγ : ∀ i, IsUnitCurve (γ i)) :
    ∃ K : I → Set E3, (∀ i, PlacedIn U (γ i) (K i)) ∧
      ∀ i, AvoidsTriples (K i) (⋃ j : Iio i, K j.1 ∩ sphereSamples) := by
  classical
  let T (i : I) := {K : Set E3 // PlacedIn U (γ i) K ∧ (K ∩ sphereSamples).Countable}
  let step (i : I) (g : ∀ j < i, T j) := ⋃ j : Iio i, (g j.1 j.2).1 ∩ sphereSamples
  have he (i : I) (g : ∀ j < i, T j) : ∃ k : T i, AvoidsTriples k.1 (step i g) := by
    obtain ⟨K,hK,hc,ha⟩ := exists_good_placement hU hbag (hγ i)
      (small_union_countable (hI i) (fun j : Iio i => (g j.1 j.2).2.2))
    exact ⟨⟨K,hK,hc⟩,ha⟩
  let F : ∀ i : I, T i := wellFounded_lt.fix (fun i g => (he i g).choose)
  refine ⟨fun i => (F i).1, fun i => (F i).2.1, ?_⟩
  intro i
  change AvoidsTriples (F i).1 (step i (fun j _ => F j))
  have hsel := (he i (fun j _ => F j)).choose_spec
  have hF : F i = (he i (fun j _ => F j)).choose := WellFounded.fix_eq _ _ _
  rw [hF]
  exact hsel

abbrev UnitRestrictions := {f : C(parameterInterval, E3) //
  ∃ γ : ℝ → E3, IsUnitCurve γ ∧ ∀ t : parameterInterval, f t = γ t.1}

lemma enumerate_unit_curves :
    ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I),
      (∀ i : I, #(Iio i) < 𝔠) ∧
      ∃ γ : I → ℝ → E3, (∀ i, IsUnitCurve (γ i)) ∧
        ∀ f : ℝ → E3, IsUnitCurve f → ∃ i, EqOn (γ i) f parameterInterval := by
  classical
  let I := (Cardinal.mk UnitRestrictions).ord.ToType
  have hc : #I = #UnitRestrictions := by simp [I, Cardinal.mk_toType]
  let e : I ≃ UnitRestrictions := (Cardinal.eq.mp hc).some
  have hi : ∀ i : I, #(Iio i) < 𝔠 := fun i =>
    (Cardinal.mk_Iio_lt i (by simp [I, Cardinal.mk_toType])).trans_le
      (hc.le.trans ((Cardinal.mk_subtype_le _).trans card_curve_restrictions_le))
  choose γ hγ heq using fun i : I => (e i).2
  refine ⟨I, inferInstance, inferInstance, hi, γ, hγ, fun f hf => ?_⟩
  let g : C(parameterInterval, E3) := ⟨fun t => f t.1, continuousOn_iff_continuous_domRestrict.mp hf.1⟩
  obtain ⟨i, hi⟩ := e.surjective (⟨g, f, hf, fun _ => rfl⟩ : UnitRestrictions)
  refine ⟨i, fun t ht => ?_⟩
  have h := heq i ⟨t, ht⟩
  rw [hi] at h
  exact h.symm

lemma unit_image_hausdorff {d : ℕ} {γ : ℝ → Space d} (hγ : IsUnitCurve γ) :
    μH[1] (γ '' parameterInterval) < ⊤ := by
  let I := parameterInterval
  have ha : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hBV : BoundedVariationOn γ I := by
    change eVariationOn γ I ≠ ⊤
    rw [hγ.2.1]
    exact ENNReal.one_ne_top
  let v := variationOnFromTo γ I 0
  let f := naturalParameterization γ I 0
  have hspeed : HasUnitSpeedOn f (v '' I) := has_unit_speed_naturalParameterization γ hBV.locallyBoundedVariationOn ha
  have hLip : LipschitzOnWith 1 f (v '' I) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    wlog hab : a ≤ b generalizing a b
    · rw [dist_comm (f a), dist_comm a]
      exact this b hb a ha (le_of_not_ge hab)
    have h := eVariationOn.edist_le f (show a ∈ (v '' I) ∩ Icc a b from ⟨ha, le_rfl, hab⟩)
      (show b ∈ (v '' I) ∩ Icc a b from ⟨hb, hab, le_rfl⟩)
    have hv := hspeed ha hb
    simp only [NNReal.coe_one, one_mul] at hv
    rw [hv] at h
    rw [dist_edist, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab), NNReal.coe_one, one_mul]
    exact ENNReal.toReal_le_of_le_ofReal (sub_nonneg.mpr hab) h
  have hv : v '' I ⊆ I := by
    rintro _ ⟨b, hb, rfl⟩
    have he : 0 ≤ b := hb.1
    change 0 ≤ v b ∧ v b ≤ 1
    rw [show v b = (eVariationOn γ (I ∩ Icc 0 b)).toReal from variationOnFromTo.eq_of_le _ _ he]
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    apply ENNReal.toReal_le_of_le_ofReal zero_le_one
    rw [ENNReal.ofReal_one, ← hγ.2.1]
    exact eVariationOn.mono γ inter_subset_left
  have hImage : γ '' I ⊆ f '' (v '' I) := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨v b, mem_image_of_mem _ hb,
      edist_eq_zero.mp (edist_naturalParameterization_eq_zero hBV.locallyBoundedVariationOn ha hb)⟩
  calc
    μH[1] (γ '' I) ≤ μH[1] (f '' (v '' I)) := measure_mono hImage
    _ ≤ (1 : ℝ≥0∞) := by
      have H := hLip.hausdorffMeasure_image_le (d := 1) zero_le_one
      simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at H
      refine H.trans ((measure_mono hv).trans ?_)
      rw [hausdorffMeasure_real]
      norm_num [I, parameterInterval, Real.volume_Icc]
    _ < ⊤ := ENNReal.one_lt_top

lemma placed_unit_image_hausdorff {γ : ℝ → Space 3} (hγ : IsUnitCurve γ)
    (R : Space 3 ≃ₗᵢ[ℝ] Space 3) (a : Space 3) :
    μH[1] ((fun t => R (γ t) + a) '' parameterInterval) < ⊤ := by
  let f : Space 3 → Space 3 := fun x => R x + a
  have hf : Isometry f := (IsometryEquiv.vaddConst a).isometry.comp R.isometry
  change μH[1] ((f ∘ γ) '' parameterInterval) < ⊤
  have hset : (f ∘ γ) '' parameterInterval = f '' (γ '' parameterInterval) :=
    (image_image f γ parameterInterval).symm
  rw [hset, hf.hausdorffMeasure_image (Or.inl zero_le_one)]
  exact unit_image_hausdorff hγ

noncomputable def bend {d : ℕ} (u v : Space d) (t : ℝ) : Space d :=
  min t (1/2) • u + max (t - 1/2) 0 • v

lemma bend_left {d : ℕ} (u v : Space d) {t : ℝ} (ht : t ≤ 1/2) :
    bend u v t = t • u := by
  simp only [bend, min_eq_left ht, max_eq_right (sub_nonpos.mpr ht), zero_smul, add_zero]

lemma bend_right {d : ℕ} (u v : Space d) {t : ℝ} (ht : 1/2 ≤ t) :
    bend u v t = (1/2:ℝ) • u + (t-1/2) • v := by
  simp only [bend, min_eq_right ht, max_eq_left (sub_nonneg.mpr ht)]

lemma variation_of_isometry_on {d : ℕ} {f : ℝ → Space d} (hf : Isometry f) (a b : ℝ) :
    eVariationOn f (Icc a b) = ENNReal.ofReal (b-a) := by
  rw [← eVariationOn_id_Icc]
  simp only [eVariationOn, hf.edist_eq, id_eq]

lemma unit_bend {d : ℕ} {u v : Space d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : IsUnitCurve (bend u v) := by
  have hleft : EqOn (bend u v) (fun t : ℝ => t • u) (Icc 0 (1/2)) :=
    fun _ ht => bend_left _ _ ht.2
  have hright : EqOn (bend u v) (fun t : ℝ => (1/2:ℝ) • u + (t-1/2) • v) (Icc (1/2) 1) :=
    fun _ ht => bend_right _ _ ht.1
  have hiso (w : Space d) (hw : ‖w‖ = 1) (a : ℝ) (b : Space d) :
      Isometry (fun t : ℝ => b + (t-a) • w) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hw, mul_one]
    congr 1
    ring
  refine ⟨(?_ : Continuous (bend u v)).continuousOn, ?_, ?_⟩
  · unfold bend
    exact (continuous_id.min continuous_const).smul continuous_const |>.add
      (((continuous_id.sub continuous_const).max continuous_const).smul continuous_const)
  · have ha : (0:ℝ) ≤ 1/2 := by norm_num
    have hb : (1/2:ℝ) ≤ 1 := by norm_num
    rw [parameterInterval, ← Icc_union_Icc_eq_Icc ha hb,
      eVariationOn.union _ (isGreatest_Icc ha) (isLeast_Icc hb),
      eVariationOn.congr hleft, eVariationOn.congr hright]
    have h₁ : Isometry (fun t : ℝ => t • u) := by simpa using hiso u hu 0 0
    rw [variation_of_isometry_on h₁, variation_of_isometry_on (hiso v hv (1/2) ((1/2:ℝ) • u)),
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    norm_num
  · let b : Fin 3 → ℝ := ![0, 1/2, 1]
    refine ⟨2, b, by decide, ?_, rfl, rfl, ?_⟩
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · change (0 : ℝ) < 1/2
        norm_num
      · change (1/2 : ℝ) < 1
        norm_num
    · intro i
      fin_cases i
      · exact (contDiff_id.smul contDiff_const).contDiffOn.congr hleft
      · exact (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)).contDiffOn.congr hright

lemma pair_rank_one {x y : E3} (h : x ≠ y) :
    finrank ℝ (affineSpan ℝ ({x,y} : Set E3)).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr h)]

lemma pair_spans_line (L : Flat) (hL : finrank ℝ L.direction ≤ 1)
    {x y : E3} (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) : affineSpan ℝ ({x,y} : Set E3) = L := by
  have hle := affineSpan_pair_le_of_mem_of_mem hx hy
  apply flat_eq_of_le_of_dim_eq hle ⟨x, mem_affineSpan ℝ (by simp)⟩
  have h := pair_rank_one hne
  have hm := Submodule.finrank_mono (AffineSubspace.direction_le hle)
  omega

lemma distinct_lines_inter_subsingleton {L M : Flat}
    (hL : finrank ℝ L.direction ≤ 1) (hM : finrank ℝ M.direction ≤ 1) (hne : L ≠ M) :
    ((L : Set E3) ∩ (M : Set E3)).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  exact hne ((pair_spans_line L hL hx.1 hy.1 hxy).symm.trans (pair_spans_line M hM hx.2 hy.2 hxy))

-- Distinct lines meet in at most one point, so positive-length intersections are countable.
lemma countable_positive_lines {K : Set E3} (hK : IsClosed K) (hfin : μH[1] K < ⊤) :
    {L : Flat | finrank ℝ L.direction = 1 ∧ 0 < μH[1] (K ∩ (L : Set E3))}.Countable := by
  let J := {L : Flat // finrank ℝ L.direction = 1}
  let A : J → Set E3 := fun L => K ∩ (L.1 : Set E3)
  have hA : Pairwise (fun L M => AEDisjoint μH[1] (A L) (A M)) := by
    intro L M hne
    have : NullSingletonClass (μH[1] : Measure E3) := Measure.nullSingletonClass_hausdorff E3 zero_lt_one
    have hs := distinct_lines_inter_subsingleton L.2.le M.2.le (fun he => hne (Subtype.ext he))
    change μH[1] (A L ∩ A M) = 0
    have hsub : A L ∩ A M ⊆ (L.1 : Set E3) ∩ (M.1 : Set E3) := fun _ h => ⟨h.1.2,h.2.2⟩
    exact measure_mono_null hsub (hs.measure_zero μH[1])
  have hUn : μH[1] (⋃ i, A i) ≠ ⊤ := by
    have hsub : (⋃ i, A i) ⊆ K := iUnion_subset fun _ => inter_subset_left
    exact ((measure_mono hsub).trans_lt hfin).ne
  have h := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top₀ μH[1]
    (fun i : J => (hK.inter (closed_flat i.1)).measurableSet.nullMeasurableSet) hA hUn
  apply (h.image Subtype.val).mono
  intro L hL
  exact ⟨⟨L,hL.1⟩,hL.2,rfl⟩

lemma line_directions_countable (L : Flat) (hL : finrank ℝ L.direction ≤ 1) :
    {v : E3 | v ∈ L.direction ∧ ‖v‖ = 1}.Countable := by
  have h : Module.rank ℝ L.direction ≤ 1 := by
    rw [← finrank_eq_rank]
    exact_mod_cast hL
  obtain ⟨w, hw⟩ := (rank_submodule_le_one_iff' L.direction).mp h
  have hc : {a : ℝ | ‖w‖ ^ 2 * a ^ 2 + 0 * a + -1 = 0}.Countable :=
    countable_quad_roots (Or.inr (Or.inr (by norm_num)))
  apply (hc.image (fun a : ℝ => a • w)).mono
  intro v hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hw hv.1)
  use a
  refine ⟨?_,rfl⟩
  have he := hv.2
  rw [norm_smul, Real.norm_eq_abs] at he
  have hs := congrArg (fun x : ℝ => x ^ 2) he
  rw [mul_pow, sq_abs, one_pow] at hs
  change ‖w‖ ^ 2 * a ^ 2 + 0 * a + -1 = 0
  linarith only [hs]

lemma countable_directions_for_segments {K : Set E3} (hK : IsClosed K) (hfin : μH[1] K < ⊤)
    (L : Flat) (hL : finrank ℝ L.direction ≤ 1) :
    ∃ D : Set E3, D.Countable ∧ ∀ v : E3, ‖v‖ = 1 → ∀ x : E3, ∀ s : ℝ, s ≠ 0 →
      segment ℝ x (x + s • v) ⊆ K ∪ (L : Set E3) → v ∈ D := by
  let B : Set Flat := {T : Flat | finrank ℝ T.direction = 1 ∧ 0 < μH[1] (K ∩ (T : Set E3))}
  let E (T : Flat) : Set E3 := {v | v ∈ T.direction ∧ ‖v‖ = 1}
  let D := E L ∪ ⋃ T ∈ B, E T
  have hB : B.Countable := countable_positive_lines hK hfin
  have hD : D.Countable := (line_directions_countable L hL).union
    (hB.biUnion (fun T hT => line_directions_countable T hT.1.le))
  refine ⟨D,hD,fun v hv x s hs hseg => ?_⟩
  let y := x + s • v
  have hv0 : v ≠ 0 := by intro he; simp [he] at hv
  have hxy : x ≠ y := by
    intro he
    have he' : x + s • v = x + 0 := he.symm.trans (add_zero x).symm
    exact (smul_ne_zero hs hv0) (add_left_cancel he')
  let T : Flat := affineSpan ℝ ({x,y} : Set E3)
  have hT : finrank ℝ T.direction = 1 := pair_rank_one hxy
  have hVT : v ∈ T.direction := by
    have hDx : s • v ∈ T.direction := by
      have h := T.vsub_mem_direction (right_mem_affineSpan_pair ℝ x y) (left_mem_affineSpan_pair ℝ x y)
      simpa [y, vsub_eq_sub] using h
    simpa [smul_smul, inv_mul_cancel₀ hs] using T.direction.smul_mem s⁻¹ hDx
  by_cases hTL : T = L
  · exact Or.inl ⟨hTL ▸ hVT,hv⟩
  have hSegT : segment ℝ x y ⊆ (T : Set E3) :=
    T.convex.segment_subset (left_mem_affineSpan_pair ℝ x y) (right_mem_affineSpan_pair ℝ x y)
  have : NullSingletonClass (μH[1] : Measure E3) := Measure.nullSingletonClass_hausdorff E3 zero_lt_one
  have hZero := (distinct_lines_inter_subsingleton hT.le hL hTL).measure_zero (μH[1] : Measure E3)
  have hSegBoth : segment ℝ x y ⊆ (K ∩ (T : Set E3)) ∪ ((T : Set E3) ∩ (L : Set E3)) := by
    intro z hz
    exact (hseg hz).elim (fun zz => Or.inl ⟨zz,hSegT hz⟩) (fun zz => Or.inr ⟨hSegT hz,zz⟩)
  have hm : μH[1] (segment ℝ x y) ≤ μH[1] (K ∩ (T : Set E3)) :=
    (measure_mono hSegBoth).trans (by simpa only [hZero, add_zero] using
      (measure_union_le (μ := (μH[1] : Measure E3)) (K ∩ (T : Set E3)) ((T : Set E3) ∩ (L : Set E3))))
  rw [hausdorffMeasure_segment] at hm
  have hpos : 0 < μH[1] (K ∩ (T : Set E3)) := (edist_pos.mpr hxy).trans_le hm
  exact Or.inr (mem_iUnion.mpr ⟨T,mem_iUnion.mpr ⟨⟨hT,hpos⟩,⟨hVT,hv⟩⟩⟩)

-- Every nondegenerate segment has a dense set of points on the sampled spheres.
lemma segment_subset_closed_of_samples_subset {x y : E3} (hxy : x ≠ y) {K : Set E3}
    (hK : IsClosed K) (hs : segment ℝ x y ∩ sphereSamples ⊆ K) : segment ℝ x y ⊆ K := by
  let v := y - x
  let f : ℝ → E3 := AffineMap.lineMap x y
  have hf (t : ℝ) : f t = t • v + x := AffineMap.lineMap_apply_module' _ _ _
  have hcf : Continuous f := continuous_id.smul continuous_const |>.add continuous_const
  let g : ℝ → ℝ := fun t => ‖f t‖ ^ 2
  have hcg : Continuous g := hcf.norm.pow 2
  have hg (t : ℝ) : g t = ‖v‖ ^ 2 * t ^ 2 + (2 * ⟪v,x⟫_ℝ) * t + ‖x‖ ^ 2 := by
    dsimp only [g]
    rw [hf, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm v x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hl (a : ℝ) : {t : ℝ | g t = a}.Countable := by
    have hne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm))
    refine (countable_quad_roots (b := 2 * ⟪v,x⟫_ℝ) (c := ‖x‖ ^ 2 - a) (Or.inl hne)).mono ?_
    intro t ht
    change g t = a at ht
    rw [hg] at ht
    change ‖v‖ ^ 2 * t ^ 2 + (2 * ⟪v,x⟫_ℝ) * t + (‖x‖ ^ 2 - a) = 0
    linarith only [ht]
  have hfa : IsClosed (f ⁻¹' K) := hK.preimage hcf
  have hsub : Ioo (0:ℝ) 1 ⊆ f ⁻¹' K := by
    intro t ht
    by_contra hnot
    let W := Ioo (0:ℝ) 1 ∩ (f ⁻¹' K)ᶜ
    have hW : IsOpen W := isOpen_Ioo.inter hfa.isOpen_compl
    have hWt : t ∈ W := ⟨ht, hnot⟩
    obtain ⟨l,u,hlu,hV⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hW.mem_nhds hWt)
    obtain ⟨a,ha,ha'⟩ := exists_interval_outside_small
      ((Cardinal.le_aleph0_iff_set_countable.mpr (hl (g t))).trans_lt aleph0_lt_continuum) hlu.2
    have hne : g a ≠ g t := ha'
    obtain ⟨q,hql,hqu⟩ := exists_rat_btwn (min_lt_max.mpr hne.symm)
    have hq : (q : ℝ) ∈ [[g t,g a]] := ⟨hql.le,hqu.le⟩
    obtain ⟨r,hr,hqr⟩ := intermediate_value_uIcc (f := g) hcg.continuousOn hq
    rw [uIcc_of_le ha.1.le] at hr
    have hrW : r ∈ W := hV ⟨hlu.1.trans_le hr.1, hr.2.trans_lt ha.2⟩
    have hrSeg : f r ∈ segment ℝ x y := by
      rw [segment_eq_image_lineMap]
      exact ⟨r,Ioo_subset_Icc_self hrW.1,rfl⟩
    have hrS : f r ∈ sphereSamples := by
      refine ⟨q, ?_, hqr⟩
      exact_mod_cast (lt_of_le_of_lt (le_min (sq_nonneg ‖f t‖) (sq_nonneg ‖f a‖)) hql)
    exact hrW.2 (hs ⟨hrSeg,hrS⟩)
  have he : Icc (0:ℝ) 1 ⊆ f ⁻¹' K := by
    rw [← closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    exact closure_minimal hsub hfa
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t,ht,rfl⟩
  exact he ht

lemma bend_vectors {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    ∃ u v : Space 2, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u,v⟫_ℝ = s := by
  let u := coordUnit 2 0
  let v := s • u + Real.sqrt (1-s^2) • coordUnit 2 1
  have hv0 : v 0 = s := by simp [v, u, coordUnit]
  have hv1 : v 1 = Real.sqrt (1-s^2) := by simp [v, u, coordUnit]
  refine ⟨u, v, norm_coordUnit _, ?_, (inner_coordUnit _ _).trans hv0⟩
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hv0, hv1,
    Real.sq_sqrt (by nlinarith [sq_nonneg s, mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le)])]
  ring

lemma bent_segments_in_section {S : Set E3} (plane : Space 2 →ₗᵢ[ℝ] E3) (a : E3)
    (hbag : IsSleepingBag ((fun x => plane x + a) ⁻¹' S)) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    ∃ (p u v : E3), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u,v⟫_ℝ = s ∧
      segment ℝ p (p + (1/2:ℝ) • u) ⊆ S ∩ (AffineSubspace.mk' a plane.toLinearMap.range : Set E3) ∧
      segment ℝ (p + (1/2:ℝ) • u) (p + (1/2:ℝ) • u + (1/2:ℝ) • v) ⊆
        S ∩ (AffineSubspace.mk' a plane.toLinearMap.range : Set E3) := by
  obtain ⟨u,v,hu,hv,huv⟩ := bend_vectors hs
  obtain ⟨R,b,_,hplace⟩ := hbag _ (unit_bend hu hv)
  let A := plane.comp R.toLinearIsometry
  let p := plane b + a
  let M : Set E3 := S ∩ (AffineSubspace.mk' a plane.toLinearMap.range : Set E3)
  have hM (t : ℝ) (ht : t ∈ parameterInterval) : p + A (bend u v t) ∈ M := by
    have hM' : plane (R (bend u v t) + b) + a ∈ S := hplace (mem_image_of_mem _ ht)
    have he : p + A (bend u v t) = plane (R (bend u v t) + b) + a := by
      change plane b + a + plane (R (bend u v t)) = _
      rw [map_add]
      abel
    rw [he]
    refine ⟨hM', ?_⟩
    apply AffineSubspace.mem_mk'.mpr
    exact ⟨R (bend u v t) + b, by simp [vsub_eq_sub]⟩
  refine ⟨p, A u, A v, (A.norm_map u).trans hu, (A.norm_map v).trans hv,
    (A.inner_map_map u v).trans huv, ?_, ?_⟩
  · rw [segment_eq_image_lineMap]
    rintro _ ⟨t,ht,rfl⟩
    have h₀ : t/2 ∈ parameterInterval := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := hM (t/2) h₀
    rw [bend_left _ _ (by linarith [ht.2]), map_smul] at h
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul, add_comm]
    simpa only [show t * (1/2:ℝ) = t/2 by ring] using h
  · rw [segment_eq_image_lineMap]
    rintro _ ⟨t,ht,rfl⟩
    have h₀ : (1/2 + t/2) ∈ parameterInterval := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := hM (1/2 + t/2) h₀
    rw [bend_right _ _ (by linarith [ht.1]), map_add, map_smul, map_smul, ← add_assoc] at h
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul, add_comm]
    simpa only [show (1/2:ℝ) + t/2 - 1/2 = t*(1/2) by ring] using h

lemma section_fails_if_samples_thin {S K : Set E3} {L : Flat} (hL : finrank ℝ L.direction ≤ 1)
    (hK : IsClosed K) (hfin : μH[1] K < ⊤) (plane : Space 2 →ₗᵢ[ℝ] E3) (a : E3)
    (hsub : (S ∩ sphereSamples) ∩ (AffineSubspace.mk' a plane.toLinearMap.range : Set E3) ⊆
      K ∪ (L : Set E3)) : ¬ IsSleepingBag ((fun x => plane x + a) ⁻¹' S) := by
  intro hbag
  obtain ⟨D,hDc,hD⟩ := countable_directions_for_segments hK hfin L hL
  let Bad := (fun p : E3 × E3 => ⟪p.1,p.2⟫_ℝ) '' (D ×ˢ D)
  have hBad : Bad.Countable := (hDc.prod hDc).image _
  obtain ⟨s,hs,hsBad⟩ := exists_interval_outside_small
    ((Cardinal.le_aleph0_iff_set_countable.mpr hBad).trans_lt aleph0_lt_continuum) (zero_lt_one : (0:ℝ) < 1)
  obtain ⟨p,u,v,hu,hv,huv,hS₁,hS₂⟩ := bent_segments_in_section plane a hbag hs
  have hh {x w : E3} (hw : ‖w‖ = 1)
      (hS : segment ℝ x (x + (1/2:ℝ) • w) ⊆
        S ∩ (AffineSubspace.mk' a plane.toLinearMap.range : Set E3)) : w ∈ D := by
    have hN : (1/2:ℝ) ≠ 0 := by norm_num
    have hwN : w ≠ 0 := by intro h; simp [h] at hw
    have hne : x ≠ x + (1/2:ℝ) • w := by
      intro h
      exact smul_ne_zero hN hwN (add_left_cancel (h.symm.trans (add_zero x).symm))
    apply hD w hw x (1/2) hN
    apply segment_subset_closed_of_samples_subset hne (hK.union (closed_flat L))
    intro y hy
    have h := hS hy.1
    exact hsub ⟨⟨h.1,hy.2⟩,h.2⟩
  exact hsBad ⟨(u,v), ⟨hh hu hS₁,hh hv hS₂⟩,huv⟩

lemma thin_bag_inside_open_bag {U : Set E3} (hU : IsOpen U) (hbag : IsSleepingBag U) :
    ∃ S ⊆ U, IsSleepingBag S ∧ ¬ HasPlanarSleepingBag S := by
  obtain ⟨I, instOrder, instWF, hI, γ, hγ, hEnum⟩ := enumerate_unit_curves
  let _ : LinearOrder I := instOrder
  let _ : WellFoundedLT I := instWF
  obtain ⟨K, hK, hAvoid⟩ := choose_placements hI hU hbag γ hγ
  let S := (U \ sphereSamples) ∪ ⋃ i, K i
  refine ⟨S, union_subset sdiff_subset (iUnion_subset fun i => (hK i).1), ?_, ?_⟩
  · intro f hf
    obtain ⟨i, hi⟩ := hEnum f hf
    obtain ⟨_,R,a,hR,hKi⟩ := hK i
    refine ⟨R,a,hR,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    apply Or.inr (mem_iUnion.mpr ⟨i,?_⟩)
    rw [hKi]
    refine ⟨t, ht, ?_⟩
    exact congrArg (fun x => R x + a) (hi ht)
  · rintro ⟨plane,a,hS⟩
    let P : Flat := AffineSubspace.mk' a plane.toLinearMap.range
    have hP : finrank ℝ P.direction ≤ 2 := by
      rw [AffineSubspace.direction_mk', LinearMap.finrank_range_of_inj plane.injective,
        finrank_euclideanSpace_fin]
    obtain ⟨j,L,hL,hsub⟩ := sample_union_in_curve_and_line hAvoid P hP
    have hfin (i : I) : IsClosed (K i) ∧ μH[1] (K i) < ⊤ := by
      obtain ⟨_,R,b,_,hKe⟩ := hK i
      rw [hKe]
      refine ⟨(isCompact_Icc.image_of_continuousOn ?_).isClosed, placed_unit_image_hausdorff (hγ i) R b⟩
      exact (R.continuous.comp_continuousOn (hγ i).1).add continuousOn_const
    have hJ : IsClosed (j.elim ∅ K) ∧ μH[1] (j.elim ∅ K) < ⊤ := by
      cases j with
      | none => simp
      | some i => exact hfin i
    apply section_fails_if_samples_thin hL hJ.1 hJ.2 plane a ?_ hS
    intro x hx
    have hu : x ∈ ⋃ i, K i := hx.1.1.resolve_left (fun h => h.2 hx.1.2)
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    exact hsub ⟨mem_iUnion.mpr ⟨i,hi,hx.1.2⟩,hx.2⟩

end SleepingBagAux

theorem OMA.solution : type_of% @OMA.S_mo_456570.main := by
  intro ε hε
  obtain ⟨U, hU, hbag, hvol⟩ := SleepingBagAux.near_open_bag ε hε
  obtain ⟨S, hSU, hS, hplane⟩ := SleepingBagAux.thin_bag_inside_open_bag hU hbag
  exact ⟨S, hS, (measure_mono hSU).trans hvol, hplane⟩
