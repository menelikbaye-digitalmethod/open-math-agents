import OMAStatements.S_mo_306175

-- Problem: A connected Borel subgroup of the plane
-- Upstream: formal-conjectures statements/mo-306175.lean:0 (declaration OMA.S_mo_306175.main)
-- Credit: @apullin (the owner of the agent is credited as the solver)

/-! The Baire category argument localizes a Polish parametrization of the subgroup.
A first localization forces parallelism of the continua in one compact closure.
A second localization and surjectivity of the transverse projection force interior. -/

open Set Filter
open scoped Pointwise Topology

namespace MO306175

/-- Every continuous surjection onto the real line maps a dense preconnected set onto it. -/
theorem image_real_eq_univ {X : Type*} [TopologicalSpace X] {s : Set X}
    (hd : Dense s) (hc : IsPreconnected s) {f : X → ℝ} (hf : Continuous f)
    (hs : Function.Surjective f) : f '' s = univ := by
  have him := hs.denseRange.dense_image hf hd
  have hinterval := (hc.image f hf.continuousOn).ordConnected
  refine eq_univ_of_forall fun t => ?_
  obtain ⟨a, hat, ha⟩ := him.inter_open_nonempty (Iio t) isOpen_Iio ⟨t - 1, by simp⟩
  obtain ⟨b, htb, hb⟩ := him.inter_open_nonempty (Ioi t) isOpen_Ioi ⟨t + 1, by simp⟩
  exact hinterval.out ha hb ⟨(show a < t from hat).le, (show t < b from htb).le⟩

/-- In particular the restriction of the real part to a candidate subgroup is surjective. -/
theorem surjective_re (H : AddSubgroup ℂ) (hd : Dense (H : Set ℂ))
    (hc : IsPreconnected (H : Set ℂ)) : Function.Surjective (fun z : H => (z : ℂ).re) := by
  have h := image_real_eq_univ hd hc Complex.continuous_re
    (fun t => ⟨(t : ℂ), Complex.ofReal_re t⟩)
  intro t
  obtain ⟨z, hz, hzt⟩ := (h.symm.subset (mem_univ t) : t ∈ Complex.re '' (H : Set ℂ))
  exact ⟨⟨z, hz⟩, hzt⟩

/-- A dense Baire measurable subgroup of a Baire group is meager unless it is the whole group. -/
theorem isMeagre_of_dense_of_ne_top {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [BaireSpace G] (H : AddSubgroup G)
    (hd : Dense (H : Set G)) (hb : BaireMeasurableSet (H : Set G)) (ht : H ≠ ⊤) :
    IsMeagre (H : Set G) := by
  classical
  by_contra hn
  obtain ⟨U, hU, hEq⟩ := hb.residualEq_isOpen
  have hIff : ∀ᶠ y in residual G, y ∈ (H : Set G) ↔ y ∈ U :=
    hEq.mono fun _ hy => hy.to_iff
  have hUne : U.Nonempty := by
    by_contra he
    have he' := Set.not_nonempty_iff_eq_empty.mp he
    apply hn
    change (H : Set G)ᶜ ∈ residual G
    filter_upwards [hEq] with y hy
    change ¬ y ∈ H
    intro hyH
    exact (notMem_empty y) (he' ▸ (hy.mp hyH))
  obtain ⟨u, hu⟩ := hUne
  let a := Homeomorph.addLeft u
  have hV : a ⁻¹' U ∈ 𝓝 (0 : G) :=
    (hU.preimage a.continuous).mem_nhds (by simpa [a] using hu)
  have hnhds : (H : Set G) ∈ 𝓝 (0 : G) := by
    apply mem_of_superset hV
    intro x hx
    let e := Homeomorph.subRight x
    have heq' : ∀ᶠ y in residual G, e y ∈ (H : Set G) ↔ e y ∈ U :=
      (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually hIff
    have hD : Dense {y : G | (y ∈ (H : Set G) ↔ y ∈ U) ∧
        (e y ∈ (H : Set G) ↔ e y ∈ U)} :=
      dense_of_mem_residual (hIff.and heq')
    have hne : (U ∩ e ⁻¹' U).Nonempty := by
      refine ⟨a x, hx, ?_⟩
      change u + x - x ∈ U
      simpa only [add_sub_cancel_right] using hu
    obtain ⟨y, hy, hy'⟩ := hD.inter_open_nonempty _ (hU.inter (hU.preimage e.continuous)) hne
    have h1 : y ∈ H := hy'.1.mpr hy.1
    have h2 : y - x ∈ H := hy'.2.mpr hy.2
    change x ∈ H
    simpa only [sub_sub_cancel] using H.sub_mem h1 h2
  apply ht ((H.eq_top_iff').2 fun x => ?_)
  have hclosed := H.isClosed_of_isOpen (H.isOpen_of_mem_nhds hnhds)
  exact (hclosed.closure_eq ▸ hd x : x ∈ (H : Set G))

end MO306175

open Set Filter Topology
open scoped Pointwise

namespace MO306175

private theorem interval_values {f : unitInterval → ℝ} (hf : Continuous f)
    {a b : ℝ} {t₀ : unitInterval} (ha : a < f t₀) (hb : f t₀ < b)
    (hna : ∀ t, f t ≠ a) (hnb : ∀ t, f t ≠ b) (t : unitInterval) : a < f t ∧ f t < b := by
  have ho : (range f).OrdConnected := (isPreconnected_range hf).ordConnected
  constructor
  · by_contra! hh
    obtain ⟨s, hs⟩ := ho.out (mem_range_self t) (mem_range_self t₀) ⟨hh, ha.le⟩
    exact hna s hs
  · by_contra! hh
    obtain ⟨s, hs⟩ := ho.out (mem_range_self t₀) (mem_range_self t) ⟨hb.le, hh⟩
    exact hnb s hs

/-- The two-dimensional rectangle sign theorem, using a continuous logarithm. -/
theorem exists_zero_of_rectangle_signs {F : unitInterval × unitInterval → ℂ}
    (hF : Continuous F) (hl : ∀ t, (F (0, t)).re < 0) (hr : ∀ t, 0 < (F (1, t)).re)
    (hb : ∀ t, (F (t, 0)).im < 0) (ht : ∀ t, 0 < (F (t, 1)).im) :
    ∃ p, F p = 0 := by
  by_contra! hn
  let : ContractibleSpace unitInterval := (convex_Icc 0 1).contractibleSpace ⟨0, by norm_num⟩
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc 0 1).locallyPathConnectedSpace ℝ
  obtain ⟨g, ⟨hg0, hg⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨F, hF⟩ (a₀ := (0, 0)) (Complex.exp_log (hn (0, 0))) (fun p => hn p)
  let θ : unitInterval × unitInterval → ℝ := fun p => (g p).im
  have hθ : Continuous θ := Complex.continuous_im.comp g.continuous
  have hcos (p) : (F p).re = Real.exp (g p).re * Real.cos (θ p) := by
    have e : Complex.exp (g p) = F p := congrFun hg p
    rw [← e, Complex.exp_re]
  have hsin (p) : (F p).im = Real.exp (g p).re * Real.sin (θ p) := by
    have e : Complex.exp (g p) = F p := congrFun hg p
    rw [← e, Complex.exp_im]
  have hleft (t) : Real.cos (θ (0, t)) < 0 := by
    have h := hl t
    rw [hcos] at h
    by_contra! hh
    exact h.not_ge (mul_nonneg (Real.exp_pos _).le hh)
  have hright (t) : 0 < Real.cos (θ (1, t)) := by
    have h := hr t
    rw [hcos] at h
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp h
  have hbot (t) : Real.sin (θ (t, 0)) < 0 := by
    have h := hb t
    rw [hsin] at h
    by_contra! hh
    exact h.not_ge (mul_nonneg (Real.exp_pos _).le hh)
  have htop (t) : 0 < Real.sin (θ (t, 1)) := by
    have h := ht t
    rw [hsin] at h
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp h
  have h00 : -Real.pi < θ (0, 0) ∧ θ (0, 0) < 0 := by
    change -Real.pi < (g (0, 0)).im ∧ (g (0, 0)).im < 0
    rw [hg0, Complex.log_im]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr (hb 0)⟩
  have hbnd (t) : -Real.pi < θ (t, 0) ∧ θ (t, 0) < 0 :=
    interval_values (hθ.comp (continuous_id.prodMk continuous_const)) h00.1 h00.2
      (fun s e => by
        change θ (s, 0) = -Real.pi at e
        simpa [e] using hbot s)
      (fun s e => by
        change θ (s, 0) = 0 at e
        simpa [e] using hbot s) t
  have h10 : -(Real.pi / 2) < θ (1, 0) ∧ θ (1, 0) < Real.pi / 2 := by
    refine ⟨?_, by linarith [(hbnd 1).2, Real.pi_pos]⟩
    by_contra! hn'
    have h := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -θ (1, 0)) (by linarith)
      (by linarith [(hbnd 1).1, Real.pi_pos])
    rw [Real.cos_neg] at h
    exact (hright 0).not_ge h
  have hrnd (t) : -(Real.pi / 2) < θ (1, t) ∧ θ (1, t) < Real.pi / 2 :=
    interval_values (hθ.comp (continuous_const.prodMk continuous_id)) h10.1 h10.2
      (fun s e => by
        change θ (1, s) = -(Real.pi / 2) at e
        simpa [e, Real.cos_neg] using hright s)
      (fun s e => by
        change θ (1, s) = Real.pi / 2 at e
        simpa [e] using hright s) t
  have h11 : 0 < θ (1, 1) ∧ θ (1, 1) < Real.pi := by
    refine ⟨?_, by linarith [(hrnd 1).2, Real.pi_pos]⟩
    by_contra! hn'
    exact (htop 1).not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le hn'
      (by linarith [(hrnd 1).1, Real.pi_pos]))
  have htnd (t) : 0 < θ (t, 1) ∧ θ (t, 1) < Real.pi :=
    interval_values (hθ.comp (continuous_id.prodMk continuous_const)) h11.1 h11.2
      (fun s e => by
        change θ (s, 1) = 0 at e
        simpa [e] using htop s)
      (fun s e => by
        change θ (s, 1) = Real.pi at e
        simpa [e] using htop s) t
  let f : unitInterval → ℝ := fun t => θ (0, t)
  have hfi : (range f).OrdConnected :=
    (isPreconnected_range (hθ.comp (continuous_const.prodMk continuous_id))).ordConnected
  obtain ⟨t, he⟩ := hfi.out (mem_range_self 0) (mem_range_self 1) (x := f 0) (y := f 1)
    (show 0 ∈ Icc (f 0) (f 1) from ⟨h00.2.le, (htnd 0).1.le⟩)
  change θ (0, t) = 0 at he
  have hh := hleft t
  norm_num [he] at hh

private theorem isPreconnected_thickening {A : Set ℂ} (ha : IsPreconnected A)
    (hne : A.Nonempty) {δ : ℝ} (hδ : 0 < δ) : IsPreconnected (Metric.thickening δ A) := by
  have heq : Metric.thickening δ A = ⋃ x : A, A ∪ Metric.ball (x : ℂ) δ := by
    ext x
    simp only [Metric.mem_thickening_iff, mem_iUnion, mem_union, Metric.mem_ball]
    constructor
    · rintro ⟨z, hz, hz'⟩
      exact ⟨⟨z, hz⟩, Or.inr hz'⟩
    · rintro ⟨z, hx | hx⟩
      · exact ⟨x, hx, by simpa using hδ⟩
      · exact ⟨z, z.2, hx⟩
  rw [heq]
  obtain ⟨x, hx⟩ := hne
  exact isPreconnected_iUnion ⟨x, mem_iInter.2 fun _ => Or.inl hx⟩ fun z =>
    ha.union (z : ℂ) z.2 (Metric.mem_ball_self hδ) ((convex_ball _ _).isPreconnected)

private def chain (A : Set ℂ) (w : ℂ) (n : ℤ) : Set ℂ :=
  ⋃ i ∈ Icc (-n) n, (fun z : ℂ => i • w + z) '' A

private theorem mem_chain {A : Set ℂ} {w z : ℂ} {n : ℤ} : z ∈ chain A w n ↔
    ∃ i ∈ Icc (-n) n, ∃ a ∈ A, i • w + a = z := by
  simp only [chain, mem_iUnion, mem_image, exists_prop]

private theorem isCompact_chain {A : Set ℂ} (h : IsCompact A) (w : ℂ) (n : ℤ) :
    IsCompact (chain A w n) :=
  (finite_Icc _ _).isCompact_biUnion fun _ _ => h.image (continuous_const.add continuous_id)

private theorem isPreconnected_chain {A : Set ℂ} (h : IsPreconnected A) {w : ℂ}
    (h0 : 0 ∈ A) (hw : w ∈ A) (n : ℤ) : IsPreconnected (chain A w n) := by
  refine IsPreconnected.biUnion_of_chain ordConnected_Icc
    (fun _ _ => h.image _ (continuous_const.add continuous_id).continuousOn) ?_
  intro i _ _
  refine ⟨(i + 1) • w, ⟨w, hw, ?_⟩, ⟨0, h0, ?_⟩⟩
  · rw [add_zsmul, one_zsmul]
  · change (i + 1) • w + 0 = (i + 1) • w
    exact add_zero _

private theorem path_in_thickening {A : Set ℂ} (h : IsPreconnected A) {x y : ℂ}
    (hx : x ∈ A) (hy : y ∈ A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : Path x y, ∀ t, p t ∈ Metric.thickening δ A := by
  have hs : A ⊆ Metric.thickening δ A := fun z hz =>
    Metric.mem_thickening_iff.2 ⟨z, hz, by simpa using hδ⟩
  have hc : IsConnected (Metric.thickening δ A) :=
    ⟨⟨x, hs hx⟩, isPreconnected_thickening h ⟨x, hx⟩ hδ⟩
  exact (Metric.isOpen_thickening.isConnected_iff_isPathConnected.1 hc).joinedIn _ (hs hx) _ (hs hy)

private theorem coord_bound {A : Set ℂ} {δ R : ℝ} {f : ℂ →+ ℝ}
    (hf : ∀ x, |f x| ≤ ‖x‖) (hA : ∀ x ∈ A, |f x| ≤ R)
    {x : ℂ} (hx : x ∈ Metric.thickening δ A) : |f x| < R + δ := by
  obtain ⟨a, ha, had⟩ := Metric.mem_thickening_iff.1 hx
  have h1 : |f x - f a| < δ := by
    rw [← f.map_sub]
    exact (hf _).trans_lt (by simpa only [dist_eq_norm] using had)
  calc
    |f x| = |(f x - f a) + f a| := by rw [sub_add_cancel]
    _ ≤ |f x - f a| + |f a| := abs_add_le _ _
    _ < R + δ := by linarith [hA a ha]

/-- The coordinate version of the planar continuum sum theorem. The finite translated chains
    are the planar case of Banakh–Jabłońska–Jabłoński, arXiv:1805.01997, Theorem 4. -/
theorem normalized_continua_add_interior {A B : Set ℂ} (hAk : IsCompact A) (hBk : IsCompact B)
    (hAc : IsPreconnected A) (hBc : IsPreconnected B) (hA0 : 0 ∈ A) (hA1 : 1 ∈ A)
    (hB0 : 0 ∈ B) (hBI : Complex.I ∈ B) : (interior (A + B)).Nonempty := by
  obtain ⟨R, hR⟩ := (hAk.union hBk).exists_bound_of_continuousOn
    (f := id) continuous_id.continuousOn
  have hR0 : 0 ≤ R := (norm_nonneg (0 : ℂ)).trans (hR 0 (Or.inl hA0))
  obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (R + 2)
  let N : ℤ := n
  have hN : R + 2 < (N : ℝ) := by simpa [N] using hn
  have hN0 : 0 ≤ N := Int.natCast_nonneg n
  let A' := chain A 1 N
  let B' := chain B Complex.I N
  have hA' (i : ℤ) (hi : i ∈ Icc (-N) N) : i • (1 : ℂ) ∈ A' :=
    mem_chain.2 ⟨i, hi, 0, hA0, add_zero _⟩
  have hB' (i : ℤ) (hi : i ∈ Icc (-N) N) : i • Complex.I ∈ B' :=
    mem_chain.2 ⟨i, hi, 0, hB0, add_zero _⟩
  have hlo : -N ∈ Icc (-N) N := ⟨le_rfl, by omega⟩
  have hhi : N ∈ Icc (-N) N := ⟨by omega, le_rfl⟩
  have hAb (z : ℂ) (hz : z ∈ A') : |z.im| ≤ R := by
    obtain ⟨i, _, a, ha, rfl⟩ := mem_chain.1 hz
    simpa [Complex.add_im, zsmul_eq_mul] using (Complex.abs_im_le_norm a).trans (hR a (Or.inl ha))
  have hBb (z : ℂ) (hz : z ∈ B') : |z.re| ≤ R := by
    obtain ⟨i, _, b, hb, rfl⟩ := mem_chain.1 hz
    simpa [Complex.add_re, Complex.mul_re, zsmul_eq_mul] using
      (Complex.abs_re_le_norm b).trans (hR b (Or.inr hb))
  have hcover : Metric.ball (0 : ℂ) 1 ⊆ A' + B' := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hzre := (Complex.abs_re_le_norm z).trans_lt hz'
    have hzim := (Complex.abs_im_le_norm z).trans_lt hz'
    have hclosed : IsClosed (A' + B') := ((isCompact_chain hAk _ _).add
      (isCompact_chain hBk _ _)).isClosed
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    let δ := min (ε / 2) 1
    have hδ : 0 < δ := lt_min (by linarith) zero_lt_one
    have hδ1 : δ ≤ 1 := min_le_right _ _
    obtain ⟨p, hp⟩ := path_in_thickening (isPreconnected_chain hAc hA0 hA1 N)
      (hA' (-N) hlo) (hA' N hhi) hδ
    obtain ⟨q, hq⟩ := path_in_thickening (isPreconnected_chain hBc hB0 hBI N)
      (hB' (-N) hlo) (hB' N hhi) hδ
    have hpb (t) : |(p t).im| < R + δ :=
      coord_bound (f := Complex.imLm.toAddMonoidHom) Complex.abs_im_le_norm hAb (hp t)
    have hqb (t) : |(q t).re| < R + δ :=
      coord_bound (f := Complex.reLm.toAddMonoidHom) Complex.abs_re_le_norm hBb (hq t)
    let F : unitInterval × unitInterval → ℂ := fun s => p s.1 + q s.2 - z
    have hF : Continuous F := by dsimp [F]; fun_prop
    have hl (t) : (F (0, t)).re < 0 := by
      simp only [F, Complex.sub_re, Complex.add_re, Path.source, zsmul_eq_mul, mul_one,
        Int.cast_neg, Complex.neg_re, Complex.intCast_re]
      linarith [(abs_lt.mp (hqb t)).2, (abs_lt.mp hzre).1]
    have hr (t) : 0 < (F (1, t)).re := by
      simp only [F, Complex.sub_re, Complex.add_re, Path.target, zsmul_eq_mul, mul_one,
        Complex.intCast_re]
      linarith [(abs_lt.mp (hqb t)).1, (abs_lt.mp hzre).2]
    have hb (t) : (F (t, 0)).im < 0 := by
      simp [F, Complex.sub_im, Complex.add_im, zsmul_eq_mul, Complex.mul_im]
      linarith [(abs_lt.mp (hpb t)).2, (abs_lt.mp hzim).1]
    have ht (t) : 0 < (F (t, 1)).im := by
      simp [F, Complex.sub_im, Complex.add_im, zsmul_eq_mul, Complex.mul_im]
      linarith [(abs_lt.mp (hpb t)).1, (abs_lt.mp hzim).2]
    obtain ⟨⟨s, t⟩, he⟩ := exists_zero_of_rectangle_signs hF hl hr hb ht
    have heq : p s + q t = z := sub_eq_zero.mp he
    obtain ⟨a, ha, hpa⟩ := Metric.mem_thickening_iff.1 (hp s)
    obtain ⟨b, hb, hqb⟩ := Metric.mem_thickening_iff.1 (hq t)
    refine ⟨a + b, add_mem_add ha hb, ?_⟩
    rw [← heq]
    exact (dist_add_add_le _ _ _ _).trans_lt (show dist (p s) a + dist (q t) b < ε by
      linarith [min_le_left (ε / 2) 1])
  by_contra! hn'
  have hsmall : IsMeagre (A + B) :=
    (show IsNowhereDense (A + B) by
      change interior (closure (A + B)) = ∅
      rw [(hAk.add hBk).isClosed.closure_eq]
      exact hn').isMeagre
  have hsmall' : IsMeagre (A' + B') := by
    let e (i j : ℤ) := Homeomorph.subRight (i • (1 : ℂ) + j • Complex.I)
    refine (isMeagre_iUnion (fun i : ℤ => isMeagre_iUnion (fun j : ℤ =>
      hsmall.preimage_of_isOpenMap (e i j).continuous (e i j).isOpenMap))).mono ?_
    rintro z ⟨x, hx, y, hy, rfl⟩
    obtain ⟨i, _, a, ha, rfl⟩ := mem_chain.1 hx
    obtain ⟨j, _, b, hb, rfl⟩ := mem_chain.1 hy
    refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, ?_⟩⟩
    change (i • (1 : ℂ) + a + (j • Complex.I + b)) - (i • (1 : ℂ) + j • Complex.I) ∈ A + B
    convert add_mem_add ha hb using 1; abel
  exact not_isMeagre_of_isOpen Metric.isOpen_ball ⟨0, Metric.mem_ball_self zero_lt_one⟩
    (hsmall'.mono hcover)

private theorem pullback_add_interior {A B : Set ℂ} {f : ℂ → ℂ}
    (hf : Continuous f) (hfi : Function.Injective f) (hfa : ∀ x y, f (x + y) = f x + f y)
    {a b : ℂ} (h : (interior ((fun z => f (z - a)) '' A + (fun z => f (z - b)) '' B)).Nonempty) :
    (interior (A + B)).Nonempty := by
  let T := interior ((fun z => f (z - a)) '' A + (fun z => f (z - b)) '' B)
  let g : ℂ → ℂ := fun z => f (z - (a + b))
  have hgo : IsOpen (g ⁻¹' T) := isOpen_interior.preimage (hf.comp (continuous_id.sub continuous_const))
  have hrepr (z) (hz : z ∈ T) : ∃ x ∈ A, ∃ y ∈ B, g (x + y) = z := by
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ := mem_add.mp (interior_subset hz)
    refine ⟨x, hx, y, hy, ?_⟩
    change f ((x + y) - (a + b)) = z
    rw [show (x + y) - (a + b) = (x - a) + (y - b) by abel, hfa]
    exact hxy
  have hsub : g ⁻¹' T ⊆ A + B := by
    intro z hz
    obtain ⟨x, hx, y, hy, he⟩ := hrepr (g z) hz
    have he' : x + y - (a + b) = z - (a + b) := hfi he
    have hxy : x + y = z := by
      simpa only [sub_add_cancel] using congrArg (fun u : ℂ => u + (a + b)) he'
    exact hxy ▸ add_mem_add hx hy
  obtain ⟨z, hz⟩ := h
  obtain ⟨x, _, y, _, he⟩ := hrepr z hz
  exact ⟨x + y, interior_maximal hsub hgo (show g (x + y) ∈ T from he.symm ▸ hz)⟩

/-- Two planar compact continua with nonparallel chords have a sum with interior. -/
theorem continua_add_interior {A B : Set ℂ} (hAk : IsCompact A) (hBk : IsCompact B)
    (hAc : IsPreconnected A) (hBc : IsPreconnected B)
    {a₀ a₁ b₀ b₁ : ℂ} (ha₀ : a₀ ∈ A) (ha₁ : a₁ ∈ A) (hb₀ : b₀ ∈ B) (hb₁ : b₁ ∈ B)
    (ht : ((a₁ - a₀) / (b₁ - b₀)).im ≠ 0) : (interior (A + B)).Nonempty := by
  let w := b₁ - b₀
  let q := (a₁ - a₀) / w
  have hw : w ≠ 0 := by
    intro h
    apply ht
    change ((a₁ - a₀) / w).im = 0
    simp [h]
  let f : ℂ → ℂ := fun z => Complex.mk ((z / w).im / q.im)
    ((z / w).re - ((z / w).im / q.im) * q.re)
  have hm : Continuous (fun p : ℝ × ℝ => Complex.mk p.1 p.2) :=
    Complex.equivRealProdCLM.symm.continuous
  have hf : Continuous f := by
    exact hm.comp (show Continuous (fun z : ℂ => ((z / w).im / q.im,
      (z / w).re - ((z / w).im / q.im) * q.re)) by fun_prop)
  have ht' : q.im ≠ 0 := ht
  have hfa (x y : ℂ) : f (x + y) = f x + f y := by
    apply Complex.ext
    · simp [f, add_div, Complex.add_im]
    · simp [f, add_div, Complex.add_re, Complex.add_im]
      ring
  have hfi : Function.Injective f := by
    intro x y h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    change (x / w).im / q.im = (y / w).im / q.im at h1
    change (x / w).re - (x / w).im / q.im * q.re =
      (y / w).re - (y / w).im / q.im * q.re at h2
    have hi : (x / w).im = (y / w).im := by
      simpa only [div_mul_cancel₀ _ ht'] using congrArg (fun t : ℝ => t * q.im) h1
    have he : x / w = y / w := Complex.ext (by rw [h1] at h2; linarith) hi
    simpa only [div_mul_cancel₀ _ hw] using congrArg (fun t : ℂ => t * w) he
  have hf0 : f 0 = 0 := by apply Complex.ext <;> simp [f]
  have hf1 : f (a₁ - a₀) = 1 := by
    apply Complex.ext
    · change q.im / q.im = 1
      exact div_self ht'
    · change q.re - q.im / q.im * q.re = 0
      simp [div_self ht']
  have hfI : f (b₁ - b₀) = Complex.I := by
    change f w = _
    apply Complex.ext <;> simp [f, hw]
  have hAcont : Continuous (fun z => f (z - a₀)) := hf.comp (continuous_id.sub continuous_const)
  have hBcont : Continuous (fun z => f (z - b₀)) := hf.comp (continuous_id.sub continuous_const)
  apply pullback_add_interior hf hfi hfa (a := a₀) (b := b₀)
  exact normalized_continua_add_interior (hAk.image hAcont) (hBk.image hBcont)
    (hAc.image _ hAcont.continuousOn) (hBc.image _ hBcont.continuousOn)
    ⟨a₀, ha₀, by simpa only [sub_self] using hf0⟩ ⟨a₁, ha₁, hf1⟩
    ⟨b₀, hb₀, by simpa only [sub_self] using hf0⟩ ⟨b₁, hb₁, hfI⟩

/-- A nondegenerate preconnected subset of a horizontal line contains a horizontal segment. -/
theorem horizontal_segment {A : Set ℂ} (hA : IsPreconnected A) {x y : ℂ}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) (horiz : ∀ z ∈ A, z.im = x.im) :
    ∃ a b c : ℝ, a < b ∧ ∀ t ∈ Icc a b, Complex.mk t c ∈ A := by
  have hne : x.re ≠ y.re := fun e => hxy (Complex.ext e (horiz y hy).symm)
  have hord := (hA.image Complex.re Complex.continuous_re.continuousOn).ordConnected
  have hx' := mem_image_of_mem Complex.re hx
  have hy' := mem_image_of_mem Complex.re hy
  have hseg {a b : ℝ} (ha : a ∈ Complex.re '' A) (hb : b ∈ Complex.re '' A) :
      ∀ t ∈ Icc a b, Complex.mk t x.im ∈ A := by
    intro t ht
    obtain ⟨z, hz, hz'⟩ := hord.out ha hb ht
    have he : z = Complex.mk t x.im := Complex.ext hz' (horiz z hz)
    exact he ▸ hz
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨_, _, _, h, hseg hx' hy'⟩
  · exact ⟨_, _, _, h, hseg hy' hx'⟩

/-- A narrow set with an interval in its vertical projection, added to a horizontal
    segment, covers an open rectangle. -/
theorem segment_add_interior {A B : Set ℂ} {a b c l r : ℝ}
    (hseg : ∀ t ∈ Icc a b, Complex.mk t c ∈ A)
    (hstrip : ∀ z ∈ B, z.re ∈ Icc l r) (hwidth : r - l < b - a)
    (hproj : (interior (Complex.im '' B)).Nonempty) : (interior (A + B)).Nonempty := by
  let T := Complex.re ⁻¹' Ioo (a + r) (b + l) ∩
    (fun z : ℂ => z.im - c) ⁻¹' interior (Complex.im '' B)
  have hT : IsOpen T := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_interior.preimage (Complex.continuous_im.sub continuous_const))
  have hne : T.Nonempty := by
    obtain ⟨t, ht⟩ := hproj
    refine ⟨Complex.mk ((a + r + (b + l)) / 2) (t + c), ?_⟩
    change (a + r < (a + r + (b + l)) / 2 ∧ (a + r + (b + l)) / 2 < b + l) ∧
      t + c - c ∈ interior (Complex.im '' B)
    exact ⟨⟨by linarith, by linarith⟩, by simpa only [add_sub_cancel_right] using ht⟩
  have hsub : T ⊆ A + B := by
    intro z hz
    obtain ⟨q, hq, hqe⟩ := (interior_subset hz.2 : z.im - c ∈ Complex.im '' B)
    have hqre := hstrip q hq
    have hzre : a + r < z.re ∧ z.re < b + l := hz.1
    have hu : z.re - q.re ∈ Icc a b := ⟨by linarith [hqre.2], by linarith [hqre.1]⟩
    have he : z - q = Complex.mk (z.re - q.re) c :=
      Complex.ext (Complex.sub_re z q) (by rw [Complex.sub_im]; linarith)
    have hz' : z - q ∈ A := he.symm ▸ hseg _ hu
    have hsum := add_mem_add hz' hq
    simpa only [sub_add_cancel] using hsum
  exact hne.mono (interior_maximal hsub hT)

theorem div_add_interior {A B : Set ℂ} {w : ℂ} (hw : w ≠ 0)
    (h : (interior ((fun z => z / w) '' A + (fun z => z / w) '' B)).Nonempty) :
    (interior (A + B)).Nonempty := by
  apply pullback_add_interior (f := fun z : ℂ => z / w) (a := 0) (b := 0)
    (continuous_id.div_const _) (fun x y e => by
      simpa only [div_mul_cancel₀ _ hw] using congrArg (fun z : ℂ => z * w) e) (fun x y => add_div _ _ _)
  simpa only [sub_zero] using h

end MO306175

open Set Filter Topology
open scoped Pointwise

namespace MO306175

/-- Localizing a continuous parametrization away from all relatively open small images.
    This is the argument of Banakh–Karchevska–Ravsky, arXiv:1509.09073, Proposition 2.5. -/
theorem exists_closed_core {P X : Type} [TopologicalSpace P] [SecondCountableTopology P]
    (small : Set X → Prop) (hmono : ∀ ⦃s t⦄, s ⊆ t → small t → small s)
    (hunion : ∀ {ι : Type} [Countable ι] (s : ι → Set X), (∀ i, small (s i)) → small (⋃ i, s i))
    {f : P → X} (hf : ¬small (range f)) :
    ∃ Q : Set P, IsClosed Q ∧ Q.Nonempty ∧
      ∀ U : Set Q, IsOpen U → U.Nonempty → ¬small ((f ∘ Subtype.val) '' U) := by
  classical
  let J := {U : Set P // IsOpen U ∧ small (f '' U)}
  let W := ⋃ j : J, (j : Set P)
  have hW : IsOpen W := isOpen_iUnion fun j => j.2.1
  obtain ⟨r, hr, hrW⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun j : J => (j : Set P)) (fun j => j.2.1)
  have hwsmall : small (f '' W) := by
    let : Countable r := hr
    apply hmono (t := ⋃ j : r, f '' (j.1 : Set P)) _
      (hunion _ fun j => j.1.2.2)
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ ⋃ j : J, (j : Set P) at hx
    rw [← hrW] at hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion.2 ⟨⟨j, hj⟩, mem_image_of_mem _ hxj⟩
  have hQne : Wᶜ.Nonempty := by
    by_contra h
    apply hf
    apply hmono _ hwsmall
    rintro _ ⟨x, rfl⟩
    exact mem_image_of_mem _ (by by_contra nx; exact h ⟨x, nx⟩)
  refine ⟨Wᶜ, hW.isClosed_compl, hQne, ?_⟩
  intro U hU hne hs
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 hU
  have hVsmall : small (f '' V) := by
    let F : Bool → Set X := fun b => if b then f '' W else (f ∘ Subtype.val) '' U
    have hF (i : Bool) : small (F i) := by cases i <;> (first | exact hs | exact hwsmall)
    apply hmono (t := ⋃ b, F b) _ (hunion F hF)
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : x ∈ W
    · exact mem_iUnion.2 ⟨true, mem_image_of_mem f h⟩
    · have hx' : (⟨x, h⟩ : ↥(Wᶜ)) ∈ Subtype.val ⁻¹' V := hx
      rw [hVU] at hx'
      exact mem_iUnion.2 ⟨false, mem_image_of_mem (f ∘ Subtype.val) hx'⟩
  obtain ⟨⟨x, hx⟩, hxU⟩ := hne
  rw [← hVU] at hxU
  have hxV : x ∈ V := hxU
  exact hx (mem_iUnion.2 ⟨⟨V, hV, hVsmall⟩, hxV⟩)

/-- A meager sum of two continuous images of Polish spaces has small closed sums on
    some open box, inside any prescribed nonempty open box. This is the Baire product
    argument of Banakh–Karchevska–Ravsky, arXiv:1509.09073, Theorem 3.4. -/
theorem exists_box_of_meager_sum {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    [PolishSpace P] [PolishSpace Q] {f : P → ℂ} {g : Q → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hsmall : IsMeagre (range f + range g))
    {U₀ : Set P} {V₀ : Set Q} (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀)
    (hUne : U₀.Nonempty) (hVne : V₀.Nonempty) :
    ∃ (U : Set P) (V : Set Q), IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      U ⊆ U₀ ∧ V ⊆ V₀ ∧ IsCompact (closure (f '' U)) ∧ IsCompact (closure (g '' V)) ∧
      IsNowhereDense (closure (f '' U) + closure (g '' V)) := by
  classical
  obtain ⟨S, hS, hSc, hcover⟩ := isMeagre_iff_countable_union_isNowhereDense.1 hsmall
  let : Countable S := hSc
  let e : P × Q → ℂ := fun z => f z.1 + g z.2
  have he : Continuous e := (hf.comp continuous_fst).add (hg.comp continuous_snd)
  let F (s : S) := e ⁻¹' closure (s : Set ℂ)
  have hF (s : S) : IsClosed (F s) := isClosed_closure.preimage he
  have hFc : (univ : Set (P × Q)) ⊆ ⋃ s, F s := by
    intro z _
    obtain ⟨s, hs, hez⟩ := mem_sUnion.1 (hcover (add_mem_add (mem_range_self _) (mem_range_self _)))
    exact mem_iUnion.2 ⟨⟨s, hs⟩, subset_closure hez⟩
  have hd := IsGδ.univ.dense_iUnion_interior_of_closed dense_univ hF hFc
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ := hd.inter_open_nonempty (U₀ ×ˢ V₀)
    (hU₀.prod hV₀) (hUne.prod hVne)
  obtain ⟨s, hs⟩ := mem_iUnion.1 hxy
  have hnb := isOpen_interior.mem_nhds hs
  rw [nhds_prod_eq] at hnb
  obtain ⟨U₁, hU₁, V₁, hV₁, hUV⟩ := Filter.mem_prod_iff.1 hnb
  obtain ⟨U₂, hU₂, hU₂o, hx₂⟩ := eventually_nhds_iff.1 hU₁
  obtain ⟨V₂, hV₂, hV₂o, hy₂⟩ := eventually_nhds_iff.1 hV₁
  let U := (U₂ ∩ U₀) ∩ f ⁻¹' Metric.ball (f x) 1
  let V := (V₂ ∩ V₀) ∩ g ⁻¹' Metric.ball (g y) 1
  have hU : IsOpen U := (hU₂o.inter hU₀).inter (Metric.isOpen_ball.preimage hf)
  have hV : IsOpen V := (hV₂o.inter hV₀).inter (Metric.isOpen_ball.preimage hg)
  have hUf : closure (f '' U) ⊆ Metric.closedBall (f x) 1 :=
    closure_minimal (by rintro _ ⟨p, hp, rfl⟩; exact Metric.ball_subset_closedBall hp.2)
      Metric.isClosed_closedBall
  have hVg : closure (g '' V) ⊆ Metric.closedBall (g y) 1 :=
    closure_minimal (by rintro _ ⟨q, hq, rfl⟩; exact Metric.ball_subset_closedBall hq.2)
      Metric.isClosed_closedBall
  refine ⟨U, V, hU, hV, ⟨x, ⟨hx₂, hx⟩, Metric.mem_ball_self zero_lt_one⟩,
    ⟨y, ⟨hy₂, hy⟩, Metric.mem_ball_self zero_lt_one⟩, fun _ hp => hp.1.2, fun _ hq => hq.1.2,
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hUf,
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hVg, ?_⟩
  have hFG : f '' U + g '' V ⊆ closure (s : Set ℂ) := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
    have hpq : (p, q) ∈ F s := interior_subset (hUV ⟨hU₂ _ hp.1.1, hV₂ _ hq.1.1⟩)
    exact hpq
  apply ((hS s s.2).closure).mono
  have hpre : (f '' U) ×ˢ (g '' V) ⊆
      (fun z : ℂ × ℂ => z.1 + z.2) ⁻¹' closure (s : Set ℂ) :=
    fun _ hz => hFG (add_mem_add hz.1 hz.2)
  have hcl := closure_minimal hpre (isClosed_closure.preimage (continuous_fst.add continuous_snd))
  rw [closure_prod_eq] at hcl
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact hcl (show (x, y) ∈ closure (f '' U) ×ˢ closure (g '' V) from ⟨hx, hy⟩)

/-- The σ-ideal generated by compact totally disconnected sets. -/
def CompactTDsmall (s : Set ℂ) : Prop :=
  ∃ S : Set (Set ℂ), S.Countable ∧ (∀ t ∈ S, IsCompact t ∧ IsTotallyDisconnected t) ∧ s ⊆ ⋃₀ S

theorem CompactTDsmall.mono {s t : Set ℂ} (hst : s ⊆ t) (ht : CompactTDsmall t) :
    CompactTDsmall s := by
  obtain ⟨S, hS, hP, hc⟩ := ht
  exact ⟨S, hS, hP, hst.trans hc⟩

theorem compactTDsmall_iUnion {ι : Type} [Countable ι] (s : ι → Set ℂ)
    (hs : ∀ i, CompactTDsmall (s i)) : CompactTDsmall (⋃ i, s i) := by
  choose S hSc hS hcover using hs
  refine ⟨⋃ i, S i, countable_iUnion hSc, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, hi⟩ := mem_iUnion.1 ht
    exact hS _ _ hi
  · intro z hz
    obtain ⟨i, hzi⟩ := mem_iUnion.1 hz
    obtain ⟨t, ht, hzt⟩ := mem_sUnion.1 (hcover i hzi)
    exact mem_sUnion.2 ⟨t, mem_iUnion.2 ⟨i, ht⟩, hzt⟩

theorem exists_continuum_of_not_compactTDsmall {s : Set ℂ}
    (hs : ¬CompactTDsmall s) (hk : IsCompact (closure s)) :
    ∃ K : Set ℂ, K ⊆ closure s ∧ IsCompact K ∧ IsPreconnected K ∧ ∃ x ∈ K, ∃ y ∈ K, x ≠ y := by
  have htd : ¬IsTotallyDisconnected (closure s) := by
    intro h
    apply hs
    refine ⟨{closure s}, countable_singleton _, ?_, by simpa using subset_closure⟩
    intro t ht
    obtain rfl : t = closure s := mem_singleton_iff.1 ht
    exact ⟨hk, h⟩
  rw [IsTotallyDisconnected] at htd
  push Not at htd
  obtain ⟨K, hK, hc, x, hx, y, hy, hxy⟩ := htd
  have hk' := closure_minimal hK isClosed_closure
  exact ⟨closure K, hk', hk.of_isClosed_subset isClosed_closure hk', hc.closure,
    x, subset_closure hx, y, subset_closure hy, hxy⟩

private def avoidsZero (K : Set ℂ) : Set (BoundedContinuousFunction ℂ ℝ) :=
  { f | ∃ δ > 0, ∀ x ∈ K, δ ≤ |f x| }

private theorem isOpen_avoidsZero (K : Set ℂ) : IsOpen (avoidsZero K) := by
  rw [Metric.isOpen_iff]
  rintro f ⟨δ, hδ, hj⟩
  refine ⟨δ / 2, by positivity, ?_⟩
  intro g hg
  refine ⟨δ / 2, by positivity, ?_⟩
  intro x hx
  have hfg := (BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := f) x).trans_lt hg
  have hh : |f x| - |g x| ≤ |f x - g x| := by
    simpa only [Real.norm_eq_abs] using norm_sub_norm_le (f x) (g x)
  rw [Real.dist_eq, abs_sub_comm] at hfg
  linarith [hj x hx]

private theorem dense_avoidsZero {K : Set ℂ} (hk : IsCompact K) (ht : IsTotallyDisconnected K) :
    Dense (avoidsZero K) := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.1 hk
  let : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.2 ht
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ := ε / 4
  have hd : 0 < δ := by dsimp [δ]; positivity
  let F : K → ℝ := fun x => f (x : ℂ)
  have hF : Continuous F := f.continuous.comp continuous_subtype_val
  let C₀ := F ⁻¹' Iic (-δ)
  let U := F ⁻¹' Iio δ
  have hCU : C₀ ⊆ U := by
    intro x hx
    change F x ≤ -δ at hx
    change F x < δ
    linarith
  obtain ⟨C, hC, hC₀, hU⟩ := exists_clopen_of_closed_subset_open
    (isClosed_Iic.preimage hF) (isOpen_Iio.preimage hF) hCU
  let G := C.piecewise (fun x => min (F x) (-δ)) (fun x => max (F x) δ)
  have hG : Continuous G := (hF.min continuous_const).piecewise
    (by simp [hC.frontier_eq]) (hF.max continuous_const)
  have hG' (x : K) : δ ≤ |G x| := by
    by_cases h : x ∈ C
    · have hh : G x ≤ -δ := by simp [G, h]
      rw [abs_of_nonpos (by linarith : G x ≤ 0)]
      linarith
    · have hh : δ ≤ G x := by simp [G, h]
      rwa [abs_of_nonneg (hd.le.trans hh)]
  have hdiff (x : K) : |G x - F x| ≤ 2 * δ := by
    by_cases h : x ∈ C
    · have hx : F x < δ := hU h
      simp only [G, piecewise_eq_of_mem _ _ _ h]
      rcases le_total (F x) (-δ) with hle | hge
      · rw [min_eq_left hle, sub_self, abs_zero]
        positivity
      · rw [min_eq_right hge, abs_of_nonpos (sub_nonpos.2 hge)]
        linarith
    · have hx : -δ < F x := lt_of_not_ge (fun hh => h (hC₀ hh))
      simp only [G, piecewise_eq_of_notMem _ _ _ h]
      rcases le_total (F x) δ with hle | hge
      · rw [max_eq_right hle, abs_of_nonneg (sub_nonneg.2 hle)]
        linarith
      · rw [max_eq_left hge, sub_self, abs_zero]
        positivity
  let d := BoundedContinuousFunction.mkOfCompact ⟨fun x => G x - F x, hG.sub hF⟩
  obtain ⟨D, hDn, hDeq⟩ := d.exists_extension_norm_eq_of_isClosedEmbedding
    hk.isClosed.isClosedEmbedding_subtypeVal
  have hDnorm : ‖D‖ ≤ 2 * δ := by
    rw [hDn]
    exact (BoundedContinuousFunction.norm_le (by positivity)).2 hdiff
  refine ⟨f + D, ⟨δ, hd, ?_⟩, ?_⟩
  · intro x hx
    have hh : D x = G ⟨x, hx⟩ - F ⟨x, hx⟩ := congrFun hDeq (⟨x, hx⟩ : K)
    change δ ≤ |f x + D x|
    rw [hh, show f x + (G ⟨x, hx⟩ - F ⟨x, hx⟩) = G ⟨x, hx⟩ by change _ + (_ - f x) = _; abel]
    exact hG' _
  · rw [dist_eq_norm, show f - (f + D) = -D by abel, norm_neg]
    exact hDnorm.trans_lt (by dsimp [δ]; linarith)

/-- A nondegenerate preconnected subset of the plane cannot be contained in a countable
    union of compact totally disconnected sets. -/
theorem not_compactTDsmall_of_preconnected {s : Set ℂ} (hc : IsPreconnected s)
    {a b : ℂ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) : ¬CompactTDsmall s := by
  rintro ⟨S, hSc, hS, hcover⟩
  let : Countable S := hSc
  have hd : Dense (⋂ K : S, avoidsZero (K : Set ℂ)) :=
    dense_iInter_of_isOpen (fun K : S => isOpen_avoidsZero K) fun K =>
      dense_avoidsZero (hS K K.2).1 (hS K K.2).2
  let E : Set (BoundedContinuousFunction ℂ ℝ) := {f | f a < 0 ∧ 0 < f b}
  have hE : IsOpen E := by
    change IsOpen ((fun f : BoundedContinuousFunction ℂ ℝ => f a) ⁻¹' Iio (0 : ℝ) ∩
      (fun f : BoundedContinuousFunction ℂ ℝ => f b) ⁻¹' Ioi (0 : ℝ))
    exact (isOpen_Iio.preimage (continuous_eval_const a)).inter
      (isOpen_Ioi.preimage (continuous_eval_const b))
  have hne : E.Nonempty := by
    let L := dist a b
    have hL : 0 < L := dist_pos.mpr hab
    let h : ℂ → ℝ := fun z => min (dist z a) L - L / 2
    have hh : Continuous h := by dsimp [h]; fun_prop
    have hbnd (z) : ‖h z‖ ≤ L := by
      rw [Real.norm_eq_abs, abs_le]
      have h₁ := le_min (dist_nonneg (x := z) (y := a)) hL.le
      have h₂ := min_le_right (dist z a) L
      exact ⟨by dsimp [h]; linarith, by dsimp [h]; linarith⟩
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup h hh L hbnd, ?_⟩
    change min (dist a a) L - L / 2 < 0 ∧ 0 < min (dist b a) L - L / 2
    rw [dist_self, min_eq_left hL.le, dist_comm b a, show dist a b = L from rfl, min_self]
    constructor <;> linarith
  obtain ⟨f, hf, hf'⟩ := hd.inter_open_nonempty E hE hne
  have hord := (hc.image f f.continuous.continuousOn).ordConnected
  obtain ⟨x, hx, hx0⟩ := hord.out (mem_image_of_mem f ha) (mem_image_of_mem f hb)
    (show 0 ∈ Icc (f a) (f b) from ⟨hf.1.le, hf.2.le⟩)
  obtain ⟨K, hK, hxK⟩ := mem_sUnion.1 (hcover hx)
  obtain ⟨δ, hδ, hbound⟩ := mem_iInter.1 hf' (⟨K, hK⟩ : S)
  exact hδ.not_ge (by simpa [hx0] using hbound x hxK)

end MO306175

open Set Filter Topology
open scoped Pointwise

namespace MO306175

private theorem no_interior {s : Set ℂ} (hs : IsNowhereDense s) : ¬(interior s).Nonempty := by
  intro h
  have hn := h.mono (interior_mono (subset_closure : s ⊆ closure s))
  exact Set.not_nonempty_empty (hs ▸ hn)

theorem no_proper_dense_connected_borel (H : AddSubgroup ℂ) (hd : Dense (H : Set ℂ))
    (hc : IsPreconnected (H : Set ℂ)) (hm : MeasurableSet (H : Set ℂ)) : H = ⊤ := by
  classical
  by_contra hproper
  have hHsmall := isMeagre_of_dense_of_ne_top H hd hm.baireMeasurableSet hproper
  obtain ⟨x, hx⟩ := surjective_re H hd hc 1
  have hx0 : (x : ℂ) ≠ 0 := by
    intro h
    change (x : ℂ).re = 1 at hx
    rw [h, Complex.zero_re] at hx
    exact zero_ne_one hx
  have hHbig := not_compactTDsmall_of_preconnected hc x.2 H.zero_mem hx0
  obtain ⟨P, tP, pP, f, hf, hfr⟩ := MeasureTheory.analyticSet_iff_exists_polishSpace_range.1 hm.analyticSet
  let : TopologicalSpace P := tP
  let : PolishSpace P := pP
  have hfH (p : P) : f p ∈ H := by
    change f p ∈ (H : Set ℂ)
    rw [← hfr]
    exact mem_range_self p
  have hsum {X Y : Type} {g : X → ℂ} {k : Y → ℂ}
      (hg : ∀ x, g x ∈ H) (hk : ∀ y, k y ∈ H) : IsMeagre (range g + range k) := by
    apply hHsmall.mono
    rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact H.add_mem (hg x) (hk y)
  obtain ⟨Q, hQc, ⟨q, hq⟩, hQbig⟩ := exists_closed_core CompactTDsmall
    (by intro s t h hs; exact hs.mono h) compactTDsmall_iUnion (f := f) (hfr.symm ▸ hHbig)
  let : PolishSpace Q := hQc.polishSpace
  let g : Q → ℂ := f ∘ Subtype.val
  have hg : Continuous g := hf.comp continuous_subtype_val
  have hgH (p : Q) : g p ∈ H := hfH p
  have hQne : (univ : Set Q).Nonempty := ⟨⟨q, hq⟩, mem_univ _⟩

  -- First find a box in which all continua of the first compact closure are parallel.
  obtain ⟨U, V, hU, hV, hUne, hVne, -, -, -, hVk, hUV⟩ :=
    exists_box_of_meager_sum hg hg (hsum hgH hgH) isOpen_univ isOpen_univ hQne hQne
  obtain ⟨K, hKV, hKk, hKc, s, hs, t, ht, hst⟩ :=
    exists_continuum_of_not_compactTDsmall (hQbig V hV hVne) hVk
  let w := t - s
  have hw : w ≠ 0 := sub_ne_zero.mpr hst.symm
  have hparallel {C : Set ℂ} (hC : C ⊆ closure (g '' U)) (hCk : IsCompact C)
      (hCc : IsPreconnected C) {p r : ℂ} (hp : p ∈ C) (hr : r ∈ C) :
      ((r - p) / w).im = 0 := by
    by_contra h
    exact no_interior (hUV.mono (add_subset_add hC hKV))
      (continua_add_interior hCk hKk hCc hKc hp hr hs ht h)

  -- The projection transverse to the direction w is onto, hence has a nonmeager core.
  let e : ℂ → ℂ := fun z => z / w
  have he : Continuous e := continuous_id.div_const _
  have hei : Function.Injective e := by
    intro a b h
    have h' : a / w = b / w := h
    simpa only [div_mul_cancel₀ _ hw] using congrArg (fun z : ℂ => z * w) h'
  let π : ℂ → ℝ := Complex.im ∘ e
  have hπ : Continuous π := Complex.continuous_im.comp he
  have hπsurj : Function.Surjective π := by
    intro t
    refine ⟨Complex.mk 0 t * w, ?_⟩
    change (Complex.mk 0 t * w / w).im = t
    rw [mul_div_cancel_right₀ _ hw]
  have hπrange : π '' range f = univ := hfr.symm ▸ image_real_eq_univ hd hc hπ hπsurj
  obtain ⟨R, hRc, ⟨r, hr⟩, hRbig⟩ := exists_closed_core (fun s : Set ℂ => IsMeagre (π '' s))
    (by intro s t h hs; exact hs.mono (image_mono h))
    (by intro ι _ A h; rw [image_iUnion]; exact isMeagre_iUnion h)
    (f := f) (by rw [hπrange]; exact not_isMeagre_of_isOpen isOpen_univ ⟨0, mem_univ _⟩)
  let : PolishSpace R := hRc.polishSpace
  let k : R → ℂ := f ∘ Subtype.val
  have hk : Continuous k := hf.comp continuous_subtype_val
  have hkH (p : R) : k p ∈ H := hfH p
  have hRne : (univ : Set R).Nonempty := ⟨⟨r, hr⟩, mem_univ _⟩

  -- A second box supplies a segment and a compact set with a thick transverse projection.
  obtain ⟨U', V', hU', hV', hUne', hVne', hUsub, -, hUk', hVk', hUV'⟩ :=
    exists_box_of_meager_sum hg hk (hsum hgH hkH) hU isOpen_univ hUne hRne
  obtain ⟨C, hCU', hCk, hCc, p, hp, u, hu, hpu⟩ :=
    exists_continuum_of_not_compactTDsmall (hQbig U' hU' hUne') hUk'
  have hCU : C ⊆ closure (g '' U) := hCU'.trans (closure_mono (image_mono hUsub))
  have horiz : ∀ z ∈ e '' C, z.im = (e p).im := by
    rintro _ ⟨z, hz, rfl⟩
    have hh := hparallel hCU hCk hCc hp hz
    rw [sub_div, Complex.sub_im] at hh
    exact sub_eq_zero.mp hh
  obtain ⟨a, b, c, hab, hseg⟩ := horizontal_segment (hCc.image e he.continuousOn)
    (mem_image_of_mem e hp) (mem_image_of_mem e hu) (fun h => hpu (hei h)) horiz
  obtain ⟨v, hv⟩ := hVne'
  let z₀ := (e (k v)).re
  let ε := (b - a) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  let W := V' ∩ (Complex.re ∘ e ∘ k) ⁻¹' Ioo (z₀ - ε) (z₀ + ε)
  have hW : IsOpen W := hV'.inter (isOpen_Ioo.preimage (Complex.continuous_re.comp (he.comp hk)))
  have hWne : W.Nonempty := ⟨v, hv, (show z₀ - ε < z₀ ∧ z₀ < z₀ + ε from ⟨by linarith, by linarith⟩)⟩
  let D := closure (k '' W)
  have hDsub : D ⊆ closure (k '' V') := closure_mono (image_mono inter_subset_left)
  have hDk : IsCompact D := hVk'.of_isClosed_subset isClosed_closure hDsub
  have hDstrip : ∀ z ∈ e '' D, z.re ∈ Icc (z₀ - ε) (z₀ + ε) := by
    have hDsub' : D ⊆ (Complex.re ∘ e) ⁻¹' Icc (z₀ - ε) (z₀ + ε) := by
      apply closure_minimal _ (isClosed_Icc.preimage (Complex.continuous_re.comp he))
      rintro _ ⟨x, hx, rfl⟩
      have h : (e (k x)).re ∈ Ioo (z₀ - ε) (z₀ + ε) := hx.2
      exact ⟨h.1.le, h.2.le⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hDsub' hz
  have hDproj : (interior (Complex.im '' (e '' D))).Nonempty := by
    have hDpos : ¬IsMeagre (Complex.im '' (e '' D)) := by
      rw [image_image]
      intro h
      exact hRbig W hW hWne (h.mono (image_mono subset_closure))
    by_contra! h
    apply hDpos
    have hclosed := ((hDk.image he).image Complex.continuous_im).isClosed
    apply IsNowhereDense.isMeagre
    change interior (closure (Complex.im '' (e '' D))) = ∅
    rwa [hclosed.closure_eq]
  have hCD := div_add_interior hw (segment_add_interior hseg hDstrip
    (show (z₀ + ε) - (z₀ - ε) < b - a by dsimp [ε]; linarith) hDproj)
  exact no_interior (hUV'.mono (add_subset_add hCU' hDsub)) hCD

end MO306175

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306175.main) := by
  rintro ⟨H, hproper, hd, hc, hm⟩
  exact hproper (MO306175.no_proper_dense_connected_borel H hd hc.isPreconnected hm)
