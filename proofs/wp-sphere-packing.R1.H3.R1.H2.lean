import OMAReductions.R_wp_sphere_packing_R1_H3_R1

/-!
# Proof of `wp-sphere-packing.R1.H3.R1.H2`

Given a uniform volume bound `|F| * vol(B(0, 1)) ≤ D * L^6` for every finite unit-ball packing
centered in the cube `[0, L]^6 ⊆ ℝ^6`, we prove `upperDensity 6 C ≤ D` for every unit-ball
packing `C ⊆ ℝ^6` by averaging the shifted-cube count over `t ∈ B(0, R + 1 + 6 * L)` using
`lintegral` and comparing ball volumes via `Measure.addHaar_ball`.
-/

open MeasureTheory OMA.S_wp_sphere_packing
open scoped ENNReal

private abbrev E6 := EuclideanSpace ℝ (Fin 6)

private lemma volume_ball_eq (x : E6) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ 6) * volume (Metric.ball (0 : E6) 1) := by
  have h := Measure.addHaar_ball (volume : Measure E6) x hr
  simpa only [finrank_euclideanSpace_fin] using h

private lemma volume_ball_one (x : E6) :
    volume (Metric.ball x 1) = volume (Metric.ball (0 : E6) 1) := by
  simpa using volume_ball_eq x zero_le_one

open Classical in
private lemma exists_finset_subset_card {α : Type*} {s : Set α} (hs : s.Infinite) :
    ∀ k : ℕ, ∃ F : Finset α, (↑F : Set α) ⊆ s ∧ F.card = k
  | 0 => ⟨∅, by simp, rfl⟩
  | k + 1 => by
    obtain ⟨F, hFsub, hFcard⟩ := exists_finset_subset_card hs k
    have hne : (s \ (↑F : Set α)).Nonempty := by
      by_contra h
      have hsub : s ⊆ (↑F : Set α) := fun x hxs => by
        by_contra hxF
        exact h ⟨x, hxs, hxF⟩
      exact hs (F.finite_toSet.subset hsub)
    obtain ⟨x, hxs, hxF⟩ := hne
    have hxF' : x ∉ F := hxF
    exact ⟨insert x F, by simpa only [Finset.coe_insert] using Set.insert_subset hxs hFsub, by simp [hxF', hFcard]⟩

private lemma packing_inter_ball_finite {C : Set E6} (hC : IsSpherePacking 6 C) {M : ℝ} (hM : 0 < M) :
    (C ∩ Metric.ball (0 : E6) M).Finite := by
  by_contra hinf
  have hinf' : (C ∩ Metric.ball (0 : E6) M).Infinite := hinf
  let K : ℕ := ⌈(M + 1) ^ 6⌉₊ + 1
  obtain ⟨F, hFsub, hFcard⟩ := exists_finset_subset_card hinf' K
  have hdisj : Set.PairwiseDisjoint (↑F : Set E6) (fun x => Metric.ball x 1) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    have hdist : 2 ≤ dist x y := hC x (hFsub hx).1 y (hFsub hy).1 hxy
    have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [Metric.mem_ball] at hzx hzy
    rw [dist_comm x z] at htri
    linarith
  have hsub_ball : (⋃ x ∈ F, Metric.ball x 1) ⊆ Metric.ball (0 : E6) (M + 1) := by
    intro z hz
    simp only [Set.mem_iUnion, exists_prop] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    have hxM : dist x 0 < M := (hFsub hx).2
    rw [Metric.mem_ball] at hzx ⊢
    linarith [dist_triangle z x 0]
  have hvol_eq : volume (⋃ x ∈ F, Metric.ball x 1) =
      (K : ℝ≥0∞) * volume (Metric.ball (0 : E6) 1) := by
    rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
    simp only [volume_ball_one, Finset.sum_const, nsmul_eq_mul, hFcard]
  have hvol_le : (K : ℝ≥0∞) * volume (Metric.ball (0 : E6) 1) ≤
      ENNReal.ofReal ((M + 1) ^ 6) * volume (Metric.ball (0 : E6) 1) := by
    rw [← hvol_eq, ← volume_ball_eq (0 : E6) (by linarith : 0 ≤ M + 1)]
    exact measure_mono hsub_ball
  have hv_ne_top : volume (Metric.ball (0 : E6) 1) ≠ ∞ :=
    (measure_ball_lt_top (μ := (volume : Measure E6))).ne
  have hv_pos : 0 < (volume (Metric.ball (0 : E6) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E6) zero_lt_one).ne' hv_ne_top
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv_ne_top) hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at htr
  have hK_real : (K : ℝ) ≤ (M + 1) ^ 6 := le_of_mul_le_mul_right htr hv_pos
  have hK_gt : (M + 1) ^ 6 < (K : ℝ) := by
    have h1 : (M + 1) ^ 6 ≤ (⌈(M + 1) ^ 6⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only [K]
    push_cast
    linarith
  linarith

private def cube (L : ℝ) : Set E6 :=
  (@WithLp.ofLp 2 (Fin 6 → ℝ)) ⁻¹' (Set.univ.pi fun _ : Fin 6 => Set.Icc (0 : ℝ) L)

private lemma mem_cube_iff (L : ℝ) (u : E6) :
    u ∈ cube L ↔ ∀ i : Fin 6, u i ∈ Set.Icc (0 : ℝ) L := by
  simp only [cube, Set.mem_preimage, Set.mem_univ_pi]

private lemma measurableSet_cube (L : ℝ) : MeasurableSet (cube L) := by
  have hpi : MeasurableSet (Set.univ.pi fun _ : Fin 6 => Set.Icc (0 : ℝ) L) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  exact hpi.preimage (PiLp.volume_preserving_ofLp (Fin 6)).measurable

private lemma volume_cube {L : ℝ} (hL : 0 ≤ L) :
    volume (cube L) = ENNReal.ofReal (L ^ 6) := by
  have hpi : MeasurableSet (Set.univ.pi fun _ : Fin 6 => Set.Icc (0 : ℝ) L) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [cube, (PiLp.volume_preserving_ofLp (Fin 6)).measure_preimage hpi.nullMeasurableSet,
    volume_pi_pi]
  simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow hL]

private lemma norm_le_of_mem_cube {L : ℝ} (hL : 0 ≤ L) {u : E6} (hu : u ∈ cube L) :
    ‖u‖ ≤ 6 * L := by
  rw [mem_cube_iff] at hu
  rw [PiLp.norm_eq_of_L2]
  have hsum : ∑ i : Fin 6, ‖u i‖ ^ 2 ≤ (6 * L) ^ 2 := by
    have hle : ∑ i : Fin 6, ‖u i‖ ^ 2 ≤ ∑ _i : Fin 6, L ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := hu i
      rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
      exact sq_le_sq' (by linarith [hi.1, hi.2]) hi.2
    have hconst : (∑ _i : Fin 6, L ^ 2) = 6 * L ^ 2 := by simp
    nlinarith [sq_nonneg L]
  calc
    √(∑ i : Fin 6, ‖u i‖ ^ 2) ≤ √((6 * L) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 6 * L := Real.sqrt_sq (by linarith)

open Classical in
private lemma card_finset_mul_vol_le {L D R : ℝ} (hL : 0 < L) (hD : 0 ≤ D) (hR : 0 < R)
    (hcount : ∀ F : Finset E6, IsSpherePacking 6 (↑F : Set E6) →
      (∀ x ∈ F, ∀ i : Fin 6, x i ∈ Set.Icc (0 : ℝ) L) →
      (F.card : ℝ) * (volume (Metric.ball (0 : E6) 1)).toReal ≤ D * L ^ 6)
    (S : Finset E6) (hS_pack : IsSpherePacking 6 (↑S : Set E6))
    (hS_ball : ∀ c ∈ S, c ∈ Metric.ball (0 : E6) (R + 1)) :
    (S.card : ℝ) * (volume (Metric.ball (0 : E6) 1)).toReal ≤
      D * (volume (Metric.ball (0 : E6) (R + 1 + 6 * L))).toReal := by
  let B' : Set E6 := Metric.ball (0 : E6) (R + 1 + 6 * L)
  let Q : Set E6 := cube L
  let Qc : E6 → Set E6 := fun c => (fun t : E6 => c - t) ⁻¹' Q
  have hQ_meas : MeasurableSet Q := measurableSet_cube L
  have hQc_meas : ∀ c : E6, MeasurableSet (Qc c) := fun c =>
    hQ_meas.preimage (measurable_const.sub measurable_id)
  have hQc_sub : ∀ c ∈ S, Qc c ⊆ B' := by
    intro c hc t ht
    have hnorm_ct : ‖c - t‖ ≤ 6 * L := norm_le_of_mem_cube hL.le ht
    have hnorm_c : ‖c‖ < R + 1 := by simpa [Metric.mem_ball, dist_zero_right] using hS_ball c hc
    have ht_eq : t = c - (c - t) := by abel
    have hnorm_t : ‖t‖ < R + 1 + 6 * L := by
      rw [ht_eq]
      calc ‖c - (c - t)‖ ≤ ‖c‖ + ‖c - t‖ := norm_sub_le c (c - t)
        _ < R + 1 + 6 * L := by linarith
    simpa [B', Metric.mem_ball, dist_zero_right] using hnorm_t
  have hQc_vol : ∀ c : E6, volume (Qc c) = ENNReal.ofReal (L ^ 6) := by
    intro c
    rw [show Qc c = (fun t : E6 => c - t) ⁻¹' Q from rfl,
      (Measure.measurePreserving_sub_left (volume : Measure E6) c).measure_preimage
        hQ_meas.nullMeasurableSet,
      volume_cube hL.le]
  let V1 : ℝ := (volume (Metric.ball (0 : E6) 1)).toReal
  have hV1_pos : 0 < V1 := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : E6) zero_lt_one).ne'
    (measure_ball_lt_top (μ := (volume : Measure E6))).ne
  have hpt : ∀ t : E6,
      (∑ c ∈ S, (Qc c).indicator 1 t) ≤ ENNReal.ofReal (D * L ^ 6 / V1) := by
    intro t
    let Ft : Finset E6 := (S.filter fun c => c - t ∈ Q).image (fun c => c - t)
    have hsum_eq : (∑ c ∈ S, (Qc c).indicator 1 t) = (Ft.card : ℝ≥0∞) := by
      have hinj : Function.Injective (fun c : E6 => c - t) :=
        fun a b h => by simpa using congrArg (· + t) h
      rw [Finset.card_image_of_injective _ hinj, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Qc, Set.indicator_apply, Set.mem_preimage, Pi.one_apply]
    rw [hsum_eq]
    have hFt_pack : IsSpherePacking 6 (↑Ft : Set E6) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨cx, hcx, rfl⟩ := hx
      obtain ⟨cy, hcy, rfl⟩ := hy
      have hcxy : cx ≠ cy := fun h => hxy (by rw [h])
      have hdist := hS_pack cx (Finset.mem_filter.mp hcx).1 cy (Finset.mem_filter.mp hcy).1 hcxy
      rw [dist_eq_norm] at hdist ⊢
      rwa [sub_sub_sub_cancel_right]
    have hFt_cube : ∀ x ∈ Ft, ∀ i : Fin 6, x i ∈ Set.Icc (0 : ℝ) L := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      exact (mem_cube_iff L (c - t)).mp (Finset.mem_filter.mp hc).2
    have hFt_bound : (Ft.card : ℝ) * V1 ≤ D * L ^ 6 := hcount Ft hFt_pack hFt_cube
    have hFt_div : (Ft.card : ℝ) ≤ D * L ^ 6 / V1 := (le_div_iff₀ hV1_pos).mpr hFt_bound
    rw [← ENNReal.ofReal_natCast Ft.card]
    exact ENNReal.ofReal_le_ofReal hFt_div
  have hLHS : ∫⁻ t in B', (∑ c ∈ S, (Qc c).indicator 1 t) ∂volume =
      (S.card : ℝ≥0∞) * ENNReal.ofReal (L ^ 6) := by
    rw [lintegral_finsetSum S (fun c _ => measurable_one.indicator (hQc_meas c))]
    have hterm : ∀ c ∈ S, ∫⁻ t in B', (Qc c).indicator 1 t ∂volume = ENNReal.ofReal (L ^ 6) := by
      intro c hc
      rw [lintegral_indicator_one (hQc_meas c), Measure.restrict_apply (hQc_meas c),
        Set.inter_eq_left.mpr (hQc_sub c hc), hQc_vol c]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hRHS : ∫⁻ t in B', (∑ c ∈ S, (Qc c).indicator 1 t) ∂volume ≤
      ENNReal.ofReal (D * L ^ 6 / V1) * volume B' := by
    calc
      ∫⁻ t in B', (∑ c ∈ S, (Qc c).indicator 1 t) ∂volume
          ≤ ∫⁻ _t in B', ENNReal.ofReal (D * L ^ 6 / V1) ∂volume :=
            setLIntegral_mono' measurableSet_ball fun t _ => hpt t
      _ = ENNReal.ofReal (D * L ^ 6 / V1) * volume B' := setLIntegral_const B' _
  have hineq : (S.card : ℝ≥0∞) * ENNReal.ofReal (L ^ 6) ≤
      ENNReal.ofReal (D * L ^ 6 / V1) * volume B' := hLHS ▸ hRHS
  have hB'_ne_top : volume B' ≠ ∞ := (measure_ball_lt_top (μ := (volume : Measure E6))).ne
  have hineq_real : (S.card : ℝ) * L ^ 6 ≤ (D * L ^ 6 / V1) * (volume B').toReal := by
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB'_ne_top) hineq
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at htr
    exact htr
  have hmul : (S.card : ℝ) * V1 * L ^ 6 ≤ D * (volume B').toReal * L ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_right hineq_real hV1_pos.le
    have hlhs : (S.card : ℝ) * L ^ 6 * V1 = (S.card : ℝ) * V1 * L ^ 6 := by ring
    have hrhs : (D * L ^ 6 / V1) * (volume B').toReal * V1 = D * (volume B').toReal * L ^ 6 := by
      rw [mul_assoc, mul_comm (volume B').toReal V1, ← mul_assoc, div_mul_cancel₀ _ hV1_pos.ne']
      ring
    linarith
  exact le_of_mul_le_mul_right hmul (by positivity)

private lemma one_add_pow_six_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 + u) ^ 6 ≤ 1 + 63 * u := by
  have h2 : u ^ 2 ≤ u := by simpa [sq] using mul_le_of_le_one_right hu0 hu1
  have h3 : u ^ 3 ≤ u := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) hu1).trans h2
  have h4 : u ^ 4 ≤ u := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) hu1).trans h3
  have h5 : u ^ 5 ≤ u := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) hu1).trans h4
  have h6 : u ^ 6 ≤ u := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) hu1).trans h5
  have hexp : (1 + u) ^ 6 =
      1 + 6 * u + 15 * u ^ 2 + 20 * u ^ 3 + 15 * u ^ 4 + 6 * u ^ 5 + u ^ 6 := by ring
  linarith

open Classical in
theorem OMA.solution : OMA.R_wp_sphere_packing_R1_H3_R1.H2 := by
  intro L D hL hD hcount C hC
  unfold upperDensity
  have hdens : ∀ R : ℝ, 0 < R →
      (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : E6) R)).toReal /
        (volume (Metric.ball (0 : E6) R)).toReal ≤
        D * (1 + (1 + 6 * L) / R) ^ 6 := by
    intro R hR
    have hfin := packing_inter_ball_finite hC (show 0 < R + 1 by linarith)
    let S : Finset E6 := hfin.toFinset
    have hS_mem : ∀ c, c ∈ S ↔ c ∈ C ∧ c ∈ Metric.ball (0 : E6) (R + 1) := by
      intro c
      simp [S]
    have hS_pack : IsSpherePacking 6 (↑S : Set E6) :=
      fun x hx y hy hxy => hC x ((hS_mem x).mp hx).1 y ((hS_mem y).mp hy).1 hxy
    have hS_ball : ∀ c ∈ S, c ∈ Metric.ball (0 : E6) (R + 1) :=
      fun c hc => ((hS_mem c).mp hc).2
    have hcover : ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : E6) R) ⊆
        ⋃ c ∈ S, Metric.ball c 1 := by
      intro y hy
      rcases hy with ⟨hyU, hyR⟩
      simp only [Set.mem_iUnion, exists_prop] at hyU ⊢
      obtain ⟨x, hxC, hyx⟩ := hyU
      refine ⟨x, (hS_mem x).mpr ⟨hxC, ?_⟩, hyx⟩
      rw [Metric.mem_ball] at hyx hyR ⊢
      rw [dist_comm] at hyx
      linarith [dist_triangle x y 0]
    have hvol_le : volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : E6) R) ≤
        (S.card : ℝ≥0∞) * volume (Metric.ball (0 : E6) 1) := by
      calc
        volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : E6) R)
            ≤ volume (⋃ c ∈ S, Metric.ball c 1) := measure_mono hcover
        _ ≤ ∑ c ∈ S, volume (Metric.ball c 1) := measure_biUnion_finset_le S _
        _ = (S.card : ℝ≥0∞) * volume (Metric.ball (0 : E6) 1) := by
            simp only [volume_ball_one, Finset.sum_const, nsmul_eq_mul]
    have hv1_ne_top : volume (Metric.ball (0 : E6) 1) ≠ ∞ :=
      (measure_ball_lt_top (μ := (volume : Measure E6))).ne
    have hv1_pos : 0 < (volume (Metric.ball (0 : E6) 1)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E6) zero_lt_one).ne' hv1_ne_top
    have hnum_le : (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : E6) R)).toReal ≤
        (S.card : ℝ) * (volume (Metric.ball (0 : E6) 1)).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top S.card) hv1_ne_top)
        hvol_le
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using h
    have havg := card_finset_mul_vol_le hL hD hR hcount S hS_pack hS_ball
    have hvolR : (volume (Metric.ball (0 : E6) R)).toReal =
        R ^ 6 * (volume (Metric.ball (0 : E6) 1)).toReal := by
      rw [volume_ball_eq (0 : E6) hR.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hvolB' : (volume (Metric.ball (0 : E6) (R + 1 + 6 * L))).toReal =
        (R + 1 + 6 * L) ^ 6 * (volume (Metric.ball (0 : E6) 1)).toReal := by
      rw [volume_ball_eq (0 : E6) (by linarith), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
    have hden_pos : 0 < R ^ 6 * (volume (Metric.ball (0 : E6) 1)).toReal := by positivity
    rw [hvolR, div_le_iff₀ hden_pos]
    have hstep : (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : E6) R)).toReal ≤
        D * ((R + 1 + 6 * L) ^ 6 * (volume (Metric.ball (0 : E6) 1)).toReal) := by
      rw [← hvolB']
      exact hnum_le.trans havg
    have heq : D * (1 + (1 + 6 * L) / R) ^ 6 * (R ^ 6 * (volume (Metric.ball (0 : E6) 1)).toReal) =
        D * ((R + 1 + 6 * L) ^ 6 * (volume (Metric.ball (0 : E6) 1)).toReal) := by
      have hratio : (1 + (1 + 6 * L) / R) * R = R + 1 + 6 * L := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hR.ne']
        ring
      calc
        D * (1 + (1 + 6 * L) / R) ^ 6 * (R ^ 6 * (volume (Metric.ball (0 : E6) 1)).toReal)
            = D * (((1 + (1 + 6 * L) / R) * R) ^ 6 * (volume (Metric.ball (0 : E6) 1)).toReal) := by
              rw [mul_pow]
              ring
        _ = D * ((R + 1 + 6 * L) ^ 6 * (volume (Metric.ball (0 : E6) 1)).toReal) := by
              rw [hratio]
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le Filter.atTop fun R =>
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
  let R0 : ℝ := max (1 + 6 * L) (63 * D * (1 + 6 * L) / ε + 1)
  refine Filter.eventually_atTop.mpr ⟨R0, fun R hR => ?_⟩
  have hR_ge1 : 1 + 6 * L ≤ R := (le_max_left _ _).trans hR
  have hR_ge2 : 63 * D * (1 + 6 * L) / ε + 1 ≤ R := (le_max_right _ _).trans hR
  have hR_pos : 0 < R := by linarith
  have hu_nonneg : 0 ≤ (1 + 6 * L) / R := by positivity
  have hu_le_one : (1 + 6 * L) / R ≤ 1 := (div_le_one hR_pos).mpr hR_ge1
  have hpow6 : (1 + (1 + 6 * L) / R) ^ 6 ≤ 1 + 63 * ((1 + 6 * L) / R) :=
    one_add_pow_six_le hu_nonneg hu_le_one
  have hmul_D : D * (1 + (1 + 6 * L) / R) ^ 6 ≤ D * (1 + 63 * ((1 + 6 * L) / R)) :=
    mul_le_mul_of_nonneg_left hpow6 hD
  have hterm_le : 63 * D * ((1 + 6 * L) / R) ≤ ε := by
    have hR_pos' : 63 * D * (1 + 6 * L) / ε ≤ R := by linarith
    have h1 : 63 * D * (1 + 6 * L) ≤ R * ε := (div_le_iff₀ hε).mp hR_pos'
    rw [show 63 * D * ((1 + 6 * L) / R) = (63 * D * (1 + 6 * L)) / R by ring]
    exact (div_le_iff₀ hR_pos).mpr (by rw [mul_comm ε R]; exact h1)
  have hfinal : D * (1 + 63 * ((1 + 6 * L) / R)) ≤ D + ε := by
    have heq : D * (1 + 63 * ((1 + 6 * L) / R)) = D + 63 * D * ((1 + 6 * L) / R) := by ring
    linarith
  exact (hdens R hR_pos).trans (hmul_D.trans hfinal)
