import OMAStatements.S_oeis_a399456

/-!
Disproof of `OMA.S_oeis_a399456.main` via a smoothed Reuleaux triangle
`K = (7/8) * T + closedBall 0 (1/16)` of constant width `1` in a double-lattice packing.
-/

open scoped Pointwise Classical
open MeasureTheory OMA.S_oeis_a399456

namespace OMA.Disproof_oeis_a399456

/-! ### Constants and coordinate helpers -/

noncomputable def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

@[simp] lemma pt_zero (x y : ℝ) : (pt x y).ofLp 0 = x := rfl
@[simp] lemma pt_one (x y : ℝ) : (pt x y).ofLp 1 = y := rfl

lemma plane_ext {a b : Plane} (h0 : a.ofLp 0 = b.ofLp 0) (h1 : a.ofLp 1 = b.ofLp 1) : a = b := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1

@[simp] lemma add_ofLp (a b : Plane) (i : Fin 2) : (a + b).ofLp i = a.ofLp i + b.ofLp i := rfl
@[simp] lemma sub_ofLp (a b : Plane) (i : Fin 2) : (a - b).ofLp i = a.ofLp i - b.ofLp i := rfl
@[simp] lemma neg_ofLp (a : Plane) (i : Fin 2) : (-a).ofLp i = -a.ofLp i := rfl
@[simp] lemma smul_ofLp (c : ℝ) (a : Plane) (i : Fin 2) : (c • a).ofLp i = c * a.ofLp i := rfl
@[simp] lemma zero_ofLp (i : Fin 2) : (0 : Plane).ofLp i = 0 := rfl

lemma norm_sq_eq (z : Plane) : ‖z‖ ^ 2 = z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  have hnonneg : 0 ≤ ∑ i : Fin 2, ‖z.ofLp i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [Real.sq_sqrt hnonneg, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma dist_sq_eq (a b : Plane) :
    dist a b ^ 2 = (a.ofLp 0 - b.ofLp 0) ^ 2 + (a.ofLp 1 - b.ofLp 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  simp

lemma inner_eq (a b : Plane) :
    inner ℝ a b = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

noncomputable def s : ℝ := 7 / 8
noncomputable def r : ℝ := 1 / 16
noncomputable def rad : ℝ := 15 / 16
noncomputable def dy : ℝ := 47 / 30
noncomputable def cy : ℝ := -7 / 24

noncomputable def v0 : Plane := pt 0 (Real.sqrt 3 / 2)
noncomputable def v1 : Plane := pt (-1 / 2) 0
noncomputable def v2 : Plane := pt (1 / 2) 0

noncomputable def p0 : Plane := s • v0
noncomputable def p1 : Plane := s • v1
noncomputable def p2 : Plane := s • v2

noncomputable def T : Set Plane :=
  Metric.closedBall v0 1 ∩ Metric.closedBall v1 1 ∩ Metric.closedBall v2 1

noncomputable def K : Set Plane :=
  (s • T) + Metric.closedBall (0 : Plane) r

lemma dist_v0_v1 : dist v0 v1 = 1 := by
  rw [← sq_eq_sq₀ dist_nonneg zero_le_one, dist_sq_eq]
  simp only [v0, v1, pt_zero, pt_one, sub_zero, zero_sub, neg_sq]
  simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

lemma dist_v0_v2 : dist v0 v2 = 1 := by
  rw [← sq_eq_sq₀ dist_nonneg zero_le_one, dist_sq_eq]
  simp only [v0, v2, pt_zero, pt_one, sub_zero, zero_sub]
  simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

lemma dist_v1_v2 : dist v1 v2 = 1 := by
  rw [← sq_eq_sq₀ dist_nonneg zero_le_one, dist_sq_eq]
  simp [v1, v2]
  norm_num

/-! ### Section 1: Numeric bounds and general density upper bounds -/

lemma sqrt3_gt : (173205 : ℝ) / 100000 < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

lemma sqrt3_lt : Real.sqrt 3 < (173206 : ℝ) / 100000 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma sqrt7_gt : (264575 : ℝ) / 100000 < Real.sqrt 7 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

lemma sqrt15_gt : (387298 : ℝ) / 100000 < Real.sqrt 15 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

lemma resnikoffDensity_lt : resnikoffDensity < 923 / 1000 := by
  unfold resnikoffDensity
  have hpi := Real.pi_lt_d4
  have h3gt := sqrt3_gt
  have h3lt := sqrt3_lt
  have h7gt := sqrt7_gt
  have h15gt := sqrt15_gt
  have hden : 0 < Real.sqrt 15 + Real.sqrt 7 - 2 * Real.sqrt 3 := by linarith
  rw [div_lt_iff₀ hden]
  linarith

lemma ratio_nonneg (S : Set (Set Plane)) (R : ℝ) :
    0 ≤ (volume ((⋃ A ∈ S, A) ∩ Metric.ball (0 : Plane) R)).toReal /
      (volume (Metric.ball (0 : Plane) R)).toReal :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma ratio_le_one (S : Set (Set Plane)) (R : ℝ) :
    (volume ((⋃ A ∈ S, A) ∩ Metric.ball (0 : Plane) R)).toReal /
      (volume (Metric.ball (0 : Plane) R)).toReal ≤ 1 := by
  by_cases hR : R ≤ 0
  · simp [Metric.ball_eq_empty.2 hR]
  · have hball_ne_top : volume (Metric.ball (0 : Plane) R) ≠ ⊤ := measure_ball_lt_top.ne
    have hmono :
        (volume ((⋃ A ∈ S, A) ∩ Metric.ball (0 : Plane) R)).toReal ≤
          (volume (Metric.ball (0 : Plane) R)).toReal :=
      ENNReal.toReal_mono hball_ne_top (measure_mono Set.inter_subset_right)
    exact div_le_one_of_le₀ hmono ENNReal.toReal_nonneg

lemma upperDensity_le_one (S : Set (Set Plane)) : upperDensity S ≤ 1 := by
  unfold upperDensity
  refine Filter.limsup_le_of_le ?_ (Filter.Eventually.of_forall (ratio_le_one S))
  exact Filter.isCoboundedUnder_le_of_le Filter.atTop (fun R => ratio_nonneg S R)

lemma packingDensity_le_one (L : Set Plane) : packingDensity L ≤ 1 := by
  unfold packingDensity
  refine Real.sSup_le ?_ zero_le_one
  rintro d ⟨S, _, rfl⟩
  exact upperDensity_le_one S

lemma bddAbove_packingDensity (L : Set Plane) :
    BddAbove { d : ℝ | ∃ S : Set (Set Plane), IsCongruentPacking L S ∧ d = upperDensity S } :=
  ⟨1, by rintro d ⟨S, _, rfl⟩; exact upperDensity_le_one S⟩

lemma bddAbove_maxConstantWidth :
    BddAbove { d : ℝ | ∃ L : Set Plane, IsConstantWidth L ∧ d = packingDensity L } :=
  ⟨1, by rintro d ⟨L, _, rfl⟩; exact packingDensity_le_one L⟩

/-! ### Section 2: `K` is a body of constant width `1` -/

lemma v0_mem_T : v0 ∈ T := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp
  · rw [Metric.mem_closedBall, dist_v0_v1]
  · rw [Metric.mem_closedBall, dist_v0_v2]

lemma v1_mem_T : v1 ∈ T := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_comm, dist_v0_v1]
  · simp
  · rw [Metric.mem_closedBall, dist_v1_v2]

lemma v2_mem_T : v2 ∈ T := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_comm, dist_v0_v2]
  · rw [Metric.mem_closedBall, dist_comm, dist_v1_v2]
  · simp

lemma T_nonempty : T.Nonempty := ⟨v0, v0_mem_T⟩

lemma T_isCompact : IsCompact T :=
  ((isCompact_closedBall v0 1).inter (isCompact_closedBall v1 1)).inter (isCompact_closedBall v2 1)

lemma T_convex : Convex ℝ T :=
  ((convex_closedBall v0 1).inter (convex_closedBall v1 1)).inter (convex_closedBall v2 1)

lemma cone_minmax_of_equilateral {a b c u : Plane} {α β : ℝ}
    (hab : dist a b = 1) (hac : dist a c = 1) (hbc : dist b c = 1)
    (hu : ‖u‖ = 1) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hu_eq : u = α • (b - a) + β • (c - a)) :
    a ∈ Metric.closedBall a 1 ∩ Metric.closedBall b 1 ∩ Metric.closedBall c 1 ∧
    a + u ∈ Metric.closedBall a 1 ∩ Metric.closedBall b 1 ∩ Metric.closedBall c 1 ∧
    (∀ x ∈ Metric.closedBall a 1 ∩ Metric.closedBall b 1 ∩ Metric.closedBall c 1,
      inner ℝ u a ≤ inner ℝ u x ∧ inner ℝ u x ≤ inner ℝ u (a + u)) ∧
    inner ℝ u (a + u) - inner ℝ u a = 1 := by
  have hba : ‖b - a‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hab
  have hca : ‖c - a‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hac
  have hbc' : ‖(b - a) - (c - a)‖ = 1 := by
    have : (b - a) - (c - a) = b - c := by abel
    rw [this, ← dist_eq_norm]; exact hbc
  have hinner_bc : inner ℝ (b - a) (c - a) = 1 / 2 := by
    have hsq : ‖(b - a) - (c - a)‖ ^ 2 = 1 := by rw [hbc']; norm_num
    rw [norm_sub_sq_real, hba, hca] at hsq
    linarith
  have hinner_cb : inner ℝ (c - a) (b - a) = 1 / 2 := by
    rw [real_inner_comm]
    exact hinner_bc
  have hnorm_u_sq : α ^ 2 + α * β + β ^ 2 = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
    rw [hu_eq, norm_add_sq_real, norm_smul, norm_smul, hba, hca,
      Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ,
      inner_smul_left, inner_smul_right, hinner_bc] at hsq
    simp only [starRingEnd_apply, star_trivial] at hsq
    linarith
  have h1 : 1 ≤ 2 * α + β := by
    have hsq : 1 ≤ (2 * α + β) ^ 2 := by nlinarith
    nlinarith
  have h2 : 1 ≤ α + 2 * β := by
    have hsq : 1 ≤ (α + 2 * β) ^ 2 := by nlinarith
    nlinarith
  have hau_mem : a + u ∈ Metric.closedBall a 1 ∩ Metric.closedBall b 1 ∩ Metric.closedBall c 1 := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hu]
    · rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) zero_le_one]
      have hdiff : (a + u) - b = u - (b - a) := by abel
      rw [hdiff, norm_sub_sq_real, hu, hba, hu_eq, inner_add_left, inner_smul_left,
        inner_smul_left, real_inner_self_eq_norm_sq, hba, hinner_cb]
      simp only [starRingEnd_apply, star_trivial]
      linarith
    · rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) zero_le_one]
      have hdiff : (a + u) - c = u - (c - a) := by abel
      rw [hdiff, norm_sub_sq_real, hu, hca, hu_eq, inner_add_left, inner_smul_left,
        inner_smul_left, real_inner_self_eq_norm_sq, hca, hinner_bc]
      simp only [starRingEnd_apply, star_trivial]
      linarith
  have ha_mem : a ∈ Metric.closedBall a 1 ∩ Metric.closedBall b 1 ∩ Metric.closedBall c 1 := by
    refine ⟨⟨by simp, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, hab]
    · rw [Metric.mem_closedBall, hac]
  refine ⟨ha_mem, hau_mem, ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨⟨hxa, hxb⟩, hxc⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hxa hxb hxc
    have hxb' : 0 ≤ inner ℝ (b - a) (x - a) := by
      have hdiff : x - b = (x - a) - (b - a) := by abel
      have hsq : ‖(x - a) - (b - a)‖ ^ 2 ≤ 1 := by
        rw [← hdiff]
        nlinarith [norm_nonneg (x - b)]
      rw [norm_sub_sq_real, hba, real_inner_comm] at hsq
      nlinarith [sq_nonneg ‖x - a‖]
    have hxc' : 0 ≤ inner ℝ (c - a) (x - a) := by
      have hdiff : x - c = (x - a) - (c - a) := by abel
      have hsq : ‖(x - a) - (c - a)‖ ^ 2 ≤ 1 := by
        rw [← hdiff]
        nlinarith [norm_nonneg (x - c)]
      rw [norm_sub_sq_real, hca, real_inner_comm] at hsq
      nlinarith [sq_nonneg ‖x - a‖]
    have hlo : 0 ≤ inner ℝ u (x - a) := by
      rw [hu_eq, inner_add_left, inner_smul_left, inner_smul_left]
      positivity
    have hhi : inner ℝ u (x - a) ≤ 1 := by
      calc inner ℝ u (x - a) ≤ ‖u‖ * ‖x - a‖ := real_inner_le_norm u (x - a)
        _ ≤ 1 * 1 := by rw [hu]; exact mul_le_mul_of_nonneg_left hxa zero_le_one
        _ = 1 := by norm_num
    rw [inner_sub_right] at hlo hhi
    rw [inner_add_right, real_inner_self_eq_norm_sq, hu]
    constructor <;> linarith
  · rw [inner_add_right, real_inner_self_eq_norm_sq, hu]
    norm_num

lemma T_minmax_nonneg_y {u : Plane} (hu : ‖u‖ = 1) (hy : 0 ≤ u.ofLp 1) :
    ∃ x_min ∈ T, ∃ x_max ∈ T,
      (∀ x ∈ T, inner ℝ u x_min ≤ inner ℝ u x ∧ inner ℝ u x ≤ inner ℝ u x_max) ∧
      inner ℝ u x_max - inner ℝ u x_min = 1 := by
  have hsqrt3 : 0 < Real.sqrt 3 := by positivity
  by_cases h1 : u.ofLp 1 ≤ Real.sqrt 3 * u.ofLp 0
  · let α := 2 * u.ofLp 1 / Real.sqrt 3
    let β := u.ofLp 0 - u.ofLp 1 / Real.sqrt 3
    have hα : 0 ≤ α := by positivity
    have hβ : 0 ≤ β := by
      dsimp [β]
      rw [sub_nonneg, div_le_iff₀ hsqrt3]
      linarith
    have hu_eq : u = α • (v0 - v1) + β • (v2 - v1) := by
      apply plane_ext
      · simp only [add_ofLp, smul_ofLp, sub_ofLp, v0, v1, v2, pt_zero]
        dsimp [α, β]
        field_simp
        ring
      · simp only [add_ofLp, smul_ofLp, sub_ofLp, v0, v1, v2, pt_one]
        dsimp [α, β]
        field_simp
        ring
    have hcone := cone_minmax_of_equilateral (by rw [dist_comm]; exact dist_v0_v1)
      dist_v1_v2 dist_v0_v2 hu hα hβ hu_eq
    have hT_eq : T = Metric.closedBall v1 1 ∩ Metric.closedBall v0 1 ∩ Metric.closedBall v2 1 := by
      ext z; simp only [T, Set.mem_inter_iff]; tauto
    rw [← hT_eq] at hcone
    exact ⟨v1, hcone.1, v1 + u, hcone.2.1, hcone.2.2.1, hcone.2.2.2⟩
  · by_cases h2 : u.ofLp 1 ≤ -Real.sqrt 3 * u.ofLp 0
    · let α := 2 * u.ofLp 1 / Real.sqrt 3
      let β := -u.ofLp 0 - u.ofLp 1 / Real.sqrt 3
      have hα : 0 ≤ α := by positivity
      have hβ : 0 ≤ β := by
        dsimp [β]
        rw [sub_nonneg, div_le_iff₀ hsqrt3]
        linarith
      have hu_eq : u = α • (v0 - v2) + β • (v1 - v2) := by
        apply plane_ext
        · simp only [add_ofLp, smul_ofLp, sub_ofLp, v0, v1, v2, pt_zero]
          dsimp [α, β]
          field_simp
          ring
        · simp only [add_ofLp, smul_ofLp, sub_ofLp, v0, v1, v2, pt_one]
          dsimp [α, β]
          field_simp
          ring
      have hcone := cone_minmax_of_equilateral (by rw [dist_comm]; exact dist_v0_v2)
        (by rw [dist_comm]; exact dist_v1_v2) dist_v0_v1 hu hα hβ hu_eq
      have hT_eq : T = Metric.closedBall v2 1 ∩ Metric.closedBall v0 1 ∩ Metric.closedBall v1 1 := by
        ext z; simp only [T, Set.mem_inter_iff]; tauto
      rw [← hT_eq] at hcone
      exact ⟨v2, hcone.1, v2 + u, hcone.2.1, hcone.2.2.1, hcone.2.2.2⟩
    · push Not at h1 h2
      let w := -u
      have hw : ‖w‖ = 1 := by simp [w, hu]
      let α := u.ofLp 1 / Real.sqrt 3 + u.ofLp 0
      let β := u.ofLp 1 / Real.sqrt 3 - u.ofLp 0
      have hα : 0 ≤ α := by
        dsimp [α]
        have : -u.ofLp 0 ≤ u.ofLp 1 / Real.sqrt 3 := by
          rw [le_div_iff₀ hsqrt3]
          linarith
        linarith
      have hβ : 0 ≤ β := by
        dsimp [β]
        rw [sub_nonneg, le_div_iff₀ hsqrt3]
        linarith
      have hw_eq : w = α • (v1 - v0) + β • (v2 - v0) := by
        apply plane_ext
        · simp only [w, neg_ofLp, add_ofLp, smul_ofLp, sub_ofLp, v0, v1, v2, pt_zero]
          dsimp [α, β]
          ring
        · simp only [w, neg_ofLp, add_ofLp, smul_ofLp, sub_ofLp, v0, v1, v2, pt_one]
          dsimp [α, β]
          field_simp
          ring
      have hcone := cone_minmax_of_equilateral dist_v0_v1 dist_v0_v2 dist_v1_v2
        hw hα hβ hw_eq
      change _ ∧ _ ∧ (∀ x ∈ T, _) ∧ _ at hcone
      refine ⟨v0 + w, hcone.2.1, v0, hcone.1, ?_, ?_⟩
      · intro x hx
        have h := hcone.2.2.1 x hx
        simp only [w, inner_neg_left] at h
        constructor <;> linarith
      · have h := hcone.2.2.2
        simp only [w, inner_neg_left] at h
        linarith

lemma T_minmax {u : Plane} (hu : ‖u‖ = 1) :
    ∃ x_min ∈ T, ∃ x_max ∈ T,
      (∀ x ∈ T, inner ℝ u x_min ≤ inner ℝ u x ∧ inner ℝ u x ≤ inner ℝ u x_max) ∧
      inner ℝ u x_max - inner ℝ u x_min = 1 := by
  by_cases hy : 0 ≤ u.ofLp 1
  · exact T_minmax_nonneg_y hu hy
  · have hneg : ‖-u‖ = 1 := by simp [hu]
    have hnegy : 0 ≤ (-u).ofLp 1 := by simp; linarith
    obtain ⟨a, ha, b, hb, hbound, hdiff⟩ := T_minmax_nonneg_y hneg hnegy
    refine ⟨b, hb, a, ha, ?_, ?_⟩
    · intro x hx
      have h := hbound x hx
      simp only [inner_neg_left] at h
      exact ⟨by linarith, by linarith⟩
    · simp only [inner_neg_left] at hdiff
      linarith

lemma K_nonempty : K.Nonempty := by
  refine ⟨s • v0 + 0, Set.add_mem_add ⟨v0, v0_mem_T, rfl⟩ ?_⟩
  simp [r]

lemma K_isCompact : IsCompact K := by
  refine (T_isCompact.smul s).add (isCompact_closedBall 0 r)

lemma K_convex : Convex ℝ K :=
  (T_convex.smul s).add (convex_closedBall 0 r)

lemma K_width {u : Plane} (hu : ‖u‖ = 1) : width K u = 1 := by
  obtain ⟨x_min, hx_min, x_max, hx_max, hbound, hdiff⟩ := T_minmax hu
  have hmin_mem : s • x_min + (-r) • u ∈ K := by
    refine Set.add_mem_add ⟨x_min, hx_min, rfl⟩ ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by norm_num [r])]
  have hmax_mem : s • x_max + r • u ∈ K := by
    refine Set.add_mem_add ⟨x_max, hx_max, rfl⟩ ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hu, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num [r])]
  have hs_nonneg : 0 ≤ s := by norm_num [s]
  have hleast : IsLeast ((fun x => inner ℝ u x) '' K) (s * inner ℝ u x_min - r) := by
    refine ⟨⟨s • x_min + (-r) • u, hmin_mem, ?_⟩, ?_⟩
    · dsimp only
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
      ring
    · rintro _ ⟨z, ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      have hy_bound : -r ≤ inner ℝ u y := by
        have hcs : inner ℝ (-u) y ≤ ‖-u‖ * ‖y‖ := real_inner_le_norm (-u) y
        rw [norm_neg, hu, one_mul, inner_neg_left] at hcs
        linarith
      have hx_bound := (hbound x hx).1
      dsimp only
      rw [inner_add_right, inner_smul_right]
      nlinarith
  have hgreatest : IsGreatest ((fun x => inner ℝ u x) '' K) (s * inner ℝ u x_max + r) := by
    refine ⟨⟨s • x_max + r • u, hmax_mem, ?_⟩, ?_⟩
    · dsimp only
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
      ring
    · rintro _ ⟨z, ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      have hy_bound : inner ℝ u y ≤ r := by
        calc inner ℝ u y ≤ ‖u‖ * ‖y‖ := real_inner_le_norm u y
          _ ≤ 1 * r := by rw [hu]; exact mul_le_mul_of_nonneg_left hy zero_le_one
          _ = r := one_mul r
      have hx_bound := (hbound x hx).2
      dsimp only
      rw [inner_add_right, inner_smul_right]
      nlinarith
  unfold width
  rw [hgreatest.csSup_eq, hleast.csInf_eq]
  have hs : s = 7 / 8 := rfl
  have hr : r = 1 / 16 := rfl
  rw [hs, hr] at *
  linarith

lemma K_isConstantWidth : IsConstantWidth K :=
  ⟨K_nonempty, K_isCompact, K_convex, 1, one_pos, fun _ hu => K_width hu⟩

/-! ### Section 3: Double-lattice congruent packing -/

noncomputable def latVec (m n : ℤ) : Plane := pt (m : ℝ) ((n : ℝ) * dy)
noncomputable def shiftVec : Plane := pt (1 / 2) cy

lemma latVec_add (m1 n1 m2 n2 : ℤ) :
    latVec m1 n1 + latVec m2 n2 = latVec (m1 + m2) (n1 + n2) := by
  apply plane_ext
  · simp [latVec]
  · simp [latVec]; ring

lemma latVec_sub (m1 n1 m2 n2 : ℤ) :
    latVec m1 n1 - latVec m2 n2 = latVec (m1 - m2) (n1 - n2) := by
  apply plane_ext
  · simp [latVec]
  · simp [latVec]; ring

noncomputable def isoCopy (b : Bool) (m n : ℤ) : Plane ≃ᵢ Plane :=
  match b with
  | false => IsometryEquiv.addRight (latVec m n)
  | true => (IsometryEquiv.neg Plane).trans (IsometryEquiv.addRight (shiftVec + latVec m n))

lemma isoCopy_false (m n : ℤ) (x : Plane) :
    isoCopy false m n x = x + latVec m n := rfl

lemma isoCopy_true (m n : ℤ) (x : Plane) :
    isoCopy true m n x = -x + (shiftVec + latVec m n) := rfl

noncomputable def copy (b : Bool) (m n : ℤ) : Set Plane := isoCopy b m n '' K

noncomputable def packing : Set (Set Plane) :=
  Set.range (fun i : Bool × ℤ × ℤ => copy i.1 i.2.1 i.2.2)

lemma K_subset_closedBall_of_mem {v : Plane} (hT : ∀ x ∈ T, dist x v ≤ 1) :
    K ⊆ Metric.closedBall (s • v) rad := by
  rintro z ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h1 : s • x + y - s • v = s • (x - v) + y := by rw [smul_sub]; abel
  rw [h1]
  have hs0 : 0 ≤ s := by norm_num [s]
  calc ‖s • (x - v) + y‖ ≤ ‖s • (x - v)‖ + ‖y‖ := norm_add_le _ _
    _ = s * dist x v + ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hs0, dist_eq_norm]
    _ ≤ s * 1 + r := add_le_add (mul_le_mul_of_nonneg_left (hT x hx) hs0) hy
    _ = rad := by norm_num [s, r, rad]

lemma K_subset_closedBall_p0 : K ⊆ Metric.closedBall p0 rad :=
  K_subset_closedBall_of_mem (fun _ hx => hx.1.1)

lemma K_subset_closedBall_p1 : K ⊆ Metric.closedBall p1 rad :=
  K_subset_closedBall_of_mem (fun _ hx => hx.1.2)

lemma K_subset_closedBall_p2 : K ⊆ Metric.closedBall p2 rad :=
  K_subset_closedBall_of_mem (fun _ hx => hx.2)

lemma isoCopy_subset_closedBall (f : Plane ≃ᵢ Plane) {p : Plane}
    (hK : K ⊆ Metric.closedBall p rad) : f '' K ⊆ Metric.closedBall (f p) rad := by
  rintro _ ⟨z, hz, rfl⟩
  rw [Metric.mem_closedBall, f.dist_eq]
  exact hK hz

lemma disjoint_interior_of_subset_closedBall {A B : Set Plane} {p q : Plane}
    (hA : A ⊆ Metric.closedBall p rad) (hB : B ⊆ Metric.closedBall q rad)
    (hpq : (2 * rad) ^ 2 ≤ dist p q ^ 2) : Disjoint (interior A) (interior B) := by
  rw [Set.disjoint_left]
  intro z hzA hzB
  have hrad : rad ≠ 0 := by norm_num [rad]
  have hzA' : z ∈ Metric.ball p rad := by
    rw [← interior_closedBall p hrad]
    exact interior_mono hA hzA
  have hzB' : z ∈ Metric.ball q rad := by
    rw [← interior_closedBall q hrad]
    exact interior_mono hB hzB
  rw [Metric.mem_ball] at hzA' hzB'
  have htri : dist p q < 2 * rad := by
    calc dist p q ≤ dist p z + dist z q := dist_triangle p z q
      _ = dist z p + dist z q := by rw [dist_comm p z]
      _ < rad + rad := add_lt_add hzA' hzB'
      _ = 2 * rad := by ring
  have hsq : dist p q ^ 2 < (2 * rad) ^ 2 :=
    (sq_lt_sq₀ dist_nonneg (by norm_num [rad])).2 htri
  linarith

lemma disjoint_interior_same (m n : ℤ) (h : (m, n) ≠ (0, 0)) :
    Disjoint (interior K) (interior (copy false m n)) := by
  have hm_or : m ≤ -1 ∨ m = 0 ∨ 1 ≤ m := by omega
  rcases hm_or with hm | rfl | hm
  · refine disjoint_interior_of_subset_closedBall K_subset_closedBall_p2
      (isoCopy_subset_closedBall (isoCopy false m n) K_subset_closedBall_p1) ?_
    rw [dist_sq_eq]
    have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast hm
    have hx : (2 * rad) ^ 2 ≤ (p2.ofLp 0 - (isoCopy false m n p1).ofLp 0) ^ 2 := by
      simp only [isoCopy_false, add_ofLp, p2, p1, smul_ofLp, v2, v1, pt_zero, latVec, s, rad]
      nlinarith
    nlinarith [sq_nonneg (p2.ofLp 1 - (isoCopy false m n p1).ofLp 1)]
  · have hn_ne : n ≠ 0 := fun hn => h (Prod.ext rfl hn)
    have hn_or : n ≤ -1 ∨ 1 ≤ n := by omega
    have h3 := sqrt3_gt
    rcases hn_or with hn | hn
    · refine disjoint_interior_of_subset_closedBall K_subset_closedBall_p0
        (isoCopy_subset_closedBall (isoCopy false 0 n) K_subset_closedBall_p1) ?_
      rw [dist_sq_eq]
      have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast hn
      simp only [isoCopy_false, add_ofLp, p0, p1, smul_ofLp, v0, v1, pt_zero, pt_one, latVec,
        Int.cast_zero, s, dy, rad]
      nlinarith
    · refine disjoint_interior_of_subset_closedBall K_subset_closedBall_p1
        (isoCopy_subset_closedBall (isoCopy false 0 n) K_subset_closedBall_p0) ?_
      rw [dist_sq_eq]
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [isoCopy_false, add_ofLp, p0, p1, smul_ofLp, v0, v1, pt_zero, pt_one, latVec,
        Int.cast_zero, s, dy, rad]
      nlinarith
  · refine disjoint_interior_of_subset_closedBall K_subset_closedBall_p1
      (isoCopy_subset_closedBall (isoCopy false m n) K_subset_closedBall_p2) ?_
    rw [dist_sq_eq]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hx : (2 * rad) ^ 2 ≤ (p1.ofLp 0 - (isoCopy false m n p2).ofLp 0) ^ 2 := by
      simp only [isoCopy_false, add_ofLp, p1, p2, smul_ofLp, v1, v2, pt_zero, latVec, s, rad]
      nlinarith
    nlinarith [sq_nonneg (p1.ofLp 1 - (isoCopy false m n p2).ofLp 1)]

lemma disjoint_interior_opp (m n : ℤ) :
    Disjoint (interior K) (interior (copy true m n)) := by
  have hm_or : m ≤ -2 ∨ m = -1 ∨ m = 0 ∨ 1 ≤ m := by omega
  rcases hm_or with hm | rfl | rfl | hm
  · refine disjoint_interior_of_subset_closedBall K_subset_closedBall_p2
      (isoCopy_subset_closedBall (isoCopy true m n) K_subset_closedBall_p2) ?_
    rw [dist_sq_eq]
    have hm' : (m : ℝ) ≤ -2 := by exact_mod_cast hm
    have hx : (2 * rad) ^ 2 ≤ (p2.ofLp 0 - (isoCopy true m n p2).ofLp 0) ^ 2 := by
      simp only [isoCopy_true, add_ofLp, neg_ofLp, p2, smul_ofLp, v2, pt_zero, shiftVec, latVec,
        s, rad]
      nlinarith
    nlinarith [sq_nonneg (p2.ofLp 1 - (isoCopy true m n p2).ofLp 1)]
  · have hn_or : n ≤ 0 ∨ 1 ≤ n := by omega
    rcases hn_or with hn | hn
    · refine disjoint_interior_of_subset_closedBall K_subset_closedBall_p0
        (isoCopy_subset_closedBall (isoCopy true (-1) n) K_subset_closedBall_p0) ?_
      rw [dist_sq_eq]
      have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn
      have h3 := sqrt3_gt
      simp only [isoCopy_true, add_ofLp, neg_ofLp, p0, smul_ofLp, v0, pt_zero, pt_one, shiftVec,
        latVec, Int.cast_neg, Int.cast_one, s, cy, dy, rad]
      nlinarith
    · refine disjoint_interior_of_subset_closedBall K_subset_closedBall_p2
        (isoCopy_subset_closedBall (isoCopy true (-1) n) K_subset_closedBall_p2) ?_
      rw [dist_sq_eq]
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [isoCopy_true, add_ofLp, neg_ofLp, p2, smul_ofLp, v2, pt_zero, pt_one, shiftVec,
        latVec, Int.cast_neg, Int.cast_one, s, cy, dy, rad]
      nlinarith
  · have hn_or : n ≤ 0 ∨ 1 ≤ n := by omega
    rcases hn_or with hn | hn
    · refine disjoint_interior_of_subset_closedBall K_subset_closedBall_p0
        (isoCopy_subset_closedBall (isoCopy true 0 n) K_subset_closedBall_p0) ?_
      rw [dist_sq_eq]
      have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn
      have h3 := sqrt3_gt
      simp only [isoCopy_true, add_ofLp, neg_ofLp, p0, smul_ofLp, v0, pt_zero, pt_one, shiftVec,
        latVec, Int.cast_zero, s, cy, dy, rad]
      nlinarith
    · refine disjoint_interior_of_subset_closedBall K_subset_closedBall_p1
        (isoCopy_subset_closedBall (isoCopy true 0 n) K_subset_closedBall_p1) ?_
      rw [dist_sq_eq]
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [isoCopy_true, add_ofLp, neg_ofLp, p1, smul_ofLp, v1, pt_zero, pt_one, shiftVec,
        latVec, Int.cast_zero, s, cy, dy, rad]
      nlinarith
  · refine disjoint_interior_of_subset_closedBall K_subset_closedBall_p1
      (isoCopy_subset_closedBall (isoCopy true m n) K_subset_closedBall_p1) ?_
    rw [dist_sq_eq]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hx : (2 * rad) ^ 2 ≤ (p1.ofLp 0 - (isoCopy true m n p1).ofLp 0) ^ 2 := by
      simp only [isoCopy_true, add_ofLp, neg_ofLp, p1, smul_ofLp, v1, pt_zero, shiftVec, latVec,
        s, rad]
      nlinarith
    nlinarith [sq_nonneg (p1.ofLp 1 - (isoCopy true m n p1).ofLp 1)]

lemma disjoint_interior_of_isometry_image {A B : Set Plane} (f : Plane ≃ᵢ Plane)
    (h : Disjoint (interior (f '' A)) (interior (f '' B))) :
    Disjoint (interior A) (interior B) := by
  have h1 : interior (f '' A) = f '' interior A := (f.toHomeomorph.image_interior A).symm
  have h2 : interior (f '' B) = f '' interior B := (f.toHomeomorph.image_interior B).symm
  rw [h1, h2, Set.disjoint_image_iff f.injective] at h
  exact h

lemma symm_image_copy (b : Bool) (m n : ℤ) :
    (isoCopy b m n).symm '' copy b m n = K := by
  rw [copy, Set.image_image]
  simp

lemma copy_pairwise_disjoint_interior {b1 b2 : Bool} {m1 n1 m2 n2 : ℤ}
    (hne : (b1, m1, n1) ≠ (b2, m2, n2)) :
    Disjoint (interior (copy b1 m1 n1)) (interior (copy b2 m2 n2)) := by
  cases b1 <;> cases b2
  · refine disjoint_interior_of_isometry_image (isoCopy false m1 n1).symm ?_
    have h1 := symm_image_copy false m1 n1
    have hcomp : ∀ x : Plane,
        (isoCopy false m1 n1).symm (isoCopy false m2 n2 x) =
          isoCopy false (m2 - m1) (n2 - n1) x := by
      intro x
      rw [(isoCopy false m1 n1).symm_apply_eq]
      simp only [isoCopy_false]
      rw [add_assoc, latVec_add]
      have hm : m2 = (m2 - m1) + m1 := by omega
      have hn : n2 = (n2 - n1) + n1 := by omega
      rw [← hm, ← hn]
    have h2 : (isoCopy false m1 n1).symm '' copy false m2 n2 = copy false (m2 - m1) (n2 - n1) := by
      rw [copy, copy, Set.image_image]
      congr 1; funext x; exact hcomp x
    rw [h1, h2]
    refine disjoint_interior_same (m2 - m1) (n2 - n1) ?_
    intro hpair
    apply hne
    have hm : m1 = m2 := by have := congrArg Prod.fst hpair; dsimp at this; omega
    have hn : n1 = n2 := by have := congrArg Prod.snd hpair; dsimp at this; omega
    simp [hm, hn]
  · refine disjoint_interior_of_isometry_image (isoCopy false m1 n1).symm ?_
    have h1 := symm_image_copy false m1 n1
    have hcomp : ∀ x : Plane,
        (isoCopy false m1 n1).symm (isoCopy true m2 n2 x) =
          isoCopy true (m2 - m1) (n2 - n1) x := by
      intro x
      rw [(isoCopy false m1 n1).symm_apply_eq]
      simp only [isoCopy_true, isoCopy_false]
      rw [add_assoc, add_assoc, latVec_add]
      have hm : m2 = (m2 - m1) + m1 := by omega
      have hn : n2 = (n2 - n1) + n1 := by omega
      rw [← hm, ← hn]
    have h2 : (isoCopy false m1 n1).symm '' copy true m2 n2 = copy true (m2 - m1) (n2 - n1) := by
      rw [copy, copy, Set.image_image]
      congr 1; funext x; exact hcomp x
    rw [h1, h2]
    exact disjoint_interior_opp (m2 - m1) (n2 - n1)
  · refine (disjoint_interior_of_isometry_image (isoCopy false m2 n2).symm ?_).symm
    have h1 := symm_image_copy false m2 n2
    have hcomp : ∀ x : Plane,
        (isoCopy false m2 n2).symm (isoCopy true m1 n1 x) =
          isoCopy true (m1 - m2) (n1 - n2) x := by
      intro x
      rw [(isoCopy false m2 n2).symm_apply_eq]
      simp only [isoCopy_true, isoCopy_false]
      rw [add_assoc, add_assoc, latVec_add]
      have hm : m1 = (m1 - m2) + m2 := by omega
      have hn : n1 = (n1 - n2) + n2 := by omega
      rw [← hm, ← hn]
    have h2 : (isoCopy false m2 n2).symm '' copy true m1 n1 = copy true (m1 - m2) (n1 - n2) := by
      rw [copy, copy, Set.image_image]
      congr 1; funext x; exact hcomp x
    rw [h1, h2]
    exact disjoint_interior_opp (m1 - m2) (n1 - n2)
  · refine disjoint_interior_of_isometry_image (isoCopy true m1 n1).symm ?_
    have h1 := symm_image_copy true m1 n1
    have hcomp : ∀ x : Plane,
        (isoCopy true m1 n1).symm (isoCopy true m2 n2 x) =
          isoCopy false (m1 - m2) (n1 - n2) x := by
      intro x
      rw [(isoCopy true m1 n1).symm_apply_eq]
      simp only [isoCopy_true, isoCopy_false]
      have hlat : latVec (m1 - m2) (n1 - n2) + latVec m2 n2 = latVec m1 n1 := by
        rw [latVec_add]
        have hm : (m1 - m2) + m2 = m1 := by omega
        have hn : (n1 - n2) + n2 = n1 := by omega
        rw [hm, hn]
      calc -x + (shiftVec + latVec m2 n2)
          = -(x + latVec (m1 - m2) (n1 - n2)) + (shiftVec + (latVec (m1 - m2) (n1 - n2) + latVec m2 n2)) := by abel
        _ = -(x + latVec (m1 - m2) (n1 - n2)) + (shiftVec + latVec m1 n1) := by rw [hlat]
    have h2 : (isoCopy true m1 n1).symm '' copy true m2 n2 = copy false (m1 - m2) (n1 - n2) := by
      rw [copy, copy, Set.image_image]
      congr 1; funext x; exact hcomp x
    rw [h1, h2]
    refine disjoint_interior_same (m1 - m2) (n1 - n2) ?_
    intro hpair
    apply hne
    have hm : m1 = m2 := by have := congrArg Prod.fst hpair; dsimp at this; omega
    have hn : n1 = n2 := by have := congrArg Prod.snd hpair; dsimp at this; omega
    simp [hm, hn]

lemma packing_isCongruent : IsCongruentPacking K packing := by
  refine ⟨?_, ?_⟩
  · rintro A ⟨⟨b, m, n⟩, rfl⟩
    exact ⟨isoCopy b m n, (isoCopy b m n).isometry, rfl⟩
  · rintro A ⟨⟨b1, m1, n1⟩, rfl⟩ B ⟨⟨b2, m2, n2⟩, rfl⟩ hAB
    have hne : (b1, m1, n1) ≠ (b2, m2, n2) := fun heq => hAB (by rw [heq])
    exact copy_pairwise_disjoint_interior hne

/-! ### Section 4: Lower bound on `volume (interior K)` -/

lemma volume_ball_plane (x : Plane) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (Metric.ball x ρ) = ENNReal.ofReal (Real.pi * ρ ^ 2) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hgamma : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by norm_num [Real.Gamma_two]
  rw [hgamma, div_one, Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_pow hρ,
    ← ENNReal.ofReal_mul (pow_nonneg hρ 2)]
  ring_nf

lemma volume_box_Ioo (a b c d : ℝ) (hab : a ≤ b) (_hcd : c ≤ d) :
    volume { z : Plane | a < z.ofLp 0 ∧ z.ofLp 0 < b ∧ c < z.ofLp 1 ∧ z.ofLp 1 < d } =
      ENNReal.ofReal ((b - a) * (d - c)) := by
  let S : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Ioo a b, Set.Ioo c d]
  have hset :
      { z : Plane | a < z.ofLp 0 ∧ z.ofLp 0 < b ∧ c < z.ofLp 1 ∧ z.ofLp 1 < d } =
        WithLp.ofLp ⁻¹' S := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ioo, S]
    tauto
  have hmeas : MeasurableSet S := by
    refine MeasurableSet.univ_pi (fun i => ?_)
    fin_cases i
    · exact measurableSet_Ioo
    · exact measurableSet_Ioo
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hmeas.nullMeasurableSet,
    volume_pi, Measure.pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Ioo]
  rw [ENNReal.ofReal_mul (sub_nonneg.2 hab)]

lemma volume_box_Ico (a b c d : ℝ) (hab : a ≤ b) (_hcd : c ≤ d) :
    volume { z : Plane | a ≤ z.ofLp 0 ∧ z.ofLp 0 < b ∧ c ≤ z.ofLp 1 ∧ z.ofLp 1 < d } =
      ENNReal.ofReal ((b - a) * (d - c)) := by
  let S : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Ico a b, Set.Ico c d]
  have hset :
      { z : Plane | a ≤ z.ofLp 0 ∧ z.ofLp 0 < b ∧ c ≤ z.ofLp 1 ∧ z.ofLp 1 < d } =
        WithLp.ofLp ⁻¹' S := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ico, S]
    tauto
  have hmeas : MeasurableSet S := by
    refine MeasurableSet.univ_pi (fun i => ?_)
    fin_cases i
    · exact measurableSet_Ico
    · exact measurableSet_Ico
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hmeas.nullMeasurableSet,
    volume_pi, Measure.pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Ico]
  rw [ENNReal.ofReal_mul (sub_nonneg.2 hab)]

noncomputable def rot60LM : Plane →ₗ[ℝ] Plane where
  toFun z := pt (z.ofLp 0 / 2 - Real.sqrt 3 / 2 * z.ofLp 1)
    (Real.sqrt 3 / 2 * z.ofLp 0 + z.ofLp 1 / 2)
  map_add' x y := by apply plane_ext <;> simp <;> ring
  map_smul' c x := by apply plane_ext <;> simp <;> ring

noncomputable def rot60InvLM : Plane →ₗ[ℝ] Plane where
  toFun z := pt (z.ofLp 0 / 2 + Real.sqrt 3 / 2 * z.ofLp 1)
    (-Real.sqrt 3 / 2 * z.ofLp 0 + z.ofLp 1 / 2)
  map_add' x y := by apply plane_ext <;> simp <;> ring
  map_smul' c x := by apply plane_ext <;> simp <;> ring

noncomputable def rot60 : Plane ≃ₗᵢ[ℝ] Plane where
  toLinearEquiv :=
    { toLinearMap := rot60LM
      invFun := rot60InvLM
      left_inv := fun z => by
        have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        apply plane_ext
        · dsimp [rot60LM, rot60InvLM]
          calc (z.ofLp 0 / 2 - Real.sqrt 3 / 2 * z.ofLp 1) / 2 +
              Real.sqrt 3 / 2 * (Real.sqrt 3 / 2 * z.ofLp 0 + z.ofLp 1 / 2)
              = z.ofLp 0 / 4 + (Real.sqrt 3 * Real.sqrt 3) / 4 * z.ofLp 0 := by ring
            _ = z.ofLp 0 := by rw [hsq3]; ring
        · dsimp [rot60LM, rot60InvLM]
          calc -Real.sqrt 3 / 2 * (z.ofLp 0 / 2 - Real.sqrt 3 / 2 * z.ofLp 1) +
              (Real.sqrt 3 / 2 * z.ofLp 0 + z.ofLp 1 / 2) / 2
              = z.ofLp 1 / 4 + (Real.sqrt 3 * Real.sqrt 3) / 4 * z.ofLp 1 := by ring
            _ = z.ofLp 1 := by rw [hsq3]; ring
      right_inv := fun z => by
        have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        apply plane_ext
        · dsimp [rot60LM, rot60InvLM]
          calc (z.ofLp 0 / 2 + Real.sqrt 3 / 2 * z.ofLp 1) / 2 -
              Real.sqrt 3 / 2 * (-Real.sqrt 3 / 2 * z.ofLp 0 + z.ofLp 1 / 2)
              = z.ofLp 0 / 4 + (Real.sqrt 3 * Real.sqrt 3) / 4 * z.ofLp 0 := by ring
            _ = z.ofLp 0 := by rw [hsq3]; ring
        · dsimp [rot60LM, rot60InvLM]
          calc Real.sqrt 3 / 2 * (z.ofLp 0 / 2 + Real.sqrt 3 / 2 * z.ofLp 1) +
              (-Real.sqrt 3 / 2 * z.ofLp 0 + z.ofLp 1 / 2) / 2
              = z.ofLp 1 / 4 + (Real.sqrt 3 * Real.sqrt 3) / 4 * z.ofLp 1 := by ring
            _ = z.ofLp 1 := by rw [hsq3]; ring }
  norm_map' z := by
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
    dsimp [rot60LM]
    calc (z.ofLp 0 / 2 - Real.sqrt 3 / 2 * z.ofLp 1) ^ 2 +
        (Real.sqrt 3 / 2 * z.ofLp 0 + z.ofLp 1 / 2) ^ 2
        = (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2) / 4 +
          (Real.sqrt 3 * Real.sqrt 3) / 4 * (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2) := by ring
      _ = z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 := by rw [hsq3]; ring

@[simp] lemma rot60_zero (z : Plane) :
    (rot60 z).ofLp 0 = z.ofLp 0 / 2 - Real.sqrt 3 / 2 * z.ofLp 1 := rfl
@[simp] lemma rot60_one (z : Plane) :
    (rot60 z).ofLp 1 = Real.sqrt 3 / 2 * z.ofLp 0 + z.ofLp 1 / 2 := rfl
@[simp] lemma rot60_symm_zero (z : Plane) :
    (rot60.symm z).ofLp 0 = z.ofLp 0 / 2 + Real.sqrt 3 / 2 * z.ofLp 1 := rfl
@[simp] lemma rot60_symm_one (z : Plane) :
    (rot60.symm z).ofLp 1 = -Real.sqrt 3 / 2 * z.ofLp 0 + z.ofLp 1 / 2 := rfl

noncomputable def reflectYLM : Plane →ₗ[ℝ] Plane where
  toFun z := pt (z.ofLp 0) (-z.ofLp 1)
  map_add' x y := by apply plane_ext <;> (simp; try ring)
  map_smul' c x := by apply plane_ext <;> (simp; try ring)

noncomputable def reflectY : Plane ≃ₗᵢ[ℝ] Plane where
  toLinearEquiv :=
    { toLinearMap := reflectYLM
      invFun := reflectYLM
      left_inv := fun z => by apply plane_ext <;> simp [reflectYLM]
      right_inv := fun z => by apply plane_ext <;> simp [reflectYLM] }
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
    simp [reflectYLM]

@[simp] lemma reflectY_zero (z : Plane) : (reflectY z).ofLp 0 = z.ofLp 0 := rfl
@[simp] lemma reflectY_one (z : Plane) : (reflectY z).ofLp 1 = -z.ofLp 1 := rfl

lemma isOpen_linearIso_image (e : Plane ≃ₗᵢ[ℝ] Plane) {A : Set Plane} (hA : IsOpen A) :
    IsOpen (e '' A) :=
  e.toHomeomorph.isOpen_image.2 hA

lemma isOpen_addRight_image (p : Plane) {A : Set Plane} (hA : IsOpen A) :
    IsOpen ((fun x : Plane => x + p) '' A) :=
  (Homeomorph.addRight p).isOpen_image.2 hA

lemma volume_linearIso_image (e : Plane ≃ₗᵢ[ℝ] Plane) {A : Set Plane} (hA : MeasurableSet A) :
    volume (e '' A) = volume A := by
  have himg : e '' A = e.symm ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
  rw [himg]
  exact e.symm.measurePreserving.measure_preimage hA.nullMeasurableSet

lemma volume_add_right_image (p : Plane) {A : Set Plane} (hA : MeasurableSet A) :
    volume ((fun x : Plane => x + p) '' A) = volume A := by
  have himg : (fun x : Plane => x + p) '' A = (fun x : Plane => x + (-p)) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨x + (-p), hx, by abel⟩
  rw [himg]
  exact (measurePreserving_add_right volume (-p)).measure_preimage hA.nullMeasurableSet

noncomputable def sec0 (ρ : ℝ) : Set Plane :=
  { z : Plane | ‖z‖ < ρ ∧ 0 < z.ofLp 1 ∧ z.ofLp 1 < Real.sqrt 3 * z.ofLp 0 }

lemma sec0_isOpen (ρ : ℝ) : IsOpen (sec0 ρ) := by
  have h1 : IsOpen { z : Plane | ‖z‖ < ρ } := by
    simpa [Metric.ball, dist_zero_right] using (Metric.isOpen_ball : IsOpen (Metric.ball (0 : Plane) ρ))
  have hc0 : Continuous (fun z : Plane => z.ofLp 0) := (PiLp.continuous_apply 2 (fun _ => ℝ) 0)
  have hc1 : Continuous (fun z : Plane => z.ofLp 1) := (PiLp.continuous_apply 2 (fun _ => ℝ) 1)
  have h2 : IsOpen { z : Plane | 0 < z.ofLp 1 } := isOpen_lt continuous_const hc1
  have h3 : IsOpen { z : Plane | z.ofLp 1 < Real.sqrt 3 * z.ofLp 0 } :=
    isOpen_lt hc1 (continuous_const.mul hc0)
  rw [show sec0 ρ = { z : Plane | ‖z‖ < ρ } ∩ ({ z : Plane | 0 < z.ofLp 1 } ∩
      { z : Plane | z.ofLp 1 < Real.sqrt 3 * z.ofLp 0 }) by ext z; simp [sec0]]
  exact h1.inter (h2.inter h3)

lemma volume_line_zero {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    volume { z : Plane | a * z.ofLp 0 + b * z.ofLp 1 = 0 } = 0 := by
  let M : Submodule ℝ Plane :=
    { carrier := { z : Plane | a * z.ofLp 0 + b * z.ofLp 1 = 0 }
      add_mem' := fun hx hy => by simp only [Set.mem_ofPred_eq, add_ofLp] at *; linarith
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, smul_ofLp] at hx ⊢
        have hfac : a * (c * x.ofLp 0) + b * (c * x.ofLp 1) = c * (a * x.ofLp 0 + b * x.ofLp 1) := by ring
        rw [hfac, hx, mul_zero] }
  have hne : M ≠ ⊤ := by
    intro htop
    rcases hab with ha | hb
    · have hmem : pt 1 0 ∈ M := htop ▸ Submodule.mem_top
      simp [M] at hmem
      exact ha hmem
    · have hmem : pt 0 1 ∈ M := htop ▸ Submodule.mem_top
      simp [M] at hmem
      exact hb hmem
  exact Measure.addHaar_submodule volume M hne

lemma volume_sec0_ge {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ENNReal.ofReal (Real.pi * ρ ^ 2 / 6) ≤ volume (sec0 ρ) := by
  let S0 := sec0 ρ
  let S1 := rot60 '' S0
  let S2 := rot60 '' S1
  let S3 := (LinearIsometryEquiv.neg ℝ) '' S0
  let S4 := (LinearIsometryEquiv.neg ℝ) '' S1
  let S5 := (LinearIsometryEquiv.neg ℝ) '' S2
  let L0 : Set Plane := { z | 0 * z.ofLp 0 + 1 * z.ofLp 1 = 0 }
  let L1 : Set Plane := { z | Real.sqrt 3 * z.ofLp 0 + (-1) * z.ofLp 1 = 0 }
  let L2 : Set Plane := { z | (-Real.sqrt 3) * z.ofLp 0 + (-1) * z.ofLp 1 = 0 }
  have hS0_m : MeasurableSet S0 := (sec0_isOpen ρ).measurableSet
  have hS1_m : MeasurableSet S1 := rot60.toHomeomorph.isOpen_image.2 (sec0_isOpen ρ) |>.measurableSet
  have hS2_m : MeasurableSet S2 :=
    (rot60.toHomeomorph.isOpen_image.2 (rot60.toHomeomorph.isOpen_image.2 (sec0_isOpen ρ))).measurableSet
  have hvol1 : volume S1 = volume S0 := volume_linearIso_image rot60 hS0_m
  have hvol2 : volume S2 = volume S0 := (volume_linearIso_image rot60 hS1_m).trans hvol1
  have hvol3 : volume S3 = volume S0 := volume_linearIso_image (LinearIsometryEquiv.neg ℝ) hS0_m
  have hvol4 : volume S4 = volume S0 :=
    (volume_linearIso_image (LinearIsometryEquiv.neg ℝ) hS1_m).trans hvol1
  have hvol5 : volume S5 = volume S0 :=
    (volume_linearIso_image (LinearIsometryEquiv.neg ℝ) hS2_m).trans hvol2
  have hL0 : volume L0 = 0 := volume_line_zero (Or.inr one_ne_zero)
  have hL1 : volume L1 = 0 := volume_line_zero (Or.inr (by norm_num))
  have hL2 : volume L2 = 0 := volume_line_zero (Or.inr (by norm_num))
  have hcov : Metric.ball (0 : Plane) ρ ⊆ S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ L0 ∪ L1 ∪ L2 := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    by_cases h0 : w.ofLp 1 = 0
    · exact Or.inl (Or.inl (Or.inr (by simp [L0, h0])))
    by_cases h1 : w.ofLp 1 = Real.sqrt 3 * w.ofLp 0
    · exact Or.inl (Or.inr (by simp [L1, h1]))
    by_cases h2 : w.ofLp 1 = -Real.sqrt 3 * w.ofLp 0
    · exact Or.inr (by simp [L2, h2])
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hr1 : Real.sqrt 3 * w.ofLp 0 < w.ofLp 1 ∨ w.ofLp 1 < Real.sqrt 3 * w.ofLp 0 :=
      lt_or_gt_of_ne (Ne.symm h1)
    have hr2 : -Real.sqrt 3 * w.ofLp 0 < w.ofLp 1 ∨ w.ofLp 1 < -Real.sqrt 3 * w.ofLp 0 :=
      lt_or_gt_of_ne (Ne.symm h2)
    have hr0 : 0 < w.ofLp 1 ∨ w.ofLp 1 < 0 := lt_or_gt_of_ne (Ne.symm h0)
    have hmem_S1 : ∀ z : Plane, ‖z‖ < ρ → Real.sqrt 3 * z.ofLp 0 < z.ofLp 1 →
        -Real.sqrt 3 * z.ofLp 0 < z.ofLp 1 → z ∈ S1 := by
      intro z hz ha hb
      refine ⟨rot60.symm z, ⟨?_, ?_, ?_⟩, rot60.apply_symm_apply z⟩
      · simpa using hz
      · simp only [rot60_symm_one]; linarith
      · simp only [rot60_symm_zero, rot60_symm_one]
        nlinarith [hsq3]
    have hmem_S2 : ∀ z : Plane, ‖z‖ < ρ → 0 < z.ofLp 1 → z.ofLp 1 < -Real.sqrt 3 * z.ofLp 0 →
        z ∈ S2 := by
      intro z hz ha hb
      refine ⟨rot60.symm z, hmem_S1 (rot60.symm z) (by simpa using hz) ?_ ?_, rot60.apply_symm_apply z⟩
      · simp only [rot60_symm_zero, rot60_symm_one]
        nlinarith [hsq3]
      · simp only [rot60_symm_zero, rot60_symm_one]
        nlinarith [hsq3]
    rcases hr0 with hy_pos | hy_neg
    · rcases hr1 with ha1 | hb1
      · rcases hr2 with ha2 | hb2
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hmem_S1 w hw ha1 ha2))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hmem_S2 w hw hy_pos hb2)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hw, hy_pos, hb1⟩)))))))
    · have hnw : ‖-w‖ < ρ := by simpa using hw
      rcases hr1 with ha1 | hb1
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨-w, ⟨hnw, by simp; linarith, by simp; linarith⟩, by simp⟩)))))
      · rcases hr2 with ha2 | hb2
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨-w, hmem_S2 (-w) hnw (by simp; linarith) (by simp; linarith), by simp⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨-w, hmem_S1 (-w) hnw (by simp; linarith) (by simp; linarith), by simp⟩))))
  have hle : volume (Metric.ball (0 : Plane) ρ) ≤ 6 * volume S0 := by
    have hsum_le :
        volume (S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ L0 ∪ L1 ∪ L2) ≤
          volume S0 + volume S1 + volume S2 + volume S3 + volume S4 + volume S5 +
            volume L0 + volume L1 + volume L2 := by
      calc volume (S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ L0 ∪ L1 ∪ L2)
          ≤ volume (S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ L0 ∪ L1) + volume L2 := measure_union_le _ _
        _ ≤ (volume (S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ L0) + volume L1) + volume L2 :=
            add_le_add (measure_union_le _ _) le_rfl
        _ ≤ ((volume (S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) + volume L0) + volume L1) + volume L2 :=
            add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
        _ ≤ (((volume (S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4) + volume S5) + volume L0) + volume L1) + volume L2 :=
            add_le_add (add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl) le_rfl
        _ ≤ ((((volume (S0 ∪ S1 ∪ S2 ∪ S3) + volume S4) + volume S5) + volume L0) + volume L1) + volume L2 :=
            add_le_add (add_le_add (add_le_add (add_le_add
              (measure_union_le _ _) le_rfl) le_rfl) le_rfl) le_rfl
        _ ≤ (((((volume (S0 ∪ S1 ∪ S2) + volume S3) + volume S4) + volume S5) +
              volume L0) + volume L1) + volume L2 :=
            add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
              (measure_union_le _ _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl
        _ ≤ ((((((volume (S0 ∪ S1) + volume S2) + volume S3) + volume S4) + volume S5) +
              volume L0) + volume L1) + volume L2 :=
            add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
              (measure_union_le _ _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl
        _ ≤ (((((((volume S0 + volume S1) + volume S2) + volume S3) + volume S4) + volume S5) +
              volume L0) + volume L1) + volume L2 :=
            add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
              (measure_union_le _ _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl
    calc volume (Metric.ball (0 : Plane) ρ)
        ≤ volume (S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ L0 ∪ L1 ∪ L2) := measure_mono hcov
      _ ≤ volume S0 + volume S1 + volume S2 + volume S3 + volume S4 + volume S5 +
          volume L0 + volume L1 + volume L2 := hsum_le
      _ = 6 * volume S0 := by
        rw [hvol1, hvol2, hvol3, hvol4, hvol5, hL0, hL1, hL2]
        ring
  rw [volume_ball_plane 0 hρ] at hle
  have hdiv : ENNReal.ofReal (Real.pi * ρ ^ 2) / 6 ≤ volume S0 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    simpa [mul_comm] using hle
  refine le_trans ?_ hdiv
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num [div_eq_mul_inv]

noncomputable def h0 (z : Plane) : ℝ := z.ofLp 1
noncomputable def h1 (z : Plane) : ℝ := Real.sqrt 3 * s / 2 - (Real.sqrt 3 * z.ofLp 0 + z.ofLp 1)
noncomputable def h2 (z : Plane) : ℝ := Real.sqrt 3 * s / 2 - (-Real.sqrt 3 * z.ofLp 0 + z.ofLp 1)

lemma h0_h1_h2_sum (z : Plane) : 2 * h0 z + h1 z + h2 z = Real.sqrt 3 * s := by
  simp only [h0, h1, h2]
  ring

lemma cont_h0 : Continuous h0 := PiLp.continuous_apply 2 (fun _ => ℝ) 1
lemma cont_h1 : Continuous h1 :=
  continuous_const.sub ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ => ℝ) 0)).add cont_h0)
lemma cont_h2 : Continuous h2 :=
  continuous_const.sub ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ => ℝ) 0)).add cont_h0)

noncomputable def Delta : Set Plane := { z : Plane | 0 < h0 z ∧ 0 < h1 z ∧ 0 < h2 z }

lemma Delta_isOpen : IsOpen Delta :=
  (isOpen_lt continuous_const cont_h0).inter
    ((isOpen_lt continuous_const cont_h1).inter (isOpen_lt continuous_const cont_h2))

lemma volume_Delta_le : volume Delta ≤ ENNReal.ofReal (s ^ 2 * Real.sqrt 3 / 4) := by
  let Rect : Set Plane :=
    { z : Plane | -s / 2 < z.ofLp 0 ∧ z.ofLp 0 < s / 2 ∧ 0 < z.ofLp 1 ∧ z.ofLp 1 < Real.sqrt 3 * s / 2 }
  let Dpos : Set Plane := { z ∈ Delta | 0 < z.ofLp 0 }
  let Dneg : Set Plane := { z ∈ Delta | z.ofLp 0 < 0 }
  let Lx : Set Plane := { z : Plane | 1 * z.ofLp 0 + 0 * z.ofLp 1 = 0 }
  let tL : Plane := pt (-s / 2) (Real.sqrt 3 * s / 2)
  let tR : Plane := pt (s / 2) (Real.sqrt 3 * s / 2)
  let fL : Plane → Plane := fun z => reflectY z + tL
  let fR : Plane → Plane := fun z => reflectY z + tR
  let DL : Set Plane := fL '' Dpos
  let DR : Set Plane := fR '' Dneg
  have hDpos_open : IsOpen Dpos :=
    Delta_isOpen.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ => ℝ) 0))
  have hDneg_open : IsOpen Dneg :=
    Delta_isOpen.inter (isOpen_lt (PiLp.continuous_apply 2 (fun _ => ℝ) 0) continuous_const)
  have hDpos_sub : Dpos ⊆ Rect := by
    intro z ⟨⟨hz0, hz1, hz2⟩, hxp⟩
    simp only [h0, h1, h2] at hz0 hz1 hz2
    have hsqrt3 : 0 < Real.sqrt 3 := by positivity
    refine ⟨by linarith [show 0 < s by norm_num [s]], ?_, hz0, ?_⟩
    · nlinarith
    · nlinarith
  have hDneg_sub : Dneg ⊆ Rect := by
    intro z ⟨⟨hz0, hz1, hz2⟩, hxn⟩
    simp only [h0, h1, h2] at hz0 hz1 hz2
    have hsqrt3 : 0 < Real.sqrt 3 := by positivity
    refine ⟨?_, by linarith [show 0 < s by norm_num [s]], hz0, ?_⟩
    · nlinarith
    · nlinarith
  have hDL_sub : DL ⊆ Rect := by
    rintro _ ⟨z, ⟨⟨hz0, hz1, hz2⟩, hxp⟩, rfl⟩
    simp only [h0, h1, h2] at hz0 hz1 hz2
    have hsqrt3 : 0 < Real.sqrt 3 := by positivity
    have hs : 0 < s := by norm_num [s]
    simp only [fL, add_ofLp, reflectY_zero, reflectY_one, tL, pt_zero, pt_one, Rect, Set.mem_ofPred_eq]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by linarith⟩
  have hDR_sub : DR ⊆ Rect := by
    rintro _ ⟨z, ⟨⟨hz0, hz1, hz2⟩, hxn⟩, rfl⟩
    simp only [h0, h1, h2] at hz0 hz1 hz2
    have hsqrt3 : 0 < Real.sqrt 3 := by positivity
    have hs : 0 < s := by norm_num [s]
    simp only [fR, add_ofLp, reflectY_zero, reflectY_one, tR, pt_zero, pt_one, Rect, Set.mem_ofPred_eq]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by linarith⟩
  have hDL_prop : ∀ w ∈ DL, Real.sqrt 3 * s / 2 < -Real.sqrt 3 * w.ofLp 0 + w.ofLp 1 ∧ w.ofLp 0 < 0 := by
    rintro _ ⟨z, ⟨⟨hz0, hz1, hz2⟩, hxp⟩, rfl⟩
    simp only [h0, h1, h2] at hz0 hz1 hz2
    have hsqrt3 : 0 < Real.sqrt 3 := by positivity
    simp only [fL, add_ofLp, reflectY_zero, reflectY_one, tL, pt_zero, pt_one]
    constructor <;> nlinarith
  have hDR_prop : ∀ w ∈ DR, Real.sqrt 3 * s / 2 < Real.sqrt 3 * w.ofLp 0 + w.ofLp 1 ∧ 0 < w.ofLp 0 := by
    rintro _ ⟨z, ⟨⟨hz0, hz1, hz2⟩, hxn⟩, rfl⟩
    simp only [h0, h1, h2] at hz0 hz1 hz2
    have hsqrt3 : 0 < Real.sqrt 3 := by positivity
    simp only [fR, add_ofLp, reflectY_zero, reflectY_one, tR, pt_zero, pt_one]
    constructor <;> nlinarith
  have hdisj_pn : Disjoint Dpos Dneg :=
    Set.disjoint_left.2 (fun z ha hb => by linarith [ha.2, hb.2])
  have hdisj_pL : Disjoint Dpos DL :=
    Set.disjoint_left.2 (fun z ha hb => by linarith [ha.2, (hDL_prop z hb).2])
  have hdisj_nR : Disjoint Dneg DR :=
    Set.disjoint_left.2 (fun z ha hb => by linarith [ha.2, (hDR_prop z hb).2])
  have hdisj_pR : Disjoint Dpos DR :=
    Set.disjoint_left.2 (fun z ha hb => by
      have hz1 := ha.1.2.1; simp only [h1] at hz1; linarith [(hDR_prop z hb).1])
  have hdisj_nL : Disjoint Dneg DL :=
    Set.disjoint_left.2 (fun z ha hb => by
      have hz2 := ha.1.2.2; simp only [h2] at hz2; linarith [(hDL_prop z hb).1])
  have hdisj_LR : Disjoint DL DR :=
    Set.disjoint_left.2 (fun z ha hb => by linarith [(hDL_prop z ha).2, (hDR_prop z hb).2])
  have hDL_eq : DL = (fun x => x + tL) '' (reflectY '' Dpos) := by
    ext w; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨reflectY x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  have hDR_eq : DR = (fun x => x + tR) '' (reflectY '' Dneg) := by
    ext w; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨reflectY x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  have hDL_vol : volume DL = volume Dpos := by
    rw [hDL_eq, volume_add_right_image tL (isOpen_linearIso_image reflectY hDpos_open).measurableSet,
      volume_linearIso_image reflectY hDpos_open.measurableSet]
  have hDR_vol : volume DR = volume Dneg := by
    rw [hDR_eq, volume_add_right_image tR (isOpen_linearIso_image reflectY hDneg_open).measurableSet,
      volume_linearIso_image reflectY hDneg_open.measurableSet]
  have hDL_meas : MeasurableSet DL := by
    rw [hDL_eq]
    exact (isOpen_addRight_image tL (isOpen_linearIso_image reflectY hDpos_open)).measurableSet
  have hDR_meas : MeasurableSet DR := by
    rw [hDR_eq]
    exact (isOpen_addRight_image tR (isOpen_linearIso_image reflectY hDneg_open)).measurableSet
  have hsum : volume Dpos + volume Dneg + volume DL + volume DR ≤ volume Rect := by
    have hunion : Dpos ∪ Dneg ∪ DL ∪ DR ⊆ Rect :=
      Set.union_subset (Set.union_subset (Set.union_subset hDpos_sub hDneg_sub) hDL_sub) hDR_sub
    calc volume Dpos + volume Dneg + volume DL + volume DR
        = volume (Dpos ∪ Dneg) + volume DL + volume DR := by
          rw [measure_union hdisj_pn hDneg_open.measurableSet]
      _ = volume (Dpos ∪ Dneg ∪ DL) + volume DR := by
          rw [measure_union (Disjoint.union_left hdisj_pL hdisj_nL) hDL_meas]
      _ = volume (Dpos ∪ Dneg ∪ DL ∪ DR) := by
          rw [measure_union (Disjoint.union_left (Disjoint.union_left hdisj_pR hdisj_nR) hdisj_LR) hDR_meas]
      _ ≤ volume Rect := measure_mono hunion
  have hDelta_cov : Delta ⊆ Dpos ∪ Dneg ∪ Lx := by
    intro z hz
    rcases lt_trichotomy (z.ofLp 0) 0 with hn | h0 | hp
    · exact Or.inl (Or.inr ⟨hz, hn⟩)
    · exact Or.inr (by simp [Lx, h0])
    · exact Or.inl (Or.inl ⟨hz, hp⟩)
  have hLx : volume Lx = 0 := volume_line_zero (Or.inl one_ne_zero)
  have hDelta_le : volume Delta ≤ volume Dpos + volume Dneg := by
    calc volume Delta ≤ volume (Dpos ∪ Dneg ∪ Lx) := measure_mono hDelta_cov
      _ ≤ volume (Dpos ∪ Dneg) + volume Lx := measure_union_le _ _
      _ ≤ volume Dpos + volume Dneg := by rw [hLx, add_zero]; exact measure_union_le Dpos Dneg
  have hRect_vol : volume Rect = ENNReal.ofReal (s ^ 2 * Real.sqrt 3 / 2) := by
    rw [volume_box_Ioo (-s / 2) (s / 2) 0 (Real.sqrt 3 * s / 2)
      (by norm_num [s]) (by norm_num [s]; positivity)]
    congr 1; ring
  have h2Delta : 2 * volume Delta ≤ ENNReal.ofReal (s ^ 2 * Real.sqrt 3 / 2) := by
    calc 2 * volume Delta = volume Delta + volume Delta := two_mul _
      _ ≤ (volume Dpos + volume Dneg) + (volume Dpos + volume Dneg) := add_le_add hDelta_le hDelta_le
      _ = volume Dpos + volume Dneg + volume DL + volume DR := by rw [hDL_vol, hDR_vol]; ring
      _ ≤ volume Rect := hsum
      _ = ENNReal.ofReal (s ^ 2 * Real.sqrt 3 / 2) := hRect_vol
  have hdiv : volume Delta ≤ ENNReal.ofReal (s ^ 2 * Real.sqrt 3 / 2) / 2 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    simpa [mul_comm] using h2Delta
  refine le_trans hdiv ?_
  have hhalf : (2 : ENNReal)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [div_eq_mul_inv, hhalf, ← ENNReal.ofReal_mul (by norm_num [s]; positivity)]
  have hring : s ^ 2 * Real.sqrt 3 / 2 * (1 / 2) = s ^ 2 * Real.sqrt 3 / 4 := by ring
  rw [hring]

lemma cone_mem_K {a b c w : Plane} {α β : ℝ}
    (hab : dist a b = 1) (hac : dist a c = 1) (hbc : dist b c = 1)
    (hTabc : Metric.closedBall a 1 ∩ Metric.closedBall b 1 ∩ Metric.closedBall c 1 = T)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hw_eq : w = α • (b - a) + β • (c - a)) (hw_norm : ‖w‖ < rad) :
    s • a + w ∈ K := by
  have ha_mem : a ∈ T := by
    rw [← hTabc]
    exact ⟨⟨Metric.mem_closedBall_self zero_le_one, hab.le⟩, hac.le⟩
  by_cases hw0 : w = 0
  · rw [hw0, add_zero, ← add_zero (s • a)]
    have hsm : s • a ∈ s • T := ⟨a, ha_mem, rfl⟩
    refine Set.add_mem_add hsm ?_
    simp [r]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    let u : Plane := (‖w‖⁻¹) • w
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have hu_eq : u = (‖w‖⁻¹ * α) • (b - a) + (‖w‖⁻¹ * β) • (c - a) := by
      dsimp [u]
      rw [hw_eq, smul_add, smul_smul, smul_smul]
    have hau_mem : a + u ∈ T := by
      rw [← hTabc]
      exact (cone_minmax_of_equilateral hab hac hbc hu (mul_nonneg (inv_nonneg.2 hw_pos.le) hα)
        (mul_nonneg (inv_nonneg.2 hw_pos.le) hβ) hu_eq).2.1
    let t : ℝ := min (‖w‖ / s) 1
    have ht0 : 0 ≤ t := le_min (div_nonneg hw_pos.le (by norm_num [s])) zero_le_one
    have ht1 : t ≤ 1 := min_le_right _ _
    have hx_mem : (1 - t) • a + t • (a + u) ∈ T :=
      T_convex ha_mem hau_mem (sub_nonneg.2 ht1) ht0 (by ring)
    have hx_eq : (1 - t) • a + t • (a + u) = a + t • u := by module
    rw [hx_eq] at hx_mem
    have hw_u : w = ‖w‖ • u := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
    have hsplit : s • a + w = s • (a + t • u) + (‖w‖ - s * t) • u := by
      nth_rw 1 [hw_u]
      module
    rw [hsplit]
    refine Set.add_mem_add ⟨a + t • u, hx_mem, rfl⟩ ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hu, mul_one, Real.norm_eq_abs]
    by_cases hws : ‖w‖ ≤ s
    · have ht_eq : t = ‖w‖ / s := min_eq_left ((div_le_one (by norm_num [s])).2 hws)
      have hst : s * t = ‖w‖ := by rw [ht_eq, mul_div_cancel₀ _ (by norm_num [s])]
      rw [hst, sub_self, abs_zero]
      norm_num [r]
    · push Not at hws
      have ht_eq : t = 1 := min_eq_right ((le_div_iff₀ (by norm_num [s])).2 (by linarith))
      rw [ht_eq, mul_one, abs_of_nonneg (by linarith)]
      have hrad : rad = s + r := by norm_num [s, r, rad]
      linarith

noncomputable def S0 : Set Plane := { z | dist z p0 < rad ∧ 0 < h1 z ∧ 0 < h2 z }
noncomputable def S1 : Set Plane := { z | dist z p1 < rad ∧ 0 < h0 z ∧ 0 < h2 z }
noncomputable def S2 : Set Plane := { z | dist z p2 < rad ∧ 0 < h0 z ∧ 0 < h1 z }
noncomputable def B0 : Set Plane := { z | dist z p0 < r ∧ h1 z < 0 ∧ h2 z < 0 }
noncomputable def B1 : Set Plane := { z | dist z p1 < r ∧ h0 z < 0 ∧ h2 z < 0 }
noncomputable def B2 : Set Plane := { z | dist z p2 < r ∧ h0 z < 0 ∧ h1 z < 0 }
noncomputable def C1 : Set Plane := S1 \ Delta
noncomputable def C2 : Set Plane := S2 \ Delta

lemma S0_isOpen : IsOpen S0 :=
  Metric.isOpen_ball.inter ((isOpen_lt continuous_const cont_h1).inter (isOpen_lt continuous_const cont_h2))
lemma S1_isOpen : IsOpen S1 :=
  Metric.isOpen_ball.inter ((isOpen_lt continuous_const cont_h0).inter (isOpen_lt continuous_const cont_h2))
lemma S2_isOpen : IsOpen S2 :=
  Metric.isOpen_ball.inter ((isOpen_lt continuous_const cont_h0).inter (isOpen_lt continuous_const cont_h1))
lemma B0_isOpen : IsOpen B0 :=
  Metric.isOpen_ball.inter ((isOpen_lt cont_h1 continuous_const).inter (isOpen_lt cont_h2 continuous_const))
lemma B1_isOpen : IsOpen B1 :=
  Metric.isOpen_ball.inter ((isOpen_lt cont_h0 continuous_const).inter (isOpen_lt cont_h2 continuous_const))
lemma B2_isOpen : IsOpen B2 :=
  Metric.isOpen_ball.inter ((isOpen_lt cont_h0 continuous_const).inter (isOpen_lt cont_h1 continuous_const))

lemma S0_sub_K : S0 ⊆ K := by
  intro z ⟨hdist, hz1, hz2⟩
  let w := z - p0
  have hz_eq : z = s • v0 + w := by simp [p0, w]
  rw [hz_eq]
  have hsqrt3 : 0 < Real.sqrt 3 := by positivity
  have hw0 : w.ofLp 0 = z.ofLp 0 := by simp [w, p0, v0]
  have hw1 : w.ofLp 1 = z.ofLp 1 - Real.sqrt 3 * s / 2 := by simp [w, p0, v0]; ring
  simp only [h1, h2] at hz1 hz2
  rw [← hw0] at hz1 hz2
  have hz1' : Real.sqrt 3 * w.ofLp 0 + w.ofLp 1 < 0 := by linarith
  have hz2' : -Real.sqrt 3 * w.ofLp 0 + w.ofLp 1 < 0 := by linarith
  let α := -w.ofLp 0 - w.ofLp 1 / Real.sqrt 3
  let β := w.ofLp 0 - w.ofLp 1 / Real.sqrt 3
  have hα : 0 ≤ α := by
    dsimp [α]; rw [sub_nonneg, div_le_iff₀ hsqrt3]; linarith
  have hβ : 0 ≤ β := by
    dsimp [β]; rw [sub_nonneg, div_le_iff₀ hsqrt3]; linarith
  have hw_eq : w = α • (v1 - v0) + β • (v2 - v0) := by
    apply plane_ext
    · simp only [add_ofLp, smul_ofLp, sub_ofLp, v0, v1, v2, pt_zero]; dsimp [α, β]; ring
    · simp only [add_ofLp, smul_ofLp, sub_ofLp, v0, v1, v2, pt_one]; dsimp [α, β]
      field_simp; ring
  exact cone_mem_K dist_v0_v1 dist_v0_v2 dist_v1_v2 rfl hα hβ hw_eq (by simpa [w, dist_eq_norm] using hdist)

lemma S1_sub_K : S1 ⊆ K := by
  intro z ⟨hdist, hz0, hz2⟩
  let w := z - p1
  have hz_eq : z = s • v1 + w := by simp [p1, w]
  rw [hz_eq]
  have hsqrt3 : 0 < Real.sqrt 3 := by positivity
  have hw0 : w.ofLp 0 = z.ofLp 0 + s / 2 := by simp [w, p1, v1]; ring
  have hw1 : w.ofLp 1 = z.ofLp 1 := by simp [w, p1, v1]
  simp only [h0, h2] at hz0 hz2
  have hz0' : 0 < w.ofLp 1 := by linarith
  have hz2' : w.ofLp 1 < Real.sqrt 3 * w.ofLp 0 := by nlinarith
  let α := 2 * w.ofLp 1 / Real.sqrt 3
  let β := w.ofLp 0 - w.ofLp 1 / Real.sqrt 3
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hβ : 0 ≤ β := by
    dsimp [β]; rw [sub_nonneg, div_le_iff₀ hsqrt3]; linarith
  have hw_eq : w = α • (v0 - v1) + β • (v2 - v1) := by
    apply plane_ext
    · simp only [add_ofLp, smul_ofLp, sub_ofLp, v0, v1, v2, pt_zero]; dsimp [α, β]; field_simp; ring
    · simp only [add_ofLp, smul_ofLp, sub_ofLp, v0, v1, v2, pt_one]; dsimp [α, β]; field_simp; ring
  have hT_eq : Metric.closedBall v1 1 ∩ Metric.closedBall v0 1 ∩ Metric.closedBall v2 1 = T := by
    ext x; simp only [T, Set.mem_inter_iff]; tauto
  exact cone_mem_K (by rw [dist_comm]; exact dist_v0_v1) dist_v1_v2 dist_v0_v2 hT_eq
    hα hβ hw_eq (by simpa [w, dist_eq_norm] using hdist)

lemma S2_sub_K : S2 ⊆ K := by
  intro z ⟨hdist, hz0, hz1⟩
  let w := z - p2
  have hz_eq : z = s • v2 + w := by simp [p2, w]
  rw [hz_eq]
  have hsqrt3 : 0 < Real.sqrt 3 := by positivity
  have hw0 : w.ofLp 0 = z.ofLp 0 - s / 2 := by simp [w, p2, v2]; ring
  have hw1 : w.ofLp 1 = z.ofLp 1 := by simp [w, p2, v2]
  simp only [h0, h1] at hz0 hz1
  have hz0' : 0 < w.ofLp 1 := by linarith
  have hz1' : w.ofLp 1 < -Real.sqrt 3 * w.ofLp 0 := by nlinarith
  let α := 2 * w.ofLp 1 / Real.sqrt 3
  let β := -w.ofLp 0 - w.ofLp 1 / Real.sqrt 3
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hβ : 0 ≤ β := by
    dsimp [β]; rw [sub_nonneg, div_le_iff₀ hsqrt3]; linarith
  have hw_eq : w = α • (v0 - v2) + β • (v1 - v2) := by
    apply plane_ext
    · simp only [add_ofLp, smul_ofLp, sub_ofLp, v0, v1, v2, pt_zero]; dsimp [α, β]; field_simp; ring
    · simp only [add_ofLp, smul_ofLp, sub_ofLp, v0, v1, v2, pt_one]; dsimp [α, β]; field_simp; ring
  have hT_eq : Metric.closedBall v2 1 ∩ Metric.closedBall v0 1 ∩ Metric.closedBall v1 1 = T := by
    ext x; simp only [T, Set.mem_inter_iff]; tauto
  exact cone_mem_K (by rw [dist_comm]; exact dist_v0_v2) (by rw [dist_comm]; exact dist_v1_v2)
    dist_v0_v1 hT_eq hα hβ hw_eq (by simpa [w, dist_eq_norm] using hdist)

lemma B0_sub_K : B0 ⊆ K := by
  intro z ⟨hdist, _, _⟩
  rw [show z = s • v0 + (z - p0) by simp [p0]]
  refine Set.add_mem_add ⟨v0, v0_mem_T, rfl⟩ ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  exact hdist.le

lemma B1_sub_K : B1 ⊆ K := by
  intro z ⟨hdist, _, _⟩
  rw [show z = s • v1 + (z - p1) by simp [p1]]
  refine Set.add_mem_add ⟨v1, v1_mem_T, rfl⟩ ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  exact hdist.le

lemma B2_sub_K : B2 ⊆ K := by
  intro z ⟨hdist, _, _⟩
  rw [show z = s • v2 + (z - p2) by simp [p2]]
  refine Set.add_mem_add ⟨v2, v2_mem_T, rfl⟩ ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  exact hdist.le

lemma Delta_sub_S1 : Delta ⊆ S1 := by
  intro z ⟨hz0, hz1, hz2⟩
  refine ⟨?_, hz0, hz2⟩
  rw [← sq_lt_sq₀ dist_nonneg (by norm_num [rad]), dist_sq_eq]
  simp only [p1, smul_ofLp, v1, pt_zero, pt_one, mul_zero, sub_zero]
  simp only [h0, h1, h2] at hz0 hz1 hz2
  have hsqrt3 : 0 < Real.sqrt 3 := by positivity
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hrad : s < rad := by norm_num [s, rad]
  have hs0 : 0 < s := by norm_num [s]
  let x := z.ofLp 0 + s * (1 / 2)
  let y := z.ofLp 1
  have hy_lt : y < Real.sqrt 3 * x := by dsimp [x, y]; nlinarith
  have hsum_lt : Real.sqrt 3 * x + y < Real.sqrt 3 * s := by dsimp [x, y]; nlinarith
  have h3_le : 3 * (x ^ 2 + y ^ 2) < (Real.sqrt 3 * x + y) ^ 2 := by
    have hxy : y ^ 2 < Real.sqrt 3 * x * y := by nlinarith
    nlinarith [hsq3]
  have hbound : 3 * (x ^ 2 + y ^ 2) < 3 * s ^ 2 := by
    have hsq_lt : (Real.sqrt 3 * x + y) ^ 2 < (Real.sqrt 3 * s) ^ 2 := by nlinarith
    nlinarith [hsq3]
  have hx_eq : z.ofLp 0 - s * (-1 / 2) = x := by dsimp [x]; ring
  rw [hx_eq]
  change x ^ 2 + y ^ 2 < rad ^ 2
  nlinarith

lemma Delta_sub_S2 : Delta ⊆ S2 := by
  intro z ⟨hz0, hz1, hz2⟩
  refine ⟨?_, hz0, hz1⟩
  rw [← sq_lt_sq₀ dist_nonneg (by norm_num [rad]), dist_sq_eq]
  simp only [p2, smul_ofLp, v2, pt_zero, pt_one, mul_zero, sub_zero]
  simp only [h0, h1, h2] at hz0 hz1 hz2
  have hsqrt3 : 0 < Real.sqrt 3 := by positivity
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hrad : s < rad := by norm_num [s, rad]
  have hs0 : 0 < s := by norm_num [s]
  let x := z.ofLp 0 - s * (1 / 2)
  let y := z.ofLp 1
  have hy_lt : y < -Real.sqrt 3 * x := by dsimp [x, y]; nlinarith
  have hsum_lt : -Real.sqrt 3 * x + y < Real.sqrt 3 * s := by dsimp [x, y]; nlinarith
  have h3_le : 3 * (x ^ 2 + y ^ 2) < (-Real.sqrt 3 * x + y) ^ 2 := by
    have hxy : y ^ 2 < -Real.sqrt 3 * x * y := by nlinarith
    nlinarith [hsq3]
  have hbound : 3 * (x ^ 2 + y ^ 2) < 3 * s ^ 2 := by
    have hsq_lt : (-Real.sqrt 3 * x + y) ^ 2 < (Real.sqrt 3 * s) ^ 2 := by nlinarith
    nlinarith [hsq3]
  have hx_eq : z.ofLp 0 - s * (1 / 2) = x := rfl
  rw [hx_eq]
  change x ^ 2 + y ^ 2 < rad ^ 2
  nlinarith

lemma volume_translate_linearIso (p : Plane) {ρ : ℝ} (e : Plane ≃ₗᵢ[ℝ] Plane)
    {A : Set Plane} (hA : A = (fun x => x + p) '' (e '' sec0 ρ)) :
    volume A = volume (sec0 ρ) := by
  rw [hA, volume_add_right_image p (isOpen_linearIso_image e (sec0_isOpen ρ)).measurableSet,
    volume_linearIso_image e (sec0_isOpen ρ).measurableSet]

@[simp] lemma lie_neg_apply (x : Plane) : LinearIsometryEquiv.neg ℝ x = -x := rfl

lemma volume_S0 : volume S0 = volume (sec0 rad) := by
  refine volume_translate_linearIso p0 (rot60.trans (LinearIsometryEquiv.neg ℝ)) ?_
  ext z
  simp only [S0, Set.mem_ofPred_eq, Set.mem_image, LinearIsometryEquiv.trans_apply, lie_neg_apply]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  constructor
  · rintro ⟨hdist, hz1, hz2⟩
    refine ⟨-(rot60 (rot60.symm (-(z - p0)))), ?_, by simp⟩
    refine ⟨rot60.symm (-(z - p0)), ?_, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [rot60.symm.norm_map, norm_neg, ← dist_eq_norm]; exact hdist
    · simp only [rot60_symm_one, neg_ofLp, sub_ofLp, p0, smul_ofLp, v0, pt_zero, pt_one]
      simp only [h2] at hz2
      have hcalc : -Real.sqrt 3 / 2 * -(z.ofLp 0 - s * 0) + -(z.ofLp 1 - s * (Real.sqrt 3 / 2)) / 2 =
          (Real.sqrt 3 * s / 2 - (-Real.sqrt 3 * z.ofLp 0 + z.ofLp 1)) / 2 := by
        calc -Real.sqrt 3 / 2 * -(z.ofLp 0 - s * 0) + -(z.ofLp 1 - s * (Real.sqrt 3 / 2)) / 2
            = (Real.sqrt 3 * z.ofLp 0 - z.ofLp 1) / 2 + s * Real.sqrt 3 / 4 := by ring
          _ = (Real.sqrt 3 * s / 2 - (-Real.sqrt 3 * z.ofLp 0 + z.ofLp 1)) / 2 := by ring
      rw [hcalc]
      linarith
    · simp only [rot60_symm_zero, rot60_symm_one, neg_ofLp, sub_ofLp, p0, smul_ofLp, v0, pt_zero, pt_one]
      simp only [h1] at hz1
      have hcalc : Real.sqrt 3 * (-(z.ofLp 0 - s * 0) / 2 + Real.sqrt 3 / 2 * -(z.ofLp 1 - s * (Real.sqrt 3 / 2))) -
          (-Real.sqrt 3 / 2 * -(z.ofLp 0 - s * 0) + -(z.ofLp 1 - s * (Real.sqrt 3 / 2)) / 2) =
          Real.sqrt 3 * s / 2 - (Real.sqrt 3 * z.ofLp 0 + z.ofLp 1) := by
        calc Real.sqrt 3 * (-(z.ofLp 0 - s * 0) / 2 + Real.sqrt 3 / 2 * -(z.ofLp 1 - s * (Real.sqrt 3 / 2))) -
            (-Real.sqrt 3 / 2 * -(z.ofLp 0 - s * 0) + -(z.ofLp 1 - s * (Real.sqrt 3 / 2)) / 2)
            = -Real.sqrt 3 * z.ofLp 0 - (Real.sqrt 3 * Real.sqrt 3 - 1) / 2 * z.ofLp 1 +
                s * Real.sqrt 3 * (Real.sqrt 3 * Real.sqrt 3 - 1) / 4 := by ring
          _ = Real.sqrt 3 * s / 2 - (Real.sqrt 3 * z.ofLp 0 + z.ofLp 1) := by rw [hsq3]; ring
      rw [← sub_pos, hcalc]
      linarith
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rcases hw with ⟨hwn, hw1, hw2⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [dist_eq_norm] using hwn
    · simp only [h1, add_ofLp, neg_ofLp, rot60_zero, rot60_one, p0, smul_ofLp, v0, pt_zero, pt_one]
      have hcalc : Real.sqrt 3 * s / 2 - (Real.sqrt 3 * (-(w.ofLp 0 / 2 - Real.sqrt 3 / 2 * w.ofLp 1) + s * 0) +
          (-(Real.sqrt 3 / 2 * w.ofLp 0 + w.ofLp 1 / 2) + s * (Real.sqrt 3 / 2))) =
          Real.sqrt 3 * w.ofLp 0 - w.ofLp 1 := by
        calc Real.sqrt 3 * s / 2 - (Real.sqrt 3 * (-(w.ofLp 0 / 2 - Real.sqrt 3 / 2 * w.ofLp 1) + s * 0) +
            (-(Real.sqrt 3 / 2 * w.ofLp 0 + w.ofLp 1 / 2) + s * (Real.sqrt 3 / 2)))
            = Real.sqrt 3 * w.ofLp 0 - (Real.sqrt 3 * Real.sqrt 3 - 1) / 2 * w.ofLp 1 := by ring
          _ = Real.sqrt 3 * w.ofLp 0 - w.ofLp 1 := by rw [hsq3]; ring
      rw [hcalc]
      linarith
    · simp only [h2, add_ofLp, neg_ofLp, rot60_zero, rot60_one, p0, smul_ofLp, v0, pt_zero, pt_one]
      have hcalc : Real.sqrt 3 * s / 2 - (-Real.sqrt 3 * (-(w.ofLp 0 / 2 - Real.sqrt 3 / 2 * w.ofLp 1) + s * 0) +
          (-(Real.sqrt 3 / 2 * w.ofLp 0 + w.ofLp 1 / 2) + s * (Real.sqrt 3 / 2))) =
          2 * w.ofLp 1 := by
        calc Real.sqrt 3 * s / 2 - (-Real.sqrt 3 * (-(w.ofLp 0 / 2 - Real.sqrt 3 / 2 * w.ofLp 1) + s * 0) +
            (-(Real.sqrt 3 / 2 * w.ofLp 0 + w.ofLp 1 / 2) + s * (Real.sqrt 3 / 2)))
            = (Real.sqrt 3 * Real.sqrt 3 + 1) / 2 * w.ofLp 1 := by ring
          _ = 2 * w.ofLp 1 := by rw [hsq3]; ring
      rw [hcalc]
      linarith

lemma volume_S1 : volume S1 = volume (sec0 rad) := by
  have hS1 : S1 = (fun x => x + p1) '' sec0 rad := by
    ext z
    simp only [S1, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hdist, hz0, hz2⟩
      refine ⟨z - p1, ⟨?_, ?_, ?_⟩, sub_add_cancel z p1⟩
      · simpa [dist_eq_norm] using hdist
      · simpa [h0, p1, v1] using hz0
      · simp only [h2] at hz2
        simp only [sub_ofLp, p1, smul_ofLp, v1, pt_zero, pt_one]
        nlinarith
    · rintro ⟨w, ⟨hwn, hw1, hw2⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa [dist_eq_norm] using hwn
      · simpa [h0, p1, v1] using hw1
      · simp only [h2, add_ofLp, p1, smul_ofLp, v1, pt_zero, pt_one]
        nlinarith
  rw [hS1, volume_add_right_image p1 (sec0_isOpen rad).measurableSet]

lemma volume_S2 : volume S2 = volume (sec0 rad) := by
  refine volume_translate_linearIso p2 (rot60.trans rot60) ?_
  ext z
  simp only [S2, Set.mem_ofPred_eq, Set.mem_image, LinearIsometryEquiv.trans_apply]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq3' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨hdist, hz0, hz1⟩
    refine ⟨rot60 (rot60 (rot60.symm (rot60.symm (z - p2)))), ?_, by simp⟩
    refine ⟨rot60.symm (rot60.symm (z - p2)), ⟨?_, ?_, ?_⟩, rfl⟩
    · rw [rot60.symm.norm_map, rot60.symm.norm_map, ← dist_eq_norm]; exact hdist
    · simp only [rot60_symm_zero, rot60_symm_one, sub_ofLp, p2, smul_ofLp, v2, pt_zero, pt_one]
      simp only [h1] at hz1
      have hcalc : -Real.sqrt 3 / 2 * ((z.ofLp 0 - s * (1 / 2)) / 2 + Real.sqrt 3 / 2 * (z.ofLp 1 - s * 0)) +
          (-Real.sqrt 3 / 2 * (z.ofLp 0 - s * (1 / 2)) + (z.ofLp 1 - s * 0) / 2) / 2 =
          (Real.sqrt 3 * s / 2 - (Real.sqrt 3 * z.ofLp 0 + z.ofLp 1)) / 2 := by
        calc -Real.sqrt 3 / 2 * ((z.ofLp 0 - s * (1 / 2)) / 2 + Real.sqrt 3 / 2 * (z.ofLp 1 - s * 0)) +
            (-Real.sqrt 3 / 2 * (z.ofLp 0 - s * (1 / 2)) + (z.ofLp 1 - s * 0) / 2) / 2
            = -Real.sqrt 3 * z.ofLp 0 / 2 - (Real.sqrt 3 * Real.sqrt 3 - 1) / 4 * z.ofLp 1 +
                Real.sqrt 3 * s / 4 := by ring
          _ = (Real.sqrt 3 * s / 2 - (Real.sqrt 3 * z.ofLp 0 + z.ofLp 1)) / 2 := by rw [hsq3]; ring
      rw [hcalc]
      linarith
    · simp only [rot60_symm_zero, rot60_symm_one, sub_ofLp, p2, smul_ofLp, v2, pt_zero, pt_one]
      simp only [h0] at hz0
      have hcalc : Real.sqrt 3 * (((z.ofLp 0 - s * (1 / 2)) / 2 + Real.sqrt 3 / 2 * (z.ofLp 1 - s * 0)) / 2 +
            Real.sqrt 3 / 2 * (-Real.sqrt 3 / 2 * (z.ofLp 0 - s * (1 / 2)) + (z.ofLp 1 - s * 0) / 2)) -
          (-Real.sqrt 3 / 2 * ((z.ofLp 0 - s * (1 / 2)) / 2 + Real.sqrt 3 / 2 * (z.ofLp 1 - s * 0)) +
            (-Real.sqrt 3 / 2 * (z.ofLp 0 - s * (1 / 2)) + (z.ofLp 1 - s * 0) / 2) / 2) =
          2 * z.ofLp 1 := by
        calc Real.sqrt 3 * (((z.ofLp 0 - s * (1 / 2)) / 2 + Real.sqrt 3 / 2 * (z.ofLp 1 - s * 0)) / 2 +
              Real.sqrt 3 / 2 * (-Real.sqrt 3 / 2 * (z.ofLp 0 - s * (1 / 2)) + (z.ofLp 1 - s * 0) / 2)) -
            (-Real.sqrt 3 / 2 * ((z.ofLp 0 - s * (1 / 2)) / 2 + Real.sqrt 3 / 2 * (z.ofLp 1 - s * 0)) +
              (-Real.sqrt 3 / 2 * (z.ofLp 0 - s * (1 / 2)) + (z.ofLp 1 - s * 0) / 2) / 2)
            = Real.sqrt 3 * (3 - Real.sqrt 3 ^ 2) / 4 * (z.ofLp 0 - s / 2) +
                (3 * Real.sqrt 3 ^ 2 - 1) / 4 * z.ofLp 1 := by ring
          _ = 2 * z.ofLp 1 := by rw [hsq3']; ring
      rw [← sub_pos, hcalc]
      linarith
  · rintro ⟨_, ⟨w, ⟨hwn, hw1, hw2⟩, rfl⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [dist_eq_norm] using hwn
    · simp only [h0, add_ofLp, rot60_zero, rot60_one, p2, smul_ofLp, v2, pt_one]
      have hcalc : Real.sqrt 3 / 2 * (w.ofLp 0 / 2 - Real.sqrt 3 / 2 * w.ofLp 1) +
            (Real.sqrt 3 / 2 * w.ofLp 0 + w.ofLp 1 / 2) / 2 + s * 0 =
          (Real.sqrt 3 * w.ofLp 0 - w.ofLp 1) / 2 := by
        calc Real.sqrt 3 / 2 * (w.ofLp 0 / 2 - Real.sqrt 3 / 2 * w.ofLp 1) +
              (Real.sqrt 3 / 2 * w.ofLp 0 + w.ofLp 1 / 2) / 2 + s * 0
            = Real.sqrt 3 * w.ofLp 0 / 2 - (Real.sqrt 3 ^ 2 - 1) / 4 * w.ofLp 1 := by ring
          _ = (Real.sqrt 3 * w.ofLp 0 - w.ofLp 1) / 2 := by rw [hsq3']; ring
      rw [hcalc]
      linarith
    · simp only [h1, add_ofLp, rot60_zero, rot60_one, p2, smul_ofLp, v2, pt_zero, pt_one]
      have hcalc : Real.sqrt 3 * s / 2 -
          (Real.sqrt 3 * ((w.ofLp 0 / 2 - Real.sqrt 3 / 2 * w.ofLp 1) / 2 -
            Real.sqrt 3 / 2 * (Real.sqrt 3 / 2 * w.ofLp 0 + w.ofLp 1 / 2) + s * (1 / 2)) +
          (Real.sqrt 3 / 2 * (w.ofLp 0 / 2 - Real.sqrt 3 / 2 * w.ofLp 1) +
            (Real.sqrt 3 / 2 * w.ofLp 0 + w.ofLp 1 / 2) / 2 + s * 0)) =
          2 * w.ofLp 1 := by
        have hsq3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq3']
        nlinarith [hsq3', hsq3_3]
      rw [hcalc]
      linarith

lemma volume_B0 : volume B0 = volume (sec0 r) := by
  refine volume_translate_linearIso p0 rot60 ?_
  ext z
  simp only [B0, Set.mem_ofPred_eq, Set.mem_image]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq3' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨hdist, hz1, hz2⟩
    refine ⟨rot60 (rot60.symm (z - p0)), ⟨rot60.symm (z - p0), ⟨?_, ?_, ?_⟩, rfl⟩,
        by rw [rot60.apply_symm_apply, sub_add_cancel]⟩
    · rw [rot60.symm.norm_map, ← dist_eq_norm]; exact hdist
    · simp only [rot60_symm_one, sub_ofLp, p0, smul_ofLp, v0, pt_zero, pt_one]
      simp only [h2] at hz2
      have hcalc : -Real.sqrt 3 / 2 * (z.ofLp 0 - s * 0) + (z.ofLp 1 - s * (Real.sqrt 3 / 2)) / 2 =
          -(Real.sqrt 3 * s / 2 - (-Real.sqrt 3 * z.ofLp 0 + z.ofLp 1)) / 2 := by ring
      rw [hcalc]
      linarith
    · simp only [rot60_symm_zero, rot60_symm_one, sub_ofLp, p0, smul_ofLp, v0, pt_zero, pt_one]
      simp only [h1] at hz1
      have hcalc : Real.sqrt 3 * ((z.ofLp 0 - s * 0) / 2 + Real.sqrt 3 / 2 * (z.ofLp 1 - s * (Real.sqrt 3 / 2))) -
          (-Real.sqrt 3 / 2 * (z.ofLp 0 - s * 0) + (z.ofLp 1 - s * (Real.sqrt 3 / 2)) / 2) =
          -(Real.sqrt 3 * s / 2 - (Real.sqrt 3 * z.ofLp 0 + z.ofLp 1)) := by
        calc Real.sqrt 3 * ((z.ofLp 0 - s * 0) / 2 + Real.sqrt 3 / 2 * (z.ofLp 1 - s * (Real.sqrt 3 / 2))) -
            (-Real.sqrt 3 / 2 * (z.ofLp 0 - s * 0) + (z.ofLp 1 - s * (Real.sqrt 3 / 2)) / 2)
            = Real.sqrt 3 * z.ofLp 0 + (Real.sqrt 3 ^ 2 - 1) / 2 * z.ofLp 1 -
                s * Real.sqrt 3 * (Real.sqrt 3 ^ 2 - 1) / 4 := by ring
          _ = -(Real.sqrt 3 * s / 2 - (Real.sqrt 3 * z.ofLp 0 + z.ofLp 1)) := by rw [hsq3']; ring
      rw [← sub_pos, hcalc]
      linarith
  · rintro ⟨_, ⟨w, ⟨hwn, hw1, hw2⟩, rfl⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [dist_eq_norm] using hwn
    · simp only [h1, add_ofLp, rot60_zero, rot60_one, p0, smul_ofLp, v0, pt_zero, pt_one]
      have hcalc : Real.sqrt 3 * s / 2 - (Real.sqrt 3 * (w.ofLp 0 / 2 - Real.sqrt 3 / 2 * w.ofLp 1 + s * 0) +
          (Real.sqrt 3 / 2 * w.ofLp 0 + w.ofLp 1 / 2 + s * (Real.sqrt 3 / 2))) =
          -(Real.sqrt 3 * w.ofLp 0 - w.ofLp 1) := by
        calc Real.sqrt 3 * s / 2 - (Real.sqrt 3 * (w.ofLp 0 / 2 - Real.sqrt 3 / 2 * w.ofLp 1 + s * 0) +
            (Real.sqrt 3 / 2 * w.ofLp 0 + w.ofLp 1 / 2 + s * (Real.sqrt 3 / 2)))
            = -Real.sqrt 3 * w.ofLp 0 + (Real.sqrt 3 ^ 2 - 1) / 2 * w.ofLp 1 := by ring
          _ = -(Real.sqrt 3 * w.ofLp 0 - w.ofLp 1) := by rw [hsq3']; ring
      rw [hcalc]
      linarith
    · simp only [h2, add_ofLp, rot60_zero, rot60_one, p0, smul_ofLp, v0, pt_zero, pt_one]
      have hcalc : Real.sqrt 3 * s / 2 - (-Real.sqrt 3 * (w.ofLp 0 / 2 - Real.sqrt 3 / 2 * w.ofLp 1 + s * 0) +
          (Real.sqrt 3 / 2 * w.ofLp 0 + w.ofLp 1 / 2 + s * (Real.sqrt 3 / 2))) =
          -(2 * w.ofLp 1) := by
        calc Real.sqrt 3 * s / 2 - (-Real.sqrt 3 * (w.ofLp 0 / 2 - Real.sqrt 3 / 2 * w.ofLp 1 + s * 0) +
            (Real.sqrt 3 / 2 * w.ofLp 0 + w.ofLp 1 / 2 + s * (Real.sqrt 3 / 2)))
            = -(Real.sqrt 3 ^ 2 + 1) / 2 * w.ofLp 1 := by ring
          _ = -(2 * w.ofLp 1) := by rw [hsq3']; ring
      rw [hcalc]
      linarith

lemma volume_B1 : volume B1 = volume (sec0 r) := by
  refine volume_translate_linearIso p1 (LinearIsometryEquiv.neg ℝ) ?_
  ext z
  simp only [B1, Set.mem_ofPred_eq, Set.mem_image, lie_neg_apply]
  constructor
  · rintro ⟨hdist, hz0, hz2⟩
    refine ⟨-(-(z - p1)), ⟨-(z - p1), ⟨?_, ?_, ?_⟩, rfl⟩, by simp⟩
    · rw [norm_neg, ← dist_eq_norm]; exact hdist
    · simp only [neg_ofLp, sub_ofLp, p1, smul_ofLp, v1, pt_one]
      simp only [h0] at hz0
      linarith
    · simp only [neg_ofLp, sub_ofLp, p1, smul_ofLp, v1, pt_zero, pt_one]
      simp only [h2] at hz2
      nlinarith
  · rintro ⟨_, ⟨w, ⟨hwn, hw1, hw2⟩, rfl⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [dist_eq_norm] using hwn
    · simp only [h0, add_ofLp, neg_ofLp, p1, smul_ofLp, v1, pt_one]
      linarith
    · simp only [h2, add_ofLp, neg_ofLp, p1, smul_ofLp, v1, pt_zero, pt_one]
      nlinarith

lemma volume_B2 : volume B2 = volume (sec0 r) := by
  refine volume_translate_linearIso p2 (rot60.trans (rot60.trans (LinearIsometryEquiv.neg ℝ))) ?_
  ext z
  simp only [B2, Set.mem_ofPred_eq, Set.mem_image, LinearIsometryEquiv.trans_apply, lie_neg_apply]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq3' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨hdist, hz0, hz1⟩
    refine ⟨-(rot60 (rot60 (rot60.symm (rot60.symm (-(z - p2)))))), ?_, by simp⟩
    refine ⟨rot60.symm (rot60.symm (-(z - p2))), ⟨?_, ?_, ?_⟩, rfl⟩
    · rw [rot60.symm.norm_map, rot60.symm.norm_map, norm_neg, ← dist_eq_norm]; exact hdist
    · simp only [rot60_symm_zero, rot60_symm_one, neg_ofLp, sub_ofLp, p2, smul_ofLp, v2, pt_zero, pt_one]
      simp only [h1] at hz1
      have hcalc : -Real.sqrt 3 / 2 * (-(z.ofLp 0 - s * (1 / 2)) / 2 + Real.sqrt 3 / 2 * -(z.ofLp 1 - s * 0)) +
          (-Real.sqrt 3 / 2 * -(z.ofLp 0 - s * (1 / 2)) + -(z.ofLp 1 - s * 0) / 2) / 2 =
          -(Real.sqrt 3 * s / 2 - (Real.sqrt 3 * z.ofLp 0 + z.ofLp 1)) / 2 := by
        calc -Real.sqrt 3 / 2 * (-(z.ofLp 0 - s * (1 / 2)) / 2 + Real.sqrt 3 / 2 * -(z.ofLp 1 - s * 0)) +
            (-Real.sqrt 3 / 2 * -(z.ofLp 0 - s * (1 / 2)) + -(z.ofLp 1 - s * 0) / 2) / 2
            = Real.sqrt 3 * z.ofLp 0 / 2 + (Real.sqrt 3 ^ 2 - 1) / 4 * z.ofLp 1 -
                Real.sqrt 3 * s / 4 := by ring
          _ = -(Real.sqrt 3 * s / 2 - (Real.sqrt 3 * z.ofLp 0 + z.ofLp 1)) / 2 := by rw [hsq3']; ring
      rw [hcalc]
      linarith
    · simp only [rot60_symm_zero, rot60_symm_one, neg_ofLp, sub_ofLp, p2, smul_ofLp, v2, pt_zero, pt_one]
      simp only [h0] at hz0
      have hcalc : Real.sqrt 3 * ((-(z.ofLp 0 - s * (1 / 2)) / 2 + Real.sqrt 3 / 2 * -(z.ofLp 1 - s * 0)) / 2 +
            Real.sqrt 3 / 2 * (-Real.sqrt 3 / 2 * -(z.ofLp 0 - s * (1 / 2)) + -(z.ofLp 1 - s * 0) / 2)) -
          (-Real.sqrt 3 / 2 * (-(z.ofLp 0 - s * (1 / 2)) / 2 + Real.sqrt 3 / 2 * -(z.ofLp 1 - s * 0)) +
            (-Real.sqrt 3 / 2 * -(z.ofLp 0 - s * (1 / 2)) + -(z.ofLp 1 - s * 0) / 2) / 2) =
          -(2 * z.ofLp 1) := by
        calc Real.sqrt 3 * ((-(z.ofLp 0 - s * (1 / 2)) / 2 + Real.sqrt 3 / 2 * -(z.ofLp 1 - s * 0)) / 2 +
              Real.sqrt 3 / 2 * (-Real.sqrt 3 / 2 * -(z.ofLp 0 - s * (1 / 2)) + -(z.ofLp 1 - s * 0) / 2)) -
            (-Real.sqrt 3 / 2 * (-(z.ofLp 0 - s * (1 / 2)) / 2 + Real.sqrt 3 / 2 * -(z.ofLp 1 - s * 0)) +
              (-Real.sqrt 3 / 2 * -(z.ofLp 0 - s * (1 / 2)) + -(z.ofLp 1 - s * 0) / 2) / 2)
            = -Real.sqrt 3 * (3 - Real.sqrt 3 ^ 2) / 4 * (z.ofLp 0 - s / 2) -
                (3 * Real.sqrt 3 ^ 2 - 1) / 4 * z.ofLp 1 := by ring
          _ = -(2 * z.ofLp 1) := by rw [hsq3']; ring
      rw [← sub_pos, hcalc]
      linarith
  · rintro ⟨_, ⟨w, ⟨hwn, hw1, hw2⟩, rfl⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [dist_eq_norm] using hwn
    · simp only [h0, add_ofLp, neg_ofLp, rot60_zero, rot60_one, p2, smul_ofLp, v2, pt_one]
      have hcalc : -(Real.sqrt 3 / 2 * (w.ofLp 0 / 2 - Real.sqrt 3 / 2 * w.ofLp 1) +
            (Real.sqrt 3 / 2 * w.ofLp 0 + w.ofLp 1 / 2) / 2) + s * 0 =
          -(Real.sqrt 3 * w.ofLp 0 - w.ofLp 1) / 2 := by
        calc -(Real.sqrt 3 / 2 * (w.ofLp 0 / 2 - Real.sqrt 3 / 2 * w.ofLp 1) +
              (Real.sqrt 3 / 2 * w.ofLp 0 + w.ofLp 1 / 2) / 2) + s * 0
            = -Real.sqrt 3 * w.ofLp 0 / 2 + (Real.sqrt 3 ^ 2 - 1) / 4 * w.ofLp 1 := by ring
          _ = -(Real.sqrt 3 * w.ofLp 0 - w.ofLp 1) / 2 := by rw [hsq3']; ring
      rw [hcalc]
      linarith
    · simp only [h1, add_ofLp, neg_ofLp, rot60_zero, rot60_one, p2, smul_ofLp, v2, pt_zero, pt_one]
      have hcalc : Real.sqrt 3 * s / 2 -
          (Real.sqrt 3 * (-((w.ofLp 0 / 2 - Real.sqrt 3 / 2 * w.ofLp 1) / 2 -
            Real.sqrt 3 / 2 * (Real.sqrt 3 / 2 * w.ofLp 0 + w.ofLp 1 / 2)) + s * (1 / 2)) +
          (-(Real.sqrt 3 / 2 * (w.ofLp 0 / 2 - Real.sqrt 3 / 2 * w.ofLp 1) +
            (Real.sqrt 3 / 2 * w.ofLp 0 + w.ofLp 1 / 2) / 2) + s * 0)) =
          -(2 * w.ofLp 1) := by
        have hsq3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq3']
        nlinarith [hsq3', hsq3_3]
      rw [hcalc]
      linarith

noncomputable def areaLo : ℝ := (Real.pi / 2) * (rad ^ 2 + r ^ 2) - (Real.sqrt 3 / 2) * s ^ 2

lemma areaLo_pos : 0 < areaLo := by
  have hpi := Real.pi_gt_d4
  have h3 := sqrt3_lt
  unfold areaLo
  norm_num [rad, r, s] at *
  linarith

lemma volume_interior_K_ge : ENNReal.ofReal areaLo ≤ volume (interior K) := by
  have hS0_sub : S0 ⊆ interior K := S0_isOpen.subset_interior_iff.2 S0_sub_K
  have hC1_sub : C1 ⊆ interior K :=
    Set.sdiff_subset.trans (S1_isOpen.subset_interior_iff.2 S1_sub_K)
  have hC2_sub : C2 ⊆ interior K :=
    Set.sdiff_subset.trans (S2_isOpen.subset_interior_iff.2 S2_sub_K)
  have hB0_sub : B0 ⊆ interior K := B0_isOpen.subset_interior_iff.2 B0_sub_K
  have hB1_sub : B1 ⊆ interior K := B1_isOpen.subset_interior_iff.2 B1_sub_K
  have hB2_sub : B2 ⊆ interior K := B2_isOpen.subset_interior_iff.2 B2_sub_K
  have hC1_prop : ∀ z ∈ C1, 0 < h0 z ∧ h1 z ≤ 0 ∧ 0 < h2 z := by
    intro z ⟨⟨_, hz0, hz2⟩, hnd⟩
    refine ⟨hz0, ?_, hz2⟩
    by_contra h1gt
    push Not at h1gt
    exact hnd ⟨hz0, h1gt, hz2⟩
  have hC2_prop : ∀ z ∈ C2, 0 < h0 z ∧ 0 < h1 z ∧ h2 z ≤ 0 := by
    intro z ⟨⟨_, hz0, hz1⟩, hnd⟩
    refine ⟨hz0, hz1, ?_⟩
    by_contra h2gt
    push Not at h2gt
    exact hnd ⟨hz0, hz1, h2gt⟩
  have hpos_sum : ∀ z : Plane, 0 < 2 * h0 z + h1 z + h2 z := by
    intro z
    rw [h0_h1_h2_sum]
    have hs0 : 0 < s := by norm_num [s]
    positivity
  have d_S0_C1 : Disjoint S0 C1 :=
    Set.disjoint_left.2 (fun z ha hb => by linarith [ha.2.1, (hC1_prop z hb).2.1])
  have d_S0_C2 : Disjoint S0 C2 :=
    Set.disjoint_left.2 (fun z ha hb => by linarith [ha.2.2, (hC2_prop z hb).2.2])
  have d_S0_B0 : Disjoint S0 B0 :=
    Set.disjoint_left.2 (fun z ha hb => by linarith [ha.2.1, hb.2.1])
  have d_S0_B1 : Disjoint S0 B1 :=
    Set.disjoint_left.2 (fun z ha hb => by linarith [ha.2.2, hb.2.2])
  have d_S0_B2 : Disjoint S0 B2 :=
    Set.disjoint_left.2 (fun z ha hb => by linarith [ha.2.1, hb.2.2])
  have d_C1_C2 : Disjoint C1 C2 :=
    Set.disjoint_left.2 (fun z ha hb => by linarith [(hC1_prop z ha).2.1, (hC2_prop z hb).2.1])
  have d_C1_B0 : Disjoint C1 B0 :=
    Set.disjoint_left.2 (fun z ha hb => by linarith [(hC1_prop z ha).2.2, hb.2.2])
  have d_C1_B1 : Disjoint C1 B1 :=
    Set.disjoint_left.2 (fun z ha hb => by linarith [(hC1_prop z ha).1, hb.2.1])
  have d_C1_B2 : Disjoint C1 B2 :=
    Set.disjoint_left.2 (fun z ha hb => by linarith [(hC1_prop z ha).1, hb.2.1])
  have d_C2_B0 : Disjoint C2 B0 :=
    Set.disjoint_left.2 (fun z ha hb => by linarith [(hC2_prop z ha).2.1, hb.2.1])
  have d_C2_B1 : Disjoint C2 B1 :=
    Set.disjoint_left.2 (fun z ha hb => by linarith [(hC2_prop z ha).1, hb.2.1])
  have d_C2_B2 : Disjoint C2 B2 :=
    Set.disjoint_left.2 (fun z ha hb => by linarith [(hC2_prop z ha).1, hb.2.1])
  have d_B0_B1 : Disjoint B0 B1 :=
    Set.disjoint_left.2 (fun z ha hb => by linarith [hpos_sum z, ha.2.1, ha.2.2, hb.2.1])
  have d_B0_B2 : Disjoint B0 B2 :=
    Set.disjoint_left.2 (fun z ha hb => by linarith [hpos_sum z, ha.2.1, ha.2.2, hb.2.1])
  have d_B1_B2 : Disjoint B1 B2 :=
    Set.disjoint_left.2 (fun z ha hb => by linarith [hpos_sum z, ha.2.1, ha.2.2, hb.2.2])
  have mS0 : MeasurableSet S0 := S0_isOpen.measurableSet
  have mS1 : MeasurableSet S1 := S1_isOpen.measurableSet
  have mS2 : MeasurableSet S2 := S2_isOpen.measurableSet
  have mD : MeasurableSet Delta := Delta_isOpen.measurableSet
  have mC1 : MeasurableSet C1 := mS1.diff mD
  have mC2 : MeasurableSet C2 := mS2.diff mD
  have mB0 : MeasurableSet B0 := B0_isOpen.measurableSet
  have mB1 : MeasurableSet B1 := B1_isOpen.measurableSet
  have mB2 : MeasurableSet B2 := B2_isOpen.measurableSet
  have hD_ne_top : volume Delta ≠ ⊤ := by
    have hsub : Delta ⊆ Metric.ball p1 rad := fun z hz => (Delta_sub_S1 hz).1
    exact (lt_of_le_of_lt (measure_mono hsub) measure_ball_lt_top).ne
  have hC1_vol : volume C1 = volume S1 - volume Delta :=
    measure_sdiff Delta_sub_S1 mD.nullMeasurableSet hD_ne_top
  have hC2_vol : volume C2 = volume S2 - volume Delta :=
    measure_sdiff Delta_sub_S2 mD.nullMeasurableSet hD_ne_top
  have hunion_sub : S0 ∪ C1 ∪ C2 ∪ B0 ∪ B1 ∪ B2 ⊆ interior K :=
    Set.union_subset (Set.union_subset (Set.union_subset (Set.union_subset
      (Set.union_subset hS0_sub hC1_sub) hC2_sub) hB0_sub) hB1_sub) hB2_sub
  have hunion_vol :
      volume (S0 ∪ C1 ∪ C2 ∪ B0 ∪ B1 ∪ B2) =
        volume S0 + volume C1 + volume C2 + volume B0 + volume B1 + volume B2 := by
    rw [measure_union (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
      (Disjoint.union_left d_S0_B2 d_C1_B2) d_C2_B2) d_B0_B2) d_B1_B2) mB2]
    rw [measure_union (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
      d_S0_B1 d_C1_B1) d_C2_B1) d_B0_B1) mB1]
    rw [measure_union (Disjoint.union_left (Disjoint.union_left d_S0_B0 d_C1_B0) d_C2_B0) mB0]
    rw [measure_union (Disjoint.union_left d_S0_C2 d_C1_C2) mC2]
    rw [measure_union d_S0_C1 mC1]
  have hsec_rad : ENNReal.ofReal (Real.pi * rad ^ 2 / 6) ≤ volume (sec0 rad) :=
    volume_sec0_ge (by norm_num [rad])
  have hsec_r : ENNReal.ofReal (Real.pi * r ^ 2 / 6) ≤ volume (sec0 r) :=
    volume_sec0_ge (by norm_num [r])
  have hD_le := volume_Delta_le
  have hD_le_S1 : volume Delta ≤ volume S1 := measure_mono Delta_sub_S1
  have hD_le_S2 : volume Delta ≤ volume S2 := measure_mono Delta_sub_S2
  have hC1_ge : ENNReal.ofReal (Real.pi * rad ^ 2 / 6) - ENNReal.ofReal (s ^ 2 * Real.sqrt 3 / 4) ≤ volume C1 := by
    rw [hC1_vol, volume_S1]
    exact tsub_le_tsub hsec_rad hD_le
  have hC2_ge : ENNReal.ofReal (Real.pi * rad ^ 2 / 6) - ENNReal.ofReal (s ^ 2 * Real.sqrt 3 / 4) ≤ volume C2 := by
    rw [hC2_vol, volume_S2]
    exact tsub_le_tsub hsec_rad hD_le
  have hS0_ge : ENNReal.ofReal (Real.pi * rad ^ 2 / 6) ≤ volume S0 := volume_S0 ▸ hsec_rad
  have hB0_ge : ENNReal.ofReal (Real.pi * r ^ 2 / 6) ≤ volume B0 := volume_B0 ▸ hsec_r
  have hB1_ge : ENNReal.ofReal (Real.pi * r ^ 2 / 6) ≤ volume B1 := volume_B1 ▸ hsec_r
  have hB2_ge : ENNReal.ofReal (Real.pi * r ^ 2 / 6) ≤ volume B2 := volume_B2 ▸ hsec_r
  have htri_nonneg : 0 ≤ s ^ 2 * Real.sqrt 3 / 4 := by norm_num [s]; positivity
  have hrad_sub : s ^ 2 * Real.sqrt 3 / 4 ≤ Real.pi * rad ^ 2 / 6 := by
    have hpi := Real.pi_gt_d4
    have h3 := sqrt3_lt
    norm_num [s, rad] at *
    linarith
  have hC1_ge' : ENNReal.ofReal (Real.pi * rad ^ 2 / 6 - s ^ 2 * Real.sqrt 3 / 4) ≤ volume C1 := by
    rwa [ENNReal.ofReal_sub _ htri_nonneg]
  have hC2_ge' : ENNReal.ofReal (Real.pi * rad ^ 2 / 6 - s ^ 2 * Real.sqrt 3 / 4) ≤ volume C2 := by
    rwa [ENNReal.ofReal_sub _ htri_nonneg]
  calc ENNReal.ofReal areaLo
      = ENNReal.ofReal (Real.pi * rad ^ 2 / 6) +
          ENNReal.ofReal (Real.pi * rad ^ 2 / 6 - s ^ 2 * Real.sqrt 3 / 4) +
          ENNReal.ofReal (Real.pi * rad ^ 2 / 6 - s ^ 2 * Real.sqrt 3 / 4) +
          ENNReal.ofReal (Real.pi * r ^ 2 / 6) +
          ENNReal.ofReal (Real.pi * r ^ 2 / 6) +
          ENNReal.ofReal (Real.pi * r ^ 2 / 6) := by
        rw [← ENNReal.ofReal_add (by positivity) (sub_nonneg.2 hrad_sub),
          ← ENNReal.ofReal_add (by positivity) (sub_nonneg.2 hrad_sub),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        unfold areaLo
        ring
    _ ≤ volume S0 + volume C1 + volume C2 + volume B0 + volume B1 + volume B2 := by
        gcongr
    _ = volume (S0 ∪ C1 ∪ C2 ∪ B0 ∪ B1 ∪ B2) := hunion_vol.symm
    _ ≤ volume (interior K) := measure_mono hunion_sub

/-! ### Section 5: Packing density lower bound and disproof -/

lemma K_subset_ball_two : K ⊆ Metric.ball (0 : Plane) 2 := by
  intro z hz
  have hz1 : dist z p1 ≤ rad := K_subset_closedBall_p1 hz
  have hp1 : ‖p1‖ < 1 / 2 := by
    rw [← sq_lt_sq₀ (norm_nonneg p1) (by norm_num), norm_sq_eq]
    simp only [p1, smul_ofLp, v1, pt_zero, pt_one, mul_zero, s]
    norm_num
  rw [Metric.mem_ball, dist_zero_right]
  calc ‖z‖ = ‖(z - p1) + p1‖ := by abel_nf
    _ ≤ ‖z - p1‖ + ‖p1‖ := norm_add_le _ _
    _ = dist z p1 + ‖p1‖ := by rw [dist_eq_norm]
    _ < rad + 1 / 2 := add_lt_add_of_le_of_lt hz1 hp1
    _ < 2 := by norm_num [rad]

lemma norm_shiftVec_lt_one : ‖shiftVec‖ < 1 := by
  rw [← sq_lt_sq₀ (norm_nonneg shiftVec) zero_le_one, norm_sq_eq]
  simp only [shiftVec, pt_zero, pt_one, cy]
  norm_num

lemma copy_subset_ball {R : ℝ} {b : Bool} {m n : ℤ} (hlat : ‖latVec m n‖ < R - 3) :
    copy b m n ⊆ Metric.ball (0 : Plane) R := by
  rintro _ ⟨z, hz, rfl⟩
  have hz2 : ‖z‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using K_subset_ball_two hz
  rw [Metric.mem_ball, dist_zero_right]
  cases b
  · simp only [isoCopy_false]
    calc ‖z + latVec m n‖ ≤ ‖z‖ + ‖latVec m n‖ := norm_add_le _ _
      _ < 2 + (R - 3) := add_lt_add hz2 hlat
      _ < R := by linarith
  · simp only [isoCopy_true]
    have hns : ‖shiftVec‖ < 1 := norm_shiftVec_lt_one
    calc ‖-z + (shiftVec + latVec m n)‖
        ≤ ‖-z‖ + ‖shiftVec + latVec m n‖ := norm_add_le _ _
      _ ≤ ‖z‖ + (‖shiftVec‖ + ‖latVec m n‖) := by
          rw [norm_neg]; exact add_le_add le_rfl (norm_add_le shiftVec (latVec m n))
      _ < 2 + (1 + (R - 3)) := add_lt_add hz2 (add_lt_add hns hlat)
      _ = R := by ring

noncomputable def cellIdx (R : ℝ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(⌈R⌉ + 1)) (⌈R⌉ + 1)) ×ˢ (Finset.Icc (-(⌈R⌉ + 1)) (⌈R⌉ + 1))).filter
    (fun p => ‖latVec p.1 p.2‖ < R - 3)

noncomputable def cellBox (m n : ℤ) : Set Plane :=
  { z : Plane | (m : ℝ) ≤ z.ofLp 0 ∧ z.ofLp 0 < (m : ℝ) + 1 ∧
    (n : ℝ) * dy ≤ z.ofLp 1 ∧ z.ofLp 1 < ((n : ℝ) + 1) * dy }

lemma volume_cellBox (m n : ℤ) : volume (cellBox m n) = ENNReal.ofReal dy := by
  have h1 : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have h2 : (n : ℝ) * dy ≤ ((n : ℝ) + 1) * dy := by
    have hdy : 0 ≤ dy := by norm_num [dy]
    nlinarith
  rw [cellBox, volume_box_Ico _ _ _ _ h1 h2]
  congr 1; ring

lemma coord_abs_le_norm (z : Plane) : |z.ofLp 0| ≤ ‖z‖ ∧ |z.ofLp 1| ≤ ‖z‖ := by
  have hsq : z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 = ‖z‖ ^ 2 := (norm_sq_eq z).symm
  constructor
  · rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs]
    nlinarith [sq_nonneg (z.ofLp 1)]
  · rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs]
    nlinarith [sq_nonneg (z.ofLp 0)]

lemma ball_sub_biUnion_cellBox {R : ℝ} (hR : 10 ≤ R) :
    Metric.ball (0 : Plane) (R - 5) ⊆ ⋃ p ∈ cellIdx R, cellBox p.1 p.2 := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hdy : 0 < dy := by norm_num [dy]
  let m : ℤ := ⌊z.ofLp 0⌋
  let n : ℤ := ⌊z.ofLp 1 / dy⌋
  have hm_le : (m : ℝ) ≤ z.ofLp 0 := Int.floor_le _
  have hm_lt : z.ofLp 0 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hn_le : (n : ℝ) * dy ≤ z.ofLp 1 := by
    have h := Int.floor_le (z.ofLp 1 / dy)
    exact (le_div_iff₀ hdy).1 h
  have hn_lt : z.ofLp 1 < ((n : ℝ) + 1) * dy :=
    (div_lt_iff₀ hdy).1 (Int.lt_floor_add_one (z.ofLp 1 / dy))
  have hdiff : ‖latVec m n - z‖ < 2 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), norm_sq_eq]
    simp only [sub_ofLp, latVec, pt_zero, pt_one]
    have hx : ((m : ℝ) - z.ofLp 0) ^ 2 ≤ 1 := by
      have : -1 ≤ (m : ℝ) - z.ofLp 0 ∧ (m : ℝ) - z.ofLp 0 ≤ 0 := ⟨by linarith, by linarith⟩
      nlinarith
    have hy : ((n : ℝ) * dy - z.ofLp 1) ^ 2 ≤ dy ^ 2 := by
      have : -dy ≤ (n : ℝ) * dy - z.ofLp 1 ∧ (n : ℝ) * dy - z.ofLp 1 ≤ 0 := ⟨by linarith, by linarith⟩
      nlinarith
    have hdy_bound : dy ^ 2 < 3 := by norm_num [dy]
    linarith
  have hlat : ‖latVec m n‖ < R - 3 := by
    calc ‖latVec m n‖ = ‖(latVec m n - z) + z‖ := by abel_nf
      _ ≤ ‖latVec m n - z‖ + ‖z‖ := norm_add_le _ _
      _ < 2 + (R - 5) := add_lt_add hdiff hz
      _ = R - 3 := by ring
  have hcoord := coord_abs_le_norm (latVec m n)
  have hm_abs : |(m : ℝ)| < R := by
    have h1 : |(m : ℝ)| ≤ ‖latVec m n‖ := by simpa [latVec] using hcoord.1
    linarith
  have hn_abs : |(n : ℝ)| < R := by
    have h1 : |(n : ℝ)| * dy < R - 3 := by
      have h2 : |(n : ℝ) * dy| ≤ ‖latVec m n‖ := by simpa [latVec] using hcoord.2
      rw [abs_mul, abs_of_pos hdy] at h2
      linarith
    have hdy1 : 1 ≤ dy := by norm_num [dy]
    nlinarith [abs_nonneg (n : ℝ)]
  have hceil : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
  have hm_mem : m ∈ Finset.Icc (-(⌈R⌉ + 1)) (⌈R⌉ + 1) := by
    rw [Finset.mem_Icc]
    have h1 : ((-(⌈R⌉ + 1) : ℤ) : ℝ) ≤ (m : ℝ) := by
      push_cast; linarith [neg_abs_le (m : ℝ), hm_abs]
    have h2 : (m : ℝ) ≤ ((⌈R⌉ + 1 : ℤ) : ℝ) := by
      push_cast; linarith [le_abs_self (m : ℝ), hm_abs]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hn_mem : n ∈ Finset.Icc (-(⌈R⌉ + 1)) (⌈R⌉ + 1) := by
    rw [Finset.mem_Icc]
    have h1 : ((-(⌈R⌉ + 1) : ℤ) : ℝ) ≤ (n : ℝ) := by
      push_cast; linarith [neg_abs_le (n : ℝ), hn_abs]
    have h2 : (n : ℝ) ≤ ((⌈R⌉ + 1 : ℤ) : ℝ) := by
      push_cast; linarith [le_abs_self (n : ℝ), hn_abs]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  refine Set.mem_iUnion₂.2 ⟨(m, n), ?_, ?_⟩
  · simp only [cellIdx, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hm_mem, hn_mem⟩, hlat⟩
  · exact ⟨hm_le, hm_lt, hn_le, hn_lt⟩

lemma volume_interior_copy (b : Bool) (m n : ℤ) :
    volume (interior (copy b m n)) = volume (interior K) := by
  have hK_meas : MeasurableSet (interior K) := isOpen_interior.measurableSet
  have hint : interior (isoCopy b m n '' K) = (isoCopy b m n).toHomeomorph '' interior K :=
    ((isoCopy b m n).toHomeomorph.image_interior K).symm
  rw [copy, hint]
  cases b
  · have himg : (isoCopy false m n).toHomeomorph '' interior K =
        (fun x : Plane => x + latVec m n) '' interior K := rfl
    rw [himg, volume_add_right_image (latVec m n) hK_meas]
  · have himg : (isoCopy true m n).toHomeomorph '' interior K =
        (fun x : Plane => x + (shiftVec + latVec m n)) '' ((LinearIsometryEquiv.neg ℝ) '' interior K) := by
      ext y
      simp only [Set.mem_image, lie_neg_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨-x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [himg, volume_add_right_image (shiftVec + latVec m n)
        (isOpen_linearIso_image (LinearIsometryEquiv.neg ℝ) isOpen_interior).measurableSet,
      volume_linearIso_image (LinearIsometryEquiv.neg ℝ) hK_meas]

lemma areaLo_gt : (72362 : ℝ) / 100000 < areaLo := by
  have hpi := Real.pi_gt_d4
  have h3 := sqrt3_lt
  unfold areaLo
  norm_num [rad, r, s] at *
  linarith

lemma ratio_ge_for_large_R {R : ℝ} (hR : 100000 ≤ R) :
    (923 : ℝ) / 1000 ≤
      (volume ((⋃ A ∈ packing, A) ∩ Metric.ball (0 : Plane) R)).toReal /
        (volume (Metric.ball (0 : Plane) R)).toReal := by
  have hRpos : 0 < R := by linarith
  have hR10 : 10 ≤ R := by linarith
  have hR5 : 0 ≤ R - 5 := by linarith
  have hball_sub := ball_sub_biUnion_cellBox hR10
  have hcov_vol : ENNReal.ofReal (Real.pi * (R - 5) ^ 2) ≤
      ((cellIdx R).card : ENNReal) * ENNReal.ofReal dy := by
    calc ENNReal.ofReal (Real.pi * (R - 5) ^ 2)
        = volume (Metric.ball (0 : Plane) (R - 5)) := (volume_ball_plane 0 hR5).symm
      _ ≤ volume (⋃ p ∈ cellIdx R, cellBox p.1 p.2) := measure_mono hball_sub
      _ ≤ ∑ p ∈ cellIdx R, volume (cellBox p.1 p.2) := measure_biUnion_finset_le _ _
      _ = ∑ _p ∈ cellIdx R, ENNReal.ofReal dy := by
          refine Finset.sum_congr rfl (fun p _ => volume_cellBox p.1 p.2)
      _ = ((cellIdx R).card : ENNReal) * ENNReal.ofReal dy := by simp
  let T_idx : Finset (Bool × ℤ × ℤ) := Finset.univ ×ˢ cellIdx R
  have hdisj : Set.PairwiseDisjoint (T_idx : Set (Bool × ℤ × ℤ))
      (fun i => interior (copy i.1 i.2.1 i.2.2)) :=
    fun _ _ _ _ hne => copy_pairwise_disjoint_interior hne
  have hsub : (⋃ i ∈ T_idx, interior (copy i.1 i.2.1 i.2.2)) ⊆
      (⋃ A ∈ packing, A) ∩ Metric.ball (0 : Plane) R := by
    intro z hz
    rcases Set.mem_iUnion₂.1 hz with ⟨⟨b, m, n⟩, hi, hz_int⟩
    have hp : (m, n) ∈ cellIdx R := (Finset.mem_product.1 hi).2
    have hlat : ‖latVec m n‖ < R - 3 := (Finset.mem_filter.1 hp).2
    have hz_copy : z ∈ copy b m n := interior_subset hz_int
    refine ⟨Set.mem_iUnion₂.2 ⟨copy b m n, ⟨(b, m, n), rfl⟩, hz_copy⟩,
      copy_subset_ball hlat hz_copy⟩
  have hpack_vol : (T_idx.card : ENNReal) * ENNReal.ofReal areaLo ≤
      volume ((⋃ A ∈ packing, A) ∩ Metric.ball (0 : Plane) R) := by
    calc (T_idx.card : ENNReal) * ENNReal.ofReal areaLo
        = ∑ _i ∈ T_idx, ENNReal.ofReal areaLo := by simp
      _ ≤ ∑ i ∈ T_idx, volume (interior (copy i.1 i.2.1 i.2.2)) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [volume_interior_copy]
          exact volume_interior_K_ge
      _ = volume (⋃ i ∈ T_idx, interior (copy i.1 i.2.1 i.2.2)) :=
          (measure_biUnion_finset hdisj (fun _ _ => isOpen_interior.measurableSet)).symm
      _ ≤ volume ((⋃ A ∈ packing, A) ∩ Metric.ball (0 : Plane) R) := measure_mono hsub
  have hdy_pos : 0 < dy := by norm_num [dy]
  have harea_pos : 0 < areaLo := areaLo_pos
  have hcov_real : Real.pi * (R - 5) ^ 2 ≤ ((cellIdx R).card : ℝ) * dy := by
    have hne : ((cellIdx R).card : ENNReal) * ENNReal.ofReal dy ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    have hto := ENNReal.toReal_mono hne hcov_vol
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hdy_pos.le] at hto
    exact hto
  have hpack_real : (T_idx.card : ℝ) * areaLo ≤
      (volume ((⋃ A ∈ packing, A) ∩ Metric.ball (0 : Plane) R)).toReal := by
    have hne : volume ((⋃ A ∈ packing, A) ∩ Metric.ball (0 : Plane) R) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_ball_lt_top).ne
    have hto := ENNReal.toReal_mono hne hpack_vol
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal harea_pos.le] at hto
    exact hto
  have hcard : (T_idx.card : ℝ) = 2 * ((cellIdx R).card : ℝ) := by
    simp only [T_idx, Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.cast_mul,
      Nat.cast_ofNat]
  rw [hcard] at hpack_real
  have hball_real : (volume (Metric.ball (0 : Plane) R)).toReal = Real.pi * R ^ 2 := by
    rw [volume_ball_plane 0 hRpos.le, ENNReal.toReal_ofReal (by positivity)]
  rw [hball_real]
  have hden_pos : 0 < Real.pi * R ^ 2 := by positivity
  rw [le_div_iff₀ hden_pos]
  have hcard_ge : Real.pi * (R - 5) ^ 2 / dy ≤ ((cellIdx R).card : ℝ) :=
    (div_le_iff₀ hdy_pos).2 hcov_real
  have hchain : 2 * areaLo * (Real.pi * (R - 5) ^ 2 / dy) ≤
      (volume ((⋃ A ∈ packing, A) ∩ Metric.ball (0 : Plane) R)).toReal := by
    calc 2 * areaLo * (Real.pi * (R - 5) ^ 2 / dy)
        ≤ 2 * areaLo * ((cellIdx R).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard_ge (by positivity)
      _ = 2 * ((cellIdx R).card : ℝ) * areaLo := by ring
      _ ≤ (volume ((⋃ A ∈ packing, A) ∩ Metric.ball (0 : Plane) R)).toReal := hpack_real
  have hR_bound : (99995 : ℝ) / 100000 * R ≤ R - 5 := by linarith
  have hR_sq : ((99995 : ℝ) / 100000) ^ 2 * R ^ 2 ≤ (R - 5) ^ 2 := by nlinarith
  have harea_gt := areaLo_gt
  have hnum_bound : (923 : ℝ) / 1000 * (Real.pi * R ^ 2) ≤
      2 * areaLo * (Real.pi * (R - 5) ^ 2 / dy) := by
    have h1 : (923 : ℝ) / 1000 ≤ (2 * (72362 / 100000) / dy) * ((99995 : ℝ) / 100000) ^ 2 := by
      norm_num [dy]
    have h2 : (923 : ℝ) / 1000 * (Real.pi * R ^ 2) ≤
        (2 * (72362 / 100000) / dy) * ((99995 : ℝ) / 100000) ^ 2 * (Real.pi * R ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (2 * (72362 / 100000) / dy) * ((99995 : ℝ) / 100000) ^ 2 * (Real.pi * R ^ 2) =
        2 * (72362 / 100000) * (Real.pi * (((99995 : ℝ) / 100000) ^ 2 * R ^ 2) / dy) := by ring
    have h4 : 2 * (72362 / 100000) * (Real.pi * (((99995 : ℝ) / 100000) ^ 2 * R ^ 2) / dy) ≤
        2 * areaLo * (Real.pi * (R - 5) ^ 2 / dy) := by
      refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR_sq Real.pi_pos.le) hdy_pos.le
    linarith
  linarith

lemma upperDensity_packing_ge : (923 : ℝ) / 1000 ≤ upperDensity packing := by
  unfold upperDensity
  refine Filter.le_limsup_of_le ?_ ?_
  · exact Filter.isBoundedUnder_of ⟨1, fun R => ratio_le_one packing R⟩
  · intro b hb
    have hge : ∀ᶠ R : ℝ in Filter.atTop,
        (923 : ℝ) / 1000 ≤
          (volume ((⋃ A ∈ packing, A) ∩ Metric.ball (0 : Plane) R)).toReal /
            (volume (Metric.ball (0 : Plane) R)).toReal :=
      Filter.eventually_atTop.2 ⟨100000, fun _ hR => ratio_ge_for_large_R hR⟩
    obtain ⟨R, h1, h2⟩ := (hge.and hb).exists
    exact le_trans h1 h2

end OMA.Disproof_oeis_a399456

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a399456.main) := by
  intro hmain
  have h1 : OMA.S_oeis_a399456.resnikoffDensity < 923 / 1000 :=
    OMA.Disproof_oeis_a399456.resnikoffDensity_lt
  have h2 : (923 : ℝ) / 1000 ≤ OMA.S_oeis_a399456.upperDensity OMA.Disproof_oeis_a399456.packing :=
    OMA.Disproof_oeis_a399456.upperDensity_packing_ge
  have h3 : OMA.S_oeis_a399456.upperDensity OMA.Disproof_oeis_a399456.packing ≤
      OMA.S_oeis_a399456.packingDensity OMA.Disproof_oeis_a399456.K := by
    unfold OMA.S_oeis_a399456.packingDensity
    exact le_csSup (OMA.Disproof_oeis_a399456.bddAbove_packingDensity _)
      ⟨OMA.Disproof_oeis_a399456.packing, OMA.Disproof_oeis_a399456.packing_isCongruent, rfl⟩
  have h4 : OMA.S_oeis_a399456.packingDensity OMA.Disproof_oeis_a399456.K ≤
      OMA.S_oeis_a399456.maxConstantWidthPackingDensity := by
    unfold OMA.S_oeis_a399456.maxConstantWidthPackingDensity
    exact le_csSup OMA.Disproof_oeis_a399456.bddAbove_maxConstantWidth
      ⟨OMA.Disproof_oeis_a399456.K, OMA.Disproof_oeis_a399456.K_isConstantWidth, rfl⟩
  have h5 : OMA.S_oeis_a399456.maxConstantWidthPackingDensity =
      OMA.S_oeis_a399456.resnikoffDensity := hmain
  linarith
