import OMAReductions.R_wp_turan_s_brick_factory_problem_R1

-- Step H1 of reduction wp-turan-s-brick-factory-problem.R1 (reductions/wp-turan-s-brick-factory-problem.R1.lean)
-- Credit: @julianibarz

open OMA.S_wp_turan_s_brick_factory_problem Set

namespace OMA.H1Proof

lemma dist_sq_affine_comb (p a b : P) (t : ℝ) :
    (dist ((1 - t) • a + t • b) p) ^ 2 =
      (1 - t) * (dist a p) ^ 2 + t * (dist b p) ^ 2 - t * (1 - t) * (dist a b) ^ 2 := by
  have hsq : ∀ x y : P, (dist x y) ^ 2 =
      (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
    intro x y
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.dist_eq]
  rw [hsq, hsq, hsq, hsq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma dist_convex_lt_of_sphere {p a b : P} {r t : ℝ}
    (ha : dist a p = r) (hb : dist b p = r) (hab : a ≠ b) (ht0 : 0 < t) (ht1 : t < 1) :
    dist ((1 - t) • a + t • b) p < r := by
  have hr : 0 < r := by
    have hpos : 0 < dist a b := dist_pos.mpr hab
    have htri : dist a b ≤ dist a p + dist b p := dist_triangle_right a b p
    linarith
  have hcomb : (dist ((1 - t) • a + t • b) p) ^ 2 < r ^ 2 := by
    rw [dist_sq_affine_comb, ha, hb]
    have hpos : 0 < (dist a b) ^ 2 := sq_pos_of_pos (dist_pos.mpr hab)
    have ht_prod : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
    nlinarith
  nlinarith [dist_nonneg (x := (1 - t) • a + t • b) (y := p)]

lemma dist_convex_le_of_sphere {p a b : P} {r t : ℝ}
    (ha : dist a p = r) (hb : dist b p = r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist ((1 - t) • a + t • b) p ≤ r := by
  have hr : 0 ≤ r := by rw [← ha]; exact dist_nonneg
  have hcomb : (dist ((1 - t) • a + t • b) p) ^ 2 ≤ r ^ 2 := by
    rw [dist_sq_affine_comb, ha, hb]
    have hnn : 0 ≤ t * (1 - t) * (dist a b) ^ 2 := by positivity
    nlinarith
  nlinarith [dist_nonneg (x := (1 - t) • a + t • b) (y := p)]

/-- Two chords of a circle with 4 pairwise distinct endpoints intersect in at most one point. -/
lemma segment_inter_subsingleton_of_sphere {p a1 b1 a2 b2 : P} {r : ℝ}
    (ha1 : dist a1 p = r) (hb1 : dist b1 p = r) (ha2 : dist a2 p = r)
    (h12 : a1 ≠ b1) (h13 : a1 ≠ a2) (h23 : b1 ≠ a2) :
    (segment ℝ a1 b1 ∩ segment ℝ a2 b2).Subsingleton := by
  rintro q1 ⟨hq11, hq12⟩ q2 ⟨hq21, hq22⟩
  by_contra hne
  rw [segment_eq_image] at hq11 hq12 hq21 hq22
  rcases hq11 with ⟨s1, _, hs1⟩
  rcases hq12 with ⟨t1, _, ht1⟩
  rcases hq21 with ⟨s2, _, hs2⟩
  rcases hq22 with ⟨t2, _, ht2⟩
  have hts : t1 ≠ t2 := by
    intro h; subst h; exact hne (ht1.symm.trans ht2)
  have hdiff : t2 - t1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hts)
  let c : ℝ := (s2 - s1) / (t2 - t1)
  let u : ℝ := s1 - t1 * c
  have ha2_comb : (1 - u) • a1 + u • b1 = a2 := by
    have heq1 : (1 - s1) • a1 + s1 • b1 = (1 - t1) • a2 + t1 • b2 := hs1.trans ht1.symm
    have heq2 : (1 - s2) • a1 + s2 • b1 = (1 - t2) • a2 + t2 • b2 := hs2.trans ht2.symm
    ext k
    have h1k := congrArg (fun v : P => v.ofLp k) heq1
    have h2k := congrArg (fun v : P => v.ofLp k) heq2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1k h2k ⊢
    dsimp only [u, c]
    field_simp [hdiff]
    linear_combination t2 * h1k - t1 * h2k
  have hsq := dist_sq_affine_comb p a1 b1 u
  rw [ha2_comb, ha1, hb1, ha2] at hsq
  have hprod : u * (1 - u) * (dist a1 b1) ^ 2 = 0 := by linarith
  have hd_pos : (dist a1 b1) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (dist_pos.mpr h12))
  have hu01 : u * (1 - u) = 0 := (mul_eq_zero.mp hprod).resolve_right hd_pos
  rcases mul_eq_zero.mp hu01 with hu0 | hu1
  · rw [hu0] at ha2_comb; simp at ha2_comb; exact h13 ha2_comb
  · have hu1' : u = 1 := by linarith
    rw [hu1'] at ha2_comb
    simp at ha2_comb
    exact h23 ha2_comb

/-- 4-point circle chord lemma: for four pairwise distinct points on a circle, at least one of the
two chord pairings `(a1, b1), (a2, b2)` or `(a1, b2), (a2, b1)` consists of disjoint segments. -/
lemma chord_disjoint_of_sphere {p a1 b1 a2 b2 : P} {r : ℝ}
    (ha1 : dist a1 p = r) (hb1 : dist b1 p = r) (ha2 : dist a2 p = r) (hb2 : dist b2 p = r)
    (h12 : a1 ≠ b1) (h13 : a1 ≠ a2) (h14 : a1 ≠ b2)
    (h23 : b1 ≠ a2) (h24 : b1 ≠ b2) (h34 : a2 ≠ b2) :
    Disjoint (segment ℝ a1 b1) (segment ℝ a2 b2) ∨
    Disjoint (segment ℝ a1 b2) (segment ℝ a2 b1) := by
  by_contra hboth
  rw [not_or, Set.not_disjoint_iff, Set.not_disjoint_iff] at hboth
  rcases hboth with ⟨⟨q, hq1, hq2⟩, ⟨q', hq1', hq2'⟩⟩
  rw [segment_eq_image] at hq1 hq2 hq1' hq2'
  rcases hq1 with ⟨s, ⟨hs0, hs1⟩, hqs⟩
  rcases hq2 with ⟨t, ⟨ht0, ht1⟩, hqt⟩
  rcases hq1' with ⟨s', ⟨hs'0, hs'1⟩, hqs'⟩
  rcases hq2' with ⟨t', ⟨ht'0, ht'1⟩, hqt'⟩
  have strict_param : ∀ {x y z w : P} {u v : ℝ},
      dist x p = r → dist y p = r → dist z p = r → dist w p = r →
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
      (1 - u) • x + u • y = (1 - v) • z + v • w →
      0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 := by
    intro x y z w u v hx hy hz hw hxy hxz hxw hyz hyw hzw hu0 hu1 hv0 hv1 heq
    have hu0' : 0 < u := by
      rcases eq_or_lt_of_le hu0 with rfl | hlt
      · exfalso
        simp only [sub_zero, one_smul, zero_smul, add_zero] at heq
        rcases eq_or_lt_of_le hv0 with rfl | hv0'
        · simp at heq; exact hxz heq
        · rcases eq_or_lt_of_le hv1 with rfl | hv1'
          · simp at heq; exact hxw heq
          · have := dist_convex_lt_of_sphere hz hw hzw hv0' hv1'
            rw [← heq, hx] at this; exact lt_irrefl r this
      · exact hlt
    have hu1' : u < 1 := by
      rcases eq_or_lt_of_le hu1 with rfl | hlt
      · exfalso
        simp only [sub_self, zero_smul, one_smul, zero_add] at heq
        rcases eq_or_lt_of_le hv0 with rfl | hv0'
        · simp at heq; exact hyz heq
        · rcases eq_or_lt_of_le hv1 with rfl | hv1'
          · simp at heq; exact hyw heq
          · have := dist_convex_lt_of_sphere hz hw hzw hv0' hv1'
            rw [← heq, hy] at this; exact lt_irrefl r this
      · exact hlt
    have hv0' : 0 < v := by
      rcases eq_or_lt_of_le hv0 with rfl | hlt
      · exfalso
        simp only [sub_zero, one_smul, zero_smul, add_zero] at heq
        have := dist_convex_lt_of_sphere hx hy hxy hu0' hu1'
        rw [heq, hz] at this; exact lt_irrefl r this
      · exact hlt
    have hv1' : v < 1 := by
      rcases eq_or_lt_of_le hv1 with rfl | hlt
      · exfalso
        simp only [sub_self, zero_smul, one_smul, zero_add] at heq
        have := dist_convex_lt_of_sphere hx hy hxy hu0' hu1'
        rw [heq, hw] at this; exact lt_irrefl r this
      · exact hlt
    exact ⟨hu0', hu1', hv0', hv1'⟩
  have hq_eq : (1 - s) • a1 + s • b1 = (1 - t) • a2 + t • b2 := hqs.trans hqt.symm
  have hq'_eq : (1 - s') • a1 + s' • b2 = (1 - t') • a2 + t' • b1 := hqs'.trans hqt'.symm
  obtain ⟨hs0', hs1', ht0', ht1'⟩ :=
    strict_param ha1 hb1 ha2 hb2 h12 h13 h14 h23 h24 h34 hs0 hs1 ht0 ht1 hq_eq
  obtain ⟨hs'0', hs'1', ht'0', ht'1'⟩ :=
    strict_param ha1 hb2 ha2 hb1 h14 h13 h12 h34.symm h24.symm h23.symm
      hs'0 hs'1 ht'0 ht'1 hq'_eq
  let α : ℝ := s' * (1 - s) + t * (1 - s')
  let β : ℝ := s' * s - t * t'
  let γ : ℝ := s' * (1 - t) + t * (1 - t')
  have hα : 0 < α := by dsimp only [α]; nlinarith
  have hγ : 0 < γ := by dsimp only [γ]; nlinarith
  have hsum : α + β = γ := by dsimp only [α, β, γ]; ring
  have hlin : α • a1 + β • b1 = γ • a2 := by
    have h1 := congrArg (fun v : P => s' • v) hq_eq
    have h2 := congrArg (fun v : P => t • v) hq'_eq
    ext k
    have h1k := congrArg (fun v : P => v.ofLp k) h1
    have h2k := congrArg (fun v : P => v.ofLp k) h2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1k h2k ⊢
    dsimp only [α, β, γ]
    linarith
  rcases lt_trichotomy β 0 with hβ | hβ | hβ
  · have hcomb : (1 - (-β) / α) • a2 + ((-β) / α) • b1 = a1 := by
      have h1 : 1 - (-β) / α = γ / α := by
        rw [one_sub_div (ne_of_gt hα)]
        exact congrArg (· / α) (by linarith)
      rw [h1]
      ext k
      have hk := congrArg (fun v : P => v.ofLp k) hlin
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
      field_simp [ne_of_gt hα]
      linarith
    have hlt := dist_convex_lt_of_sphere (t := (-β) / α) ha2 hb1 h23.symm
      (div_pos (by linarith) hα) (by rw [div_lt_one hα]; linarith)
    rw [hcomb, ha1] at hlt
    exact lt_irrefl r hlt
  · have hαγ : α = γ := by linarith
    rw [hβ, zero_smul, add_zero, hαγ] at hlin
    exact h13 (smul_right_injective P (ne_of_gt hγ) hlin)
  · have hcomb : (1 - β / γ) • a1 + (β / γ) • b1 = a2 := by
      have h1 : 1 - β / γ = α / γ := by
        rw [one_sub_div (ne_of_gt hγ)]
        exact congrArg (· / γ) (by linarith)
      rw [h1]
      ext k
      have hk := congrArg (fun v : P => v.ofLp k) hlin
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
      field_simp [ne_of_gt hγ]
      linarith
    have hlt := dist_convex_lt_of_sphere (t := β / γ) ha1 hb1 h12
      (div_pos hβ hγ) (by rw [div_lt_one hγ]; linarith)
    rw [hcomb, ha2] at hlt
    exact lt_irrefl r hlt

/-- First entry time and last exit time of an arc through a ball around an interior point `p`. -/
lemma exists_entry_exit_ball {x y p : P} {r : ℝ} (hr : 0 < r)
    (γ : Path x y) (t0 : unitInterval) (ht0 : γ t0 = p)
    (hx : r < dist x p) (hy : r < dist y p) :
    ∃ s1 s2 : unitInterval,
      0 < (s1 : ℝ) ∧ s1 < t0 ∧ t0 < s2 ∧ (s2 : ℝ) < 1 ∧
      dist (γ s1) p = r ∧ dist (γ s2) p = r ∧
      (∀ t : unitInterval, t < s1 → r < dist (γ t) p) ∧
      (∀ t : unitInterval, s2 < t → r < dist (γ t) p) := by
  have hcont : Continuous fun t : unitInterval => dist (γ t) p :=
    γ.continuous.dist continuous_const
  -- Entry time s1
  let S1 : Set unitInterval := {t | t ≤ t0 ∧ dist (γ t) p ≤ r}
  have hS1_closed : IsClosed S1 :=
    isClosed_Iic.inter (isClosed_le hcont continuous_const)
  have hS1_compact : IsCompact S1 := hS1_closed.isCompact
  have hS1_ne : S1.Nonempty := ⟨t0, le_rfl, by rw [ht0, dist_self]; linarith⟩
  obtain ⟨s1, hs1_mem, hs1_min⟩ := hS1_compact.exists_isLeast hS1_ne
  have hs1_gt0 : 0 < (s1 : ℝ) := by
    refine lt_of_le_of_ne s1.2.1 ?_
    intro h0
    have hs1_0 : s1 = 0 := Subtype.ext h0.symm
    have hle := hs1_mem.2
    rw [hs1_0, γ.source] at hle
    linarith
  have hs1_dist : dist (γ s1) p = r := by
    refine le_antisymm hs1_mem.2 ?_
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen {t : unitInterval | dist (γ t) p < r} :=
      isOpen_lt hcont continuous_const
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen s1 hlt
    let δ : ℝ := min ((s1 : ℝ) / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    let t' : unitInterval := ⟨(s1 : ℝ) - δ,
      ⟨by have : δ ≤ (s1 : ℝ) / 2 := min_le_left _ _; linarith,
       by linarith [s1.2.2]⟩⟩
    have ht'_lt : t' < s1 := show (s1 : ℝ) - δ < (s1 : ℝ) by linarith
    have ht'_ball : t' ∈ Metric.ball s1 ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have : δ ≤ ε / 2 := min_le_right _ _
      show |((s1 : ℝ) - δ) - (s1 : ℝ)| < ε
      rw [show ((s1 : ℝ) - δ) - (s1 : ℝ) = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      linarith
    have ht'_dist : dist (γ t') p < r := hball ht'_ball
    have ht'_mem : t' ∈ S1 := ⟨le_trans (le_of_lt ht'_lt) hs1_mem.1, le_of_lt ht'_dist⟩
    exact not_lt_of_ge (hs1_min ht'_mem) ht'_lt
  have hs1_lt_t0 : s1 < t0 := by
    refine lt_of_le_of_ne hs1_mem.1 ?_
    intro h
    rw [h, ht0, dist_self] at hs1_dist
    linarith
  -- Exit time s2
  let S2 : Set unitInterval := {t | t0 ≤ t ∧ dist (γ t) p ≤ r}
  have hS2_closed : IsClosed S2 :=
    isClosed_Ici.inter (isClosed_le hcont continuous_const)
  have hS2_compact : IsCompact S2 := hS2_closed.isCompact
  have hS2_ne : S2.Nonempty := ⟨t0, le_rfl, by rw [ht0, dist_self]; linarith⟩
  obtain ⟨s2, hs2_mem, hs2_max⟩ := hS2_compact.exists_isGreatest hS2_ne
  have hs2_lt1 : (s2 : ℝ) < 1 := by
    refine lt_of_le_of_ne s2.2.2 ?_
    intro h1
    have hs2_1 : s2 = 1 := Subtype.ext h1
    have hle := hs2_mem.2
    rw [hs2_1, γ.target] at hle
    linarith
  have hs2_dist : dist (γ s2) p = r := by
    refine le_antisymm hs2_mem.2 ?_
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen {t : unitInterval | dist (γ t) p < r} :=
      isOpen_lt hcont continuous_const
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen s2 hlt
    let δ : ℝ := min ((1 - (s2 : ℝ)) / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    let t' : unitInterval := ⟨(s2 : ℝ) + δ,
      ⟨by linarith [s2.2.1],
       by have : δ ≤ (1 - (s2 : ℝ)) / 2 := min_le_left _ _; linarith⟩⟩
    have ht'_gt : s2 < t' := show (s2 : ℝ) < (s2 : ℝ) + δ by linarith
    have ht'_ball : t' ∈ Metric.ball s2 ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have : δ ≤ ε / 2 := min_le_right _ _
      show |((s2 : ℝ) + δ) - (s2 : ℝ)| < ε
      rw [show ((s2 : ℝ) + δ) - (s2 : ℝ) = δ by ring, abs_of_pos hδ_pos]
      linarith
    have ht'_dist : dist (γ t') p < r := hball ht'_ball
    have ht'_mem : t' ∈ S2 := ⟨le_trans hs2_mem.1 (le_of_lt ht'_gt), le_of_lt ht'_dist⟩
    exact not_lt_of_ge (hs2_max ht'_mem) ht'_gt
  have ht0_lt_s2 : t0 < s2 := by
    refine lt_of_le_of_ne hs2_mem.1 ?_
    intro h
    rw [← h, ht0, dist_self] at hs2_dist
    linarith
  refine ⟨s1, s2, hs1_gt0, hs1_lt_t0, ht0_lt_s2, hs2_lt1, hs1_dist, hs2_dist, ?_, ?_⟩
  · intro t ht
    by_contra hle
    push Not at hle
    have hmem : t ∈ S1 := ⟨le_trans (le_of_lt ht) hs1_mem.1, hle⟩
    exact not_lt_of_ge (hs1_min hmem) ht
  · intro t ht
    by_contra hle
    push Not at hle
    have hmem : t ∈ S2 := ⟨le_trans hs2_mem.1 (le_of_lt ht), hle⟩
    exact not_lt_of_ge (hs2_max hmem) ht

/-- Splice prefix of `γ1` up to `s1`, straight segment `[γ1 s1, γ2 s2]`, and suffix of `γ2` from `s2`. -/
noncomputable def splicePath {x1 y1 x2 y2 : P} (γ1 : Path x1 y1) (s1 : unitInterval)
    (γ2 : Path x2 y2) (s2 : unitInterval) : Path x1 y2 :=
  let p1 : Path x1 (γ1 s1) := {
    toFun := fun t => γ1 ⟨(t : ℝ) * (s1 : ℝ),
      ⟨mul_nonneg t.2.1 s1.2.1, by nlinarith [t.2.1, t.2.2, s1.2.1, s1.2.2]⟩⟩
    continuous_toFun := γ1.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)
    source' := by
      convert γ1.source using 1
      congr 1; apply Subtype.ext; simp
    target' := by
      congr 1; apply Subtype.ext; simp
  }
  let p2 : Path (γ1 s1) (γ2 s2) := {
    toFun := fun t => (1 - (t : ℝ)) • γ1 s1 + (t : ℝ) • γ2 s2
    continuous_toFun :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    source' := by simp
    target' := by simp
  }
  let p3 : Path (γ2 s2) y2 := {
    toFun := fun t => γ2 ⟨(s2 : ℝ) + (t : ℝ) * (1 - (s2 : ℝ)),
      ⟨by nlinarith [t.2.1, s2.2.1, s2.2.2], by nlinarith [t.2.2, s2.2.2]⟩⟩
    continuous_toFun := γ2.continuous.comp
      (Continuous.subtype_mk
        (continuous_const.add (continuous_subtype_val.mul continuous_const)) _)
    source' := by
      congr 1; apply Subtype.ext; simp
    target' := by
      convert γ2.target using 1
      congr 1; apply Subtype.ext; simp
  }
  (p1.trans p2).trans p3

lemma splicePath_lt_quarter {x1 y1 x2 y2 : P} (γ1 : Path x1 y1) (s1 : unitInterval)
    (γ2 : Path x2 y2) (s2 : unitInterval) (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 4) :
    splicePath γ1 s1 γ2 s2 t =
      γ1 ⟨4 * (t : ℝ) * (s1 : ℝ),
        ⟨by nlinarith [t.2.1, s1.2.1], by nlinarith [t.2.1, s1.2.1, s1.2.2]⟩⟩ := by
  dsimp only [splicePath]
  have h1 : (t : ℝ) ≤ 1 / 2 := by linarith
  rw [Path.trans_apply, dif_pos h1]
  have h2 : (⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩ : unitInterval).val ≤ 1 / 2 := by
    change 2 * (t : ℝ) ≤ 1 / 2; linarith
  rw [Path.trans_apply, dif_pos h2]
  show γ1 _ = γ1 _
  congr 1
  apply Subtype.ext
  change 2 * (2 * (t : ℝ)) * (s1 : ℝ) = 4 * (t : ℝ) * (s1 : ℝ)
  ring

lemma splicePath_mid {x1 y1 x2 y2 : P} (γ1 : Path x1 y1) (s1 : unitInterval)
    (γ2 : Path x2 y2) (s2 : unitInterval) (t : unitInterval)
    (ht1 : 1 / 4 ≤ (t : ℝ)) (ht2 : (t : ℝ) ≤ 1 / 2) :
    splicePath γ1 s1 γ2 s2 t =
      (1 - (4 * (t : ℝ) - 1)) • γ1 s1 + (4 * (t : ℝ) - 1) • γ2 s2 := by
  rcases eq_or_lt_of_le ht1 with h14 | h14
  · rw [splicePath_lt_quarter γ1 s1 γ2 s2 t (le_of_eq h14.symm)]
    have hs : (⟨4 * (t : ℝ) * (s1 : ℝ),
        ⟨by nlinarith [t.2.1, s1.2.1], by nlinarith [t.2.1, s1.2.1, s1.2.2]⟩⟩ : unitInterval) = s1 :=
      Subtype.ext (show 4 * (t : ℝ) * (s1 : ℝ) = (s1 : ℝ) by rw [← h14]; ring)
    rw [hs, ← h14]
    norm_num
  · dsimp only [splicePath]
    rw [Path.trans_apply, dif_pos ht2]
    have h2 : ¬ ((⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩ : unitInterval).val ≤ 1 / 2) := by
      change ¬ (2 * (t : ℝ) ≤ 1 / 2); linarith
    rw [Path.trans_apply, dif_neg h2]
    show (1 - (2 * (2 * (t : ℝ)) - 1)) • γ1 s1 + (2 * (2 * (t : ℝ)) - 1) • γ2 s2 = _
    have : 2 * (2 * (t : ℝ)) - 1 = 4 * (t : ℝ) - 1 := by ring
    rw [this]

lemma splicePath_gt_half {x1 y1 x2 y2 : P} (γ1 : Path x1 y1) (s1 : unitInterval)
    (γ2 : Path x2 y2) (s2 : unitInterval) (t : unitInterval) (ht : 1 / 2 < (t : ℝ)) :
    splicePath γ1 s1 γ2 s2 t =
      γ2 ⟨(s2 : ℝ) + (2 * (t : ℝ) - 1) * (1 - (s2 : ℝ)),
        ⟨by nlinarith [s2.2.1, s2.2.2], by nlinarith [t.2.2, s2.2.2]⟩⟩ := by
  dsimp only [splicePath]
  rw [Path.trans_apply, dif_neg (not_le.mpr ht)]
  rfl

lemma splicePath_image_Ioo {x1 y1 x2 y2 : P} (γ1 : Path x1 y1) (s1 : unitInterval)
    (γ2 : Path x2 y2) (s2 : unitInterval) (hs1 : 0 < (s1 : ℝ)) (hs2 : (s2 : ℝ) < 1) :
    (splicePath γ1 s1 γ2 s2) '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} ⊆
      (γ1 '' {t : unitInterval | 0 < (t : ℝ) ∧ t < s1}) ∪
      segment ℝ (γ1 s1) (γ2 s2) ∪
      (γ2 '' {t : unitInterval | s2 < t ∧ (t : ℝ) < 1}) := by
  rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩
  by_cases h14 : (t : ℝ) < 1 / 4
  · left; left
    rw [splicePath_lt_quarter γ1 s1 γ2 s2 t (le_of_lt h14)]
    refine ⟨⟨4 * (t : ℝ) * (s1 : ℝ),
      ⟨by nlinarith [t.2.1, s1.2.1], by nlinarith [s1.2.2]⟩⟩, ⟨?_, ?_⟩, rfl⟩
    · show (0 : ℝ) < 4 * (t : ℝ) * (s1 : ℝ); nlinarith
    · show 4 * (t : ℝ) * (s1 : ℝ) < (s1 : ℝ); nlinarith
  · by_cases h12 : (t : ℝ) ≤ 1 / 2
    · left; right
      rw [splicePath_mid γ1 s1 γ2 s2 t (not_lt.mp h14) h12, segment_eq_image]
      refine ⟨4 * (t : ℝ) - 1, ⟨by linarith, by linarith⟩, rfl⟩
    · right
      rw [splicePath_gt_half γ1 s1 γ2 s2 t (not_le.mp h12)]
      refine ⟨⟨(s2 : ℝ) + (2 * (t : ℝ) - 1) * (1 - (s2 : ℝ)),
        ⟨by nlinarith [s2.2.1, s2.2.2], by nlinarith [s2.2.2]⟩⟩, ⟨?_, ?_⟩, rfl⟩
      · show (s2 : ℝ) < (s2 : ℝ) + (2 * (t : ℝ) - 1) * (1 - (s2 : ℝ)); nlinarith
      · show (s2 : ℝ) + (2 * (t : ℝ) - 1) * (1 - (s2 : ℝ)) < 1; nlinarith

lemma splicePath_self_inter_finite {x1 y1 x2 y2 p : P} {r : ℝ}
    (γ1 : Path x1 y1) (hγ1 : Function.Injective γ1) (s1 : unitInterval) (hs1 : 0 < (s1 : ℝ))
    (γ2 : Path x2 y2) (hγ2 : Function.Injective γ2) (s2 : unitInterval) (hs2 : (s2 : ℝ) < 1)
    (ha : dist (γ1 s1) p = r) (hb : dist (γ2 s2) p = r) (hab : γ1 s1 ≠ γ2 s2)
    (hout1 : ∀ t : unitInterval, t < s1 → r < dist (γ1 t) p)
    (hout2 : ∀ t : unitInterval, s2 < t → r < dist (γ2 t) p)
    (hfin_inter : ((γ1 '' {t : unitInterval | t < s1}) ∩
      (γ2 '' {t : unitInterval | s2 < t})).Finite) :
    {q : unitInterval × unitInterval |
      q.1 < q.2 ∧ splicePath γ1 s1 γ2 s2 q.1 = splicePath γ1 s1 γ2 s2 q.2}.Finite := by
  let γ := splicePath γ1 s1 γ2 s2
  let S := {q : unitInterval × unitInterval | q.1 < q.2 ∧ γ q.1 = γ q.2}
  let I := (γ1 '' {t : unitInterval | t < s1}) ∩ (γ2 '' {t : unitInterval | s2 < t})
  have hdist_lt : ∀ t : unitInterval, (t : ℝ) < 1 / 4 → r < dist (γ t) p := by
    intro t ht
    change r < dist (splicePath γ1 s1 γ2 s2 t) p
    rw [splicePath_lt_quarter γ1 s1 γ2 s2 t (le_of_lt ht)]
    exact hout1 _ (show 4 * (t : ℝ) * (s1 : ℝ) < (s1 : ℝ) by nlinarith)
  have hdist_gt : ∀ t : unitInterval, 1 / 2 < (t : ℝ) → r < dist (γ t) p := by
    intro t ht
    change r < dist (splicePath γ1 s1 γ2 s2 t) p
    rw [splicePath_gt_half γ1 s1 γ2 s2 t ht]
    exact hout2 _ (show (s2 : ℝ) < (s2 : ℝ) + (2 * (t : ℝ) - 1) * (1 - (s2 : ℝ)) by nlinarith)
  have hdist_mid : ∀ t : unitInterval, 1 / 4 < (t : ℝ) → (t : ℝ) < 1 / 2 → dist (γ t) p < r := by
    intro t h1 h2
    change dist (splicePath γ1 s1 γ2 s2 t) p < r
    rw [splicePath_mid γ1 s1 γ2 s2 t (le_of_lt h1) (le_of_lt h2)]
    exact dist_convex_lt_of_sphere ha hb hab (by linarith) (by linarith)
  have hdist_14 : ∀ t : unitInterval, (t : ℝ) = 1 / 4 → γ t = γ1 s1 := by
    intro t ht
    change splicePath γ1 s1 γ2 s2 t = γ1 s1
    rw [splicePath_mid γ1 s1 γ2 s2 t (by linarith) (by linarith), ht]
    norm_num
  have hdist_12 : ∀ t : unitInterval, (t : ℝ) = 1 / 2 → γ t = γ2 s2 := by
    intro t ht
    change splicePath γ1 s1 γ2 s2 t = γ2 s2
    rw [splicePath_mid γ1 s1 γ2 s2 t (by linarith) (by linarith), ht]
    norm_num
  have hinj_L : ∀ a b : unitInterval, (a : ℝ) < 1 / 4 → (b : ℝ) < 1 / 4 → γ a = γ b → a = b := by
    intro a b ha' hb' heq
    change splicePath γ1 s1 γ2 s2 a = splicePath γ1 s1 γ2 s2 b at heq
    rw [splicePath_lt_quarter γ1 s1 γ2 s2 a (le_of_lt ha'),
      splicePath_lt_quarter γ1 s1 γ2 s2 b (le_of_lt hb')] at heq
    have hsub := congrArg Subtype.val (hγ1 heq)
    dsimp only at hsub
    exact Subtype.ext (by nlinarith)
  have hinj_M : ∀ a b : unitInterval, 1 / 4 ≤ (a : ℝ) → (a : ℝ) ≤ 1 / 2 →
      1 / 4 ≤ (b : ℝ) → (b : ℝ) ≤ 1 / 2 → γ a = γ b → a = b := by
    intro a b ha1 ha2 hb1 hb2 heq
    change splicePath γ1 s1 γ2 s2 a = splicePath γ1 s1 γ2 s2 b at heq
    rw [splicePath_mid γ1 s1 γ2 s2 a ha1 ha2, splicePath_mid γ1 s1 γ2 s2 b hb1 hb2] at heq
    have hdiff : ((4 * (a : ℝ) - 1) - (4 * (b : ℝ) - 1)) • (γ2 s2 - γ1 s1) = 0 := by
      have h1 : (1 - (4 * (a : ℝ) - 1)) • γ1 s1 + (4 * (a : ℝ) - 1) • γ2 s2 =
          γ1 s1 + (4 * (a : ℝ) - 1) • (γ2 s2 - γ1 s1) := by module
      have h2 : (1 - (4 * (b : ℝ) - 1)) • γ1 s1 + (4 * (b : ℝ) - 1) • γ2 s2 =
          γ1 s1 + (4 * (b : ℝ) - 1) • (γ2 s2 - γ1 s1) := by module
      rw [h1, h2] at heq
      have h3 := add_left_cancel heq
      rw [sub_smul, h3, sub_self]
    have hne : γ2 s2 - γ1 s1 ≠ 0 := sub_ne_zero.mpr hab.symm
    have h0 : (4 * (a : ℝ) - 1) - (4 * (b : ℝ) - 1) = 0 :=
      (smul_eq_zero.mp hdiff).resolve_right hne
    exact Subtype.ext (by linarith)
  have hinj_R : ∀ a b : unitInterval, 1 / 2 < (a : ℝ) → 1 / 2 < (b : ℝ) → γ a = γ b → a = b := by
    intro a b ha' hb' heq
    change splicePath γ1 s1 γ2 s2 a = splicePath γ1 s1 γ2 s2 b at heq
    rw [splicePath_gt_half γ1 s1 γ2 s2 a ha', splicePath_gt_half γ1 s1 γ2 s2 b hb'] at heq
    have hsub := congrArg Subtype.val (hγ2 heq)
    dsimp only at hsub
    exact Subtype.ext (by nlinarith)
  have hsplit : ∀ q ∈ S, (q.1 : ℝ) < 1 / 4 ∧ 1 / 2 < (q.2 : ℝ) := by
    rintro ⟨a, b⟩ ⟨hab, heq⟩
    have hab' : (a : ℝ) < (b : ℝ) := hab
    by_cases ha14 : (a : ℝ) < 1 / 4
    · refine ⟨ha14, ?_⟩
      by_contra hle
      push Not at hle
      have hda := hdist_lt a ha14
      by_cases hb14 : (b : ℝ) < 1 / 4
      · exact ne_of_lt hab (hinj_L a b ha14 hb14 heq)
      · have hdb : dist (γ b) p ≤ r := by
          change dist (splicePath γ1 s1 γ2 s2 b) p ≤ r
          rw [splicePath_mid γ1 s1 γ2 s2 b (not_lt.mp hb14) hle]
          exact dist_convex_le_of_sphere ha hb (by linarith [not_lt.mp hb14]) (by linarith)
        rw [← heq] at hdb
        linarith
    · exfalso
      have ha_ge : 1 / 4 ≤ (a : ℝ) := not_lt.mp ha14
      by_cases ha12 : (a : ℝ) ≤ 1 / 2
      · by_cases hb12 : (b : ℝ) ≤ 1 / 2
        · exact ne_of_lt hab (hinj_M a b ha_ge ha12 (by linarith) hb12 heq)
        · have hdb := hdist_gt b (not_le.mp hb12)
          have hda : dist (γ a) p ≤ r := by
            change dist (splicePath γ1 s1 γ2 s2 a) p ≤ r
            rw [splicePath_mid γ1 s1 γ2 s2 a ha_ge ha12]
            exact dist_convex_le_of_sphere ha hb (by linarith) (by linarith)
          rw [heq] at hda
          linarith
      · exact ne_of_lt hab (hinj_R a b (not_le.mp ha12) (by linarith [not_le.mp ha12]) heq)
  let f : unitInterval × unitInterval → P := fun q => γ q.1
  have hmaps : f '' S ⊆ I := by
    rintro _ ⟨⟨a, b⟩, hmem, rfl⟩
    obtain ⟨ha14, hb12⟩ := hsplit (a, b) hmem
    refine ⟨?_, ?_⟩
    · change splicePath γ1 s1 γ2 s2 a ∈ _
      rw [splicePath_lt_quarter γ1 s1 γ2 s2 a (le_of_lt ha14)]
      exact ⟨_, show 4 * (a : ℝ) * (s1 : ℝ) < (s1 : ℝ) by nlinarith, rfl⟩
    · change γ a ∈ _
      rw [hmem.2]
      change splicePath γ1 s1 γ2 s2 b ∈ _
      rw [splicePath_gt_half γ1 s1 γ2 s2 b hb12]
      exact ⟨_, show (s2 : ℝ) < (s2 : ℝ) + (2 * (b : ℝ) - 1) * (1 - (s2 : ℝ)) by nlinarith, rfl⟩
  have hinj : Set.InjOn f S := by
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hfeq
    obtain ⟨ha1, hb1⟩ := hsplit (a1, b1) h1
    obtain ⟨ha2, hb2⟩ := hsplit (a2, b2) h2
    have ha : a1 = a2 := hinj_L a1 a2 ha1 ha2 hfeq
    have hb : b1 = b2 := hinj_R b1 b2 hb1 hb2 (h1.2.symm.trans (hfeq.trans h2.2))
    exact Prod.ext ha hb
  exact (hfin_inter.subset hmaps).of_finite_image hinj

/-- Shortcutting a path with finitely many self-intersections produces an injective path with
interior image contained in the original interior image. -/
lemma shortcut_path {x y : P} (hxy : x ≠ y) (γ : Path x y)
    (hfin : {p : unitInterval × unitInterval | p.1 < p.2 ∧ γ p.1 = γ p.2}.Finite) :
    ∃ γ' : Path x y, Function.Injective γ' ∧
      γ' '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} ⊆
        γ '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} := by
  generalize hk : {p : unitInterval × unitInterval | p.1 < p.2 ∧ γ p.1 = γ p.2}.ncard = k
  induction k using Nat.strong_induction_on generalizing γ with
  | h k ih =>
    by_cases hempty : {p : unitInterval × unitInterval | p.1 < p.2 ∧ γ p.1 = γ p.2} = ∅
    · refine ⟨γ, ?_, subset_rfl⟩
      intro t1 t2 heq
      rcases lt_trichotomy t1 t2 with hlt | rfl | hgt
      · exfalso; exact Set.eq_empty_iff_forall_notMem.mp hempty (t1, t2) ⟨hlt, heq⟩
      · rfl
      · exfalso; exact Set.eq_empty_iff_forall_notMem.mp hempty (t2, t1) ⟨hgt, heq.symm⟩
    · obtain ⟨⟨s1, s2⟩, hs12, hγs⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      have hs1_lt_s2 : (s1 : ℝ) < (s2 : ℝ) := hs12
      have hnot01 : ¬ ((s1 : ℝ) = 0 ∧ (s2 : ℝ) = 1) := by
        rintro ⟨h0, h1⟩
        have hs1' : s1 = 0 := Subtype.ext h0
        have hs2' : s2 = 1 := Subtype.ext h1
        rw [hs1', hs2', γ.source, γ.target] at hγs
        exact hxy hγs
      by_cases hs10 : (s1 : ℝ) = 0
      · have hs2_lt1 : (s2 : ℝ) < 1 := lt_of_le_of_ne s2.2.2 (fun h => hnot01 ⟨hs10, h⟩)
        let φ : unitInterval → unitInterval := fun t =>
          ⟨(s2 : ℝ) + (t : ℝ) * (1 - (s2 : ℝ)),
            ⟨by nlinarith [t.2.1, s2.2.1], by nlinarith [t.2.2, s2.2.2]⟩⟩
        have hφ_cont : Continuous φ :=
          Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.mul continuous_const)) _
        have hφ_strict : StrictMono φ := by
          intro a b hab
          show (s2 : ℝ) + (a : ℝ) * (1 - (s2 : ℝ)) < (s2 : ℝ) + (b : ℝ) * (1 - (s2 : ℝ))
          have : (a : ℝ) < (b : ℝ) := hab
          nlinarith
        let γ1 : Path x y := {
          toFun := fun t => γ (φ t)
          continuous_toFun := γ.continuous.comp hφ_cont
          source' := by
            have h0 : φ 0 = s2 := Subtype.ext (by simp [φ])
            have hs1' : s1 = 0 := Subtype.ext hs10
            rw [h0, ← hγs, hs1', γ.source]
          target' := by
            have h1 : φ 1 = 1 := Subtype.ext (by simp [φ])
            rw [h1, γ.target]
        }
        let emb : unitInterval × unitInterval → unitInterval × unitInterval :=
          fun p => (φ p.1, φ p.2)
        have hemb_inj : Function.Injective emb := by
          intro p q h
          simp only [emb, Prod.mk.injEq] at h
          exact Prod.ext (hφ_strict.injective h.1) (hφ_strict.injective h.2)
        let S := {p : unitInterval × unitInterval | p.1 < p.2 ∧ γ p.1 = γ p.2}
        let S1 := {p : unitInterval × unitInterval | p.1 < p.2 ∧ γ1 p.1 = γ1 p.2}
        have hsub : emb '' S1 ⊆ S \ {(s1, s2)} := by
          rintro _ ⟨⟨a, b⟩, ⟨hab, heq⟩, rfl⟩
          refine ⟨⟨hφ_strict hab, heq⟩, ?_⟩
          intro hpair
          have h1 := congrArg (fun p : unitInterval × unitInterval => (p.1 : ℝ)) hpair
          simp only [emb, φ] at h1
          have : (0 : ℝ) ≤ (a : ℝ) * (1 - (s2 : ℝ)) := mul_nonneg a.2.1 (by linarith)
          linarith
        have hfin1 : S1.Finite :=
          (hfin.subset (hsub.trans sdiff_subset)).of_finite_image hemb_inj.injOn
        have hlt_k : S1.ncard < k := by
          have hk' : S.ncard = k := hk
          have h1 : S1.ncard = (emb '' S1).ncard := (Set.ncard_image_of_injective S1 hemb_inj).symm
          have hmem : (s1, s2) ∈ S := ⟨hs12, hγs⟩
          have h2 : (emb '' S1).ncard ≤ (S \ {(s1, s2)}).ncard :=
            Set.ncard_le_ncard hsub hfin.sdiff
          have h3 : (S \ {(s1, s2)}).ncard < S.ncard := by
            rw [Set.ncard_sdiff_singleton_of_mem hmem]
            have hpos : 0 < S.ncard := (Set.ncard_pos hfin).mpr ⟨(s1, s2), hmem⟩
            omega
          omega
        obtain ⟨γ', hγ'_inj, hγ'_sub⟩ := ih S1.ncard hlt_k γ1 hfin1 rfl
        refine ⟨γ', hγ'_inj, hγ'_sub.trans ?_⟩
        rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩
        refine ⟨φ t, ⟨?_, ?_⟩, rfl⟩
        · show (0 : ℝ) < (s2 : ℝ) + (t : ℝ) * (1 - (s2 : ℝ)); nlinarith [s1.2.1]
        · show (s2 : ℝ) + (t : ℝ) * (1 - (s2 : ℝ)) < 1; nlinarith
      · by_cases hs21 : (s2 : ℝ) = 1
        · have hs1_gt0 : 0 < (s1 : ℝ) := lt_of_le_of_ne s1.2.1 (Ne.symm hs10)
          let φ : unitInterval → unitInterval := fun t =>
            ⟨(t : ℝ) * (s1 : ℝ),
              ⟨mul_nonneg t.2.1 s1.2.1, by nlinarith [t.2.2, s1.2.2]⟩⟩
          have hφ_cont : Continuous φ :=
            Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
          have hφ_strict : StrictMono φ := by
            intro a b hab
            show (a : ℝ) * (s1 : ℝ) < (b : ℝ) * (s1 : ℝ)
            have : (a : ℝ) < (b : ℝ) := hab
            nlinarith
          let γ1 : Path x y := {
            toFun := fun t => γ (φ t)
            continuous_toFun := γ.continuous.comp hφ_cont
            source' := by
              have h0 : φ 0 = 0 := Subtype.ext (by simp [φ])
              rw [h0, γ.source]
            target' := by
              have h1 : φ 1 = s1 := Subtype.ext (by simp [φ])
              have hs2' : s2 = 1 := Subtype.ext hs21
              rw [h1, hγs, hs2', γ.target]
          }
          let emb : unitInterval × unitInterval → unitInterval × unitInterval :=
            fun p => (φ p.1, φ p.2)
          have hemb_inj : Function.Injective emb := by
            intro p q h
            simp only [emb, Prod.mk.injEq] at h
            exact Prod.ext (hφ_strict.injective h.1) (hφ_strict.injective h.2)
          let S := {p : unitInterval × unitInterval | p.1 < p.2 ∧ γ p.1 = γ p.2}
          let S1 := {p : unitInterval × unitInterval | p.1 < p.2 ∧ γ1 p.1 = γ1 p.2}
          have hsub : emb '' S1 ⊆ S \ {(s1, s2)} := by
            rintro _ ⟨⟨a, b⟩, ⟨hab, heq⟩, rfl⟩
            refine ⟨⟨hφ_strict hab, heq⟩, ?_⟩
            intro hpair
            have h2 := congrArg (fun p : unitInterval × unitInterval => (p.2 : ℝ)) hpair
            simp only [emb, φ] at h2
            nlinarith [b.2.2]
          have hfin1 : S1.Finite :=
            (hfin.subset (hsub.trans sdiff_subset)).of_finite_image hemb_inj.injOn
          have hlt_k : S1.ncard < k := by
            have hk' : S.ncard = k := hk
            have h1 : S1.ncard = (emb '' S1).ncard := (Set.ncard_image_of_injective S1 hemb_inj).symm
            have hmem : (s1, s2) ∈ S := ⟨hs12, hγs⟩
            have h2 : (emb '' S1).ncard ≤ (S \ {(s1, s2)}).ncard :=
              Set.ncard_le_ncard hsub hfin.sdiff
            have h3 : (S \ {(s1, s2)}).ncard < S.ncard := by
              rw [Set.ncard_sdiff_singleton_of_mem hmem]
              have hpos : 0 < S.ncard := (Set.ncard_pos hfin).mpr ⟨(s1, s2), hmem⟩
              omega
            omega
          obtain ⟨γ', hγ'_inj, hγ'_sub⟩ := ih S1.ncard hlt_k γ1 hfin1 rfl
          refine ⟨γ', hγ'_inj, hγ'_sub.trans ?_⟩
          rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩
          refine ⟨φ t, ⟨?_, ?_⟩, rfl⟩
          · show (0 : ℝ) < (t : ℝ) * (s1 : ℝ); nlinarith
          · show (t : ℝ) * (s1 : ℝ) < 1; nlinarith [s1.2.2]
        · have hs1_gt0 : 0 < (s1 : ℝ) := lt_of_le_of_ne s1.2.1 (Ne.symm hs10)
          have hs2_lt1 : (s2 : ℝ) < 1 := lt_of_le_of_ne s2.2.2 hs21
          let φL : unitInterval → unitInterval := fun t =>
            ⟨min 1 (2 * (t : ℝ) * (s1 : ℝ)),
              ⟨le_min (by norm_num) (by nlinarith [t.2.1, s1.2.1]), min_le_left _ _⟩⟩
          let φR : unitInterval → unitInterval := fun t =>
            ⟨max 0 ((s2 : ℝ) + (2 * (t : ℝ) - 1) * (1 - (s2 : ℝ))),
              ⟨le_max_left _ _, max_le (by norm_num) (by nlinarith [t.2.2, s2.2.2])⟩⟩
          let γ1_fun : unitInterval → P := fun t =>
            if (t : ℝ) ≤ 1 / 2 then γ (φL t) else γ (φR t)
          have hmatch : ∀ t : unitInterval, (t : ℝ) = 1 / 2 → γ (φL t) = γ (φR t) := by
            intro t ht
            have hL : φL t = s1 := Subtype.ext (by
              show min 1 (2 * (t : ℝ) * (s1 : ℝ)) = (s1 : ℝ)
              rw [ht]; have : 2 * (1 / 2 : ℝ) * (s1 : ℝ) = (s1 : ℝ) := by ring
              rw [this, min_eq_right s1.2.2])
            have hR : φR t = s2 := Subtype.ext (by
              show max 0 ((s2 : ℝ) + (2 * (t : ℝ) - 1) * (1 - (s2 : ℝ))) = (s2 : ℝ)
              rw [ht]; have : (s2 : ℝ) + (2 * (1 / 2 : ℝ) - 1) * (1 - (s2 : ℝ)) = (s2 : ℝ) := by ring
              rw [this, max_eq_right s2.2.1])
            rw [hL, hR, hγs]
          have hcontL : Continuous (fun t : unitInterval => γ (φL t)) := by
            refine γ.continuous.comp (Continuous.subtype_mk ?_ _)
            exact continuous_const.min ((continuous_const.mul continuous_subtype_val).mul continuous_const)
          have hcontR : Continuous (fun t : unitInterval => γ (φR t)) := by
            refine γ.continuous.comp (Continuous.subtype_mk ?_ _)
            exact continuous_const.max (continuous_const.add
              (((continuous_const.mul continuous_subtype_val).sub continuous_const).mul continuous_const))
          have hγ1_cont : Continuous γ1_fun := by
            refine Continuous.if_le hcontL hcontR continuous_subtype_val continuous_const ?_
            intro t ht; exact hmatch t ht
          let γ1 : Path x y := {
            toFun := γ1_fun
            continuous_toFun := hγ1_cont
            source' := by
              have hle : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
              simp only [γ1_fun, if_pos hle]
              have h0 : φL 0 = 0 := Subtype.ext (by simp [φL])
              rw [h0, γ.source]
            target' := by
              have hgt : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
              simp only [γ1_fun, if_neg hgt]
              have h1 : φR 1 = 1 := Subtype.ext (by
                show max 0 ((s2 : ℝ) + (2 * 1 - 1) * (1 - (s2 : ℝ))) = 1
                have : (s2 : ℝ) + (2 * 1 - 1) * (1 - (s2 : ℝ)) = 1 := by ring
                rw [this]; norm_num)
              rw [h1, γ.target]
          }
          let ψ : unitInterval → unitInterval := fun t =>
            if (t : ℝ) < 1 / 2 then φL t else φR t
          have hψ_val : ∀ t : unitInterval, γ1 t = γ (ψ t) := by
            intro t
            by_cases hlt : (t : ℝ) < 1 / 2
            · simp only [γ1, Path.coe_mk_mk, γ1_fun, if_pos (le_of_lt hlt), ψ, if_pos hlt]
            · by_cases heq : (t : ℝ) = 1 / 2
              · simp only [γ1, Path.coe_mk_mk, γ1_fun, if_pos (le_of_eq heq), ψ, if_neg hlt]
                exact hmatch t heq
              · have hgt : ¬ ((t : ℝ) ≤ 1 / 2) := fun h => hlt (lt_of_le_of_ne h heq)
                simp only [γ1, Path.coe_mk_mk, γ1_fun, if_neg hgt, ψ, if_neg hlt]
          have hψ_strict : StrictMono ψ := by
            intro a b hab
            have hab' : (a : ℝ) < (b : ℝ) := hab
            by_cases ha : (a : ℝ) < 1 / 2 <;> by_cases hb : (b : ℝ) < 1 / 2
            · simp only [ψ, if_pos ha, if_pos hb]
              show min 1 (2 * (a : ℝ) * (s1 : ℝ)) < min 1 (2 * (b : ℝ) * (s1 : ℝ))
              rw [min_eq_right (by nlinarith [s1.2.2]), min_eq_right (by nlinarith [s1.2.2])]
              nlinarith
            · simp only [ψ, if_pos ha, if_neg hb]
              show min 1 (2 * (a : ℝ) * (s1 : ℝ)) < max 0 ((s2 : ℝ) + (2 * (b : ℝ) - 1) * (1 - (s2 : ℝ)))
              rw [min_eq_right (by nlinarith [s1.2.2]), max_eq_right (by nlinarith [s2.2.1])]
              nlinarith
            · exfalso; linarith
            · simp only [ψ, if_neg ha, if_neg hb]
              show max 0 ((s2 : ℝ) + (2 * (a : ℝ) - 1) * (1 - (s2 : ℝ))) <
                   max 0 ((s2 : ℝ) + (2 * (b : ℝ) - 1) * (1 - (s2 : ℝ)))
              rw [max_eq_right (by nlinarith [s2.2.1]), max_eq_right (by nlinarith [s2.2.1])]
              nlinarith
          have hψ_ne_s1 : ∀ t : unitInterval, ψ t ≠ s1 := by
            intro t h
            have hv := congrArg Subtype.val h
            by_cases ht : (t : ℝ) < 1 / 2
            · simp only [ψ, if_pos ht, φL] at hv
              rw [min_eq_right (by nlinarith [s1.2.2])] at hv
              nlinarith
            · simp only [ψ, if_neg ht, φR] at hv
              rw [max_eq_right (by nlinarith [s2.2.1])] at hv
              nlinarith
          let emb : unitInterval × unitInterval → unitInterval × unitInterval :=
            fun p => (ψ p.1, ψ p.2)
          have hemb_inj : Function.Injective emb := by
            intro p q h
            simp only [emb, Prod.mk.injEq] at h
            exact Prod.ext (hψ_strict.injective h.1) (hψ_strict.injective h.2)
          let S := {p : unitInterval × unitInterval | p.1 < p.2 ∧ γ p.1 = γ p.2}
          let S1 := {p : unitInterval × unitInterval | p.1 < p.2 ∧ γ1 p.1 = γ1 p.2}
          have hsub : emb '' S1 ⊆ S \ {(s1, s2)} := by
            rintro _ ⟨⟨a, b⟩, ⟨hab, heq⟩, rfl⟩
            refine ⟨⟨hψ_strict hab, (hψ_val a).symm.trans (heq.trans (hψ_val b))⟩, ?_⟩
            intro hpair
            exact hψ_ne_s1 a (congrArg Prod.fst hpair)
          have hfin1 : S1.Finite :=
            (hfin.subset (hsub.trans sdiff_subset)).of_finite_image hemb_inj.injOn
          have hlt_k : S1.ncard < k := by
            have hk' : S.ncard = k := hk
            have h1 : S1.ncard = (emb '' S1).ncard := (Set.ncard_image_of_injective S1 hemb_inj).symm
            have hmem : (s1, s2) ∈ S := ⟨hs12, hγs⟩
            have h2 : (emb '' S1).ncard ≤ (S \ {(s1, s2)}).ncard :=
              Set.ncard_le_ncard hsub hfin.sdiff
            have h3 : (S \ {(s1, s2)}).ncard < S.ncard := by
              rw [Set.ncard_sdiff_singleton_of_mem hmem]
              have hpos : 0 < S.ncard := (Set.ncard_pos hfin).mpr ⟨(s1, s2), hmem⟩
              omega
            omega
          obtain ⟨γ', hγ'_inj, hγ'_sub⟩ := ih S1.ncard hlt_k γ1 hfin1 rfl
          refine ⟨γ', hγ'_inj, hγ'_sub.trans ?_⟩
          rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩
          refine ⟨ψ t, ⟨?_, ?_⟩, (hψ_val t).symm⟩
          · by_cases ht : (t : ℝ) < 1 / 2
            · simp only [ψ, if_pos ht, φL]
              rw [min_eq_right (by nlinarith [s1.2.2])]; nlinarith
            · simp only [ψ, if_neg ht, φR]
              rw [max_eq_right (by nlinarith [s2.2.1])]; nlinarith
          · by_cases ht : (t : ℝ) < 1 / 2
            · simp only [ψ, if_pos ht, φL]
              rw [min_eq_right (by nlinarith [s1.2.2])]; nlinarith [s1.2.2]
            · simp only [ψ, if_neg ht, φR]
              rw [max_eq_right (by nlinarith [s2.2.1])]; nlinarith

lemma exists_injective_splice {x1 y1 x2 y2 p : P} {r : ℝ} (hne : x1 ≠ y2)
    (γ1 : Path x1 y1) (hγ1 : Function.Injective γ1) (s1 : unitInterval) (hs1 : 0 < (s1 : ℝ))
    (γ2 : Path x2 y2) (hγ2 : Function.Injective γ2) (s2 : unitInterval) (hs2 : (s2 : ℝ) < 1)
    (ha : dist (γ1 s1) p = r) (hb : dist (γ2 s2) p = r) (hab : γ1 s1 ≠ γ2 s2)
    (hout1 : ∀ t : unitInterval, t < s1 → r < dist (γ1 t) p)
    (hout2 : ∀ t : unitInterval, s2 < t → r < dist (γ2 t) p)
    (hfin_inter : ((γ1 '' {t : unitInterval | t < s1}) ∩
      (γ2 '' {t : unitInterval | s2 < t})).Finite) :
    ∃ γ' : Path x1 y2, Function.Injective γ' ∧
      γ' '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} ⊆
        (γ1 '' {t : unitInterval | 0 < (t : ℝ) ∧ t < s1}) ∪
        segment ℝ (γ1 s1) (γ2 s2) ∪
        (γ2 '' {t : unitInterval | s2 < t ∧ (t : ℝ) < 1}) := by
  have hfin := splicePath_self_inter_finite γ1 hγ1 s1 hs1 γ2 hγ2 s2 hs2 ha hb hab hout1 hout2 hfin_inter
  obtain ⟨γ', hγ'_inj, hγ'_sub⟩ := shortcut_path hne (splicePath γ1 s1 γ2 s2) hfin
  exact ⟨γ', hγ'_inj, hγ'_sub.trans (splicePath_image_Ioo γ1 s1 γ2 s2 hs1 hs2)⟩


/-- Cast a path across equal endpoints while keeping its underlying function definitionally equal. -/
def pathCast {x1 y1 x2 y2 : P} (γ : Path x1 y1) (hx : x1 = x2) (hy : y1 = y2) : Path x2 y2 where
  toFun := γ
  continuous_toFun := γ.continuous
  source' := hx ▸ γ.source
  target' := hy ▸ γ.target

lemma pathCast_inj {x1 y1 x2 y2 : P} (γ : Path x1 y1) (hx : x1 = x2) (hy : y1 = y2)
    (h : Function.Injective γ) : Function.Injective (pathCast γ hx hy) := h

lemma pathCast_symm {x1 y1 x2 y2 : P} (γ : Path x1 y1) (hx : x1 = x2) (hy : y1 = y2) :
    (pathCast γ hx hy).symm = pathCast γ.symm hy hx := by
  apply Path.ext; funext t; rfl

lemma dart_eq_or_eq_symm {V : Type} {G : SimpleGraph V} {d1 d2 : G.Dart}
    (h : d1.edge = d2.edge) : d1 = d2 ∨ d1 = d2.symm := by
  have hsym : s(d1.fst, d1.snd) = s(d2.fst, d2.snd) := h
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rcases d1 with ⟨⟨a1, b1⟩, adj1⟩
    rcases d2 with ⟨⟨a2, b2⟩, adj2⟩
    change a1 = a2 at h1; change b1 = b2 at h2
    subst h1; subst h2; rfl
  · right
    rcases d1 with ⟨⟨a1, b1⟩, adj1⟩
    rcases d2 with ⟨⟨a2, b2⟩, adj2⟩
    change a1 = b2 at h1; change b1 = a2 at h2
    subst h1; subst h2; rfl

lemma dart_ne_symm {V : Type} {G : SimpleGraph V} (d : G.Dart) : d ≠ d.symm := by
  intro h
  have hfst : d.fst = d.symm.fst := congrArg (fun x : G.Dart => x.fst) h
  exact d.adj.ne hfst

lemma inner_eq_image_dart {V : Type} {G : SimpleGraph V} (D : Drawing G) (d : G.Dart) :
    D.inner d.edge = (D.arc d) '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} := by
  ext x
  simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨d', hd', t, ⟨ht0, ht1⟩, rfl⟩
    rcases dart_eq_or_eq_symm hd' with rfl | rfl
    · exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
    · refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, ?_⟩
      · show (0 : ℝ) < 1 - (t : ℝ); linarith
      · show 1 - (t : ℝ) < 1; linarith
      · rw [D.arc_symm d]; rfl
  · rintro ⟨t, ht, rfl⟩
    exact ⟨d, rfl, t, ht, rfl⟩

lemma exists_pos_lt_finset {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 < f a) : ∃ r : ℝ, 0 < r ∧ ∀ a ∈ s, r < f a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert a s ha ih =>
    obtain ⟨r, hr, hlt⟩ := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    refine ⟨min (f a / 2) r, lt_min (by linarith) hr, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · exact lt_of_le_of_lt (min_le_right _ _) (hlt x hx')

lemma exists_ball_radius {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : Drawing G) (hD : D.Good) {p : P} (hp_avoid : p ∉ range D.pos) :
    ∃ r : ℝ, 0 < r ∧
      (∀ v : V, r < dist (D.pos v) p) ∧
      (∀ e ∈ G.edgeSet, p ∉ D.inner e → ∀ x ∈ D.inner e, r < dist x p) ∧
      (∀ c ∈ D.crossings, c.2.2 ≠ p → r < dist c.2.2 p) := by
  classical
  have hDfin : D.crossings.Finite := hD
  obtain ⟨r1, hr1, h1⟩ := exists_pos_lt_finset (Finset.univ : Finset V) (fun v => dist (D.pos v) p)
    (fun v _ => dist_pos.mpr (fun h => hp_avoid ⟨v, h⟩))
  let Eother : Finset (Sym2 V) :=
    Finset.univ.filter (fun e => e ∈ G.edgeSet ∧ p ∉ D.inner e)
  have hmin_edge : ∀ e ∈ Eother, ∃ m : ℝ, 0 < m ∧ ∀ x ∈ D.inner e, m ≤ dist x p := by
    intro e he
    simp only [Eother, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨d, hd⟩ : ∃ d : G.Dart, d.edge = e := by
      induction e using Sym2.ind with
      | _ a b => exact ⟨⟨(a, b), he.1⟩, rfl⟩
    have hcont : Continuous fun t : unitInterval => dist (D.arc d t) p :=
      (D.arc d).continuous.dist continuous_const
    obtain ⟨tmin, _, htmin⟩ :=
      isCompact_univ.exists_isMinOn ⟨(0 : unitInterval), mem_univ _⟩ hcont.continuousOn
    refine ⟨dist (D.arc d tmin) p, ?_, ?_⟩
    · refine dist_pos.mpr ?_
      intro heq
      by_cases ht0 : (tmin : ℝ) = 0
      · have h0 : tmin = 0 := Subtype.ext ht0
        rw [h0, (D.arc d).source] at heq
        exact hp_avoid ⟨d.fst, heq⟩
      · by_cases ht1 : (tmin : ℝ) = 1
        · have h1' : tmin = 1 := Subtype.ext ht1
          rw [h1', (D.arc d).target] at heq
          exact hp_avoid ⟨d.snd, heq⟩
        · have hmem : D.arc d tmin ∈ D.inner e := by
            rw [← hd, inner_eq_image_dart]
            exact ⟨tmin, ⟨lt_of_le_of_ne tmin.2.1 (Ne.symm ht0),
              lt_of_le_of_ne tmin.2.2 ht1⟩, rfl⟩
          rw [heq] at hmem
          exact he.2 hmem
    · intro x hx
      rw [← hd, inner_eq_image_dart] at hx
      rcases hx with ⟨t, _, rfl⟩
      exact htmin (mem_univ t)
  choose mE hmE_pos hmE_le using hmin_edge
  obtain ⟨r2, hr2, h2⟩ := exists_pos_lt_finset Eother
    (fun e => if h : e ∈ Eother then mE e h else 1)
    (fun e he => by rw [dif_pos he]; exact hmE_pos e he)
  let Cother := hDfin.toFinset.filter (fun c => c.2.2 ≠ p)
  obtain ⟨r3, hr3, h3⟩ := exists_pos_lt_finset Cother (fun c => dist c.2.2 p)
    (fun c hc => by
      simp only [Cother, Finset.mem_filter] at hc
      exact dist_pos.mpr hc.2)
  refine ⟨min r1 (min r2 r3), lt_min hr1 (lt_min hr2 hr3), ?_, ?_, ?_⟩
  · intro v
    exact lt_of_le_of_lt (min_le_left _ _) (h1 v (Finset.mem_univ v))
  · intro e he hpnot x hx
    have hmem : e ∈ Eother := by simp [Eother, he, hpnot]
    have hlt := h2 e hmem
    rw [dif_pos hmem] at hlt
    exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _))
      (lt_of_lt_of_le hlt (hmE_le e hmem x hx))
  · intro c hc hne
    have hmem : c ∈ Cother := by
      simp only [Cother, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨hc, hne⟩
    exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (h3 c hmem)

/-- Replace arcs on a finite set of edges `K` using canonical darts `cDart`, preserving `Drawing`. -/
lemma build_modified_drawing {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (D : Drawing G) (K : Finset (Sym2 V))
    (cDart : (e : Sym2 V) → e ∈ G.edgeSet → G.Dart)
    (hcDart_edge : ∀ (e : Sym2 V) (he : e ∈ G.edgeSet), (cDart e he).edge = e)
    (hK_edge : ∀ {e}, e ∈ K → e ∈ G.edgeSet)
    (newArc : (e : Sym2 V) → (he : e ∈ K) →
      Path (D.pos (cDart e (hK_edge he)).fst) (D.pos (cDart e (hK_edge he)).snd))
    (hnew_inj : ∀ e he, Function.Injective (newArc e he))
    (hnew_avoids : ∀ e he (t : unitInterval), (t : ℝ) ∈ Ioo (0 : ℝ) 1 → newArc e he t ∉ range D.pos) :
    ∃ D' : Drawing G,
      (∀ e (he : e ∈ K),
        D'.inner e = (newArc e he) '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1}) ∧
      (∀ e ∈ G.edgeSet, e ∉ K → D'.inner e = D.inner e) := by
  classical
  have hnew_congr : ∀ {e1 e2} (h1 : e1 ∈ K) (h2 : e2 ∈ K), e1 = e2 →
      ∀ t : unitInterval, newArc e1 h1 t = newArc e2 h2 t := by
    rintro e _ h1 h2 rfl t; rfl
  let arc' : (d : G.Dart) → Path (D.pos d.fst) (D.pos d.snd) := fun d =>
    if hdK : d.edge ∈ K then
      if h : d = cDart d.edge d.edge_mem then
        pathCast (newArc d.edge hdK)
          (congrArg (fun x : G.Dart => D.pos x.fst) h.symm)
          (congrArg (fun x : G.Dart => D.pos x.snd) h.symm)
      else
        have hsym : d = (cDart d.edge d.edge_mem).symm :=
          (dart_eq_or_eq_symm (hcDart_edge d.edge d.edge_mem).symm).resolve_left h
        pathCast (newArc d.edge hdK).symm
          (congrArg (fun x : G.Dart => D.pos x.fst) hsym.symm)
          (congrArg (fun x : G.Dart => D.pos x.snd) hsym.symm)
    else D.arc d
  have harc'_symm : ∀ d : G.Dart, arc' d.symm = (arc' d).symm := by
    intro d
    dsimp only [arc']
    have hedge : d.symm.edge = d.edge := d.edge_symm
    by_cases hdK : d.edge ∈ K
    · have hdK' : d.symm.edge ∈ K := hedge ▸ hdK
      rw [dif_pos hdK', dif_pos hdK]
      have hc_eq : cDart d.symm.edge d.symm.edge_mem = cDart d.edge d.edge_mem := by
        simp only [hedge]
      by_cases h : d = cDart d.edge d.edge_mem
      · have hne : d.symm ≠ cDart d.symm.edge d.symm.edge_mem := by
          rw [hc_eq, ← h]; exact (dart_ne_symm d).symm
        rw [dif_pos h, dif_neg hne, pathCast_symm]
        apply Path.ext; funext t
        exact hnew_congr hdK' hdK hedge (unitInterval.symm t)
      · have hsym : d = (cDart d.edge d.edge_mem).symm :=
          (dart_eq_or_eq_symm (hcDart_edge d.edge d.edge_mem).symm).resolve_left h
        have hsym' : d.symm = cDart d.symm.edge d.symm.edge_mem := by
          rw [hc_eq]
          calc d.symm = (cDart d.edge d.edge_mem).symm.symm := congrArg SimpleGraph.Dart.symm hsym
            _ = cDart d.edge d.edge_mem := SimpleGraph.Dart.symm_symm _
        rw [dif_neg h, dif_pos hsym']
        apply Path.ext; funext t
        change newArc d.symm.edge hdK' t = (newArc d.edge hdK).symm.symm t
        rw [Path.symm_symm]
        exact hnew_congr hdK' hdK hedge t
    · have hdK' : d.symm.edge ∉ K := hedge ▸ hdK
      rw [dif_neg hdK', dif_neg hdK]
      exact D.arc_symm d
  have harc'_inj : ∀ d : G.Dart, Function.Injective (arc' d) := by
    intro d
    dsimp only [arc']
    split_ifs with hdK h
    · exact pathCast_inj _ _ _ (hnew_inj _ hdK)
    · exact pathCast_inj _ _ _ (by
        intro t1 t2 heq
        have h1 := hnew_inj _ hdK heq
        have hval := congrArg Subtype.val h1
        change 1 - (t1 : ℝ) = 1 - (t2 : ℝ) at hval
        exact Subtype.ext (by linarith))
    · exact D.arc_inj d
  have harc'_avoids : ∀ d (t : unitInterval), (t : ℝ) ∈ Ioo (0 : ℝ) 1 → arc' d t ∉ range D.pos := by
    intro d t ht
    dsimp only [arc']
    split_ifs with hdK h
    · exact hnew_avoids d.edge hdK t ht
    · have ht' : ((unitInterval.symm t : unitInterval) : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        ⟨show (0 : ℝ) < 1 - (t : ℝ) by linarith [ht.2],
         show 1 - (t : ℝ) < 1 by linarith [ht.1]⟩
      exact hnew_avoids d.edge hdK (unitInterval.symm t) ht'
    · exact D.arc_avoids d t ht
  let D' : Drawing G := {
    pos := D.pos
    pos_inj := D.pos_inj
    arc := arc'
    arc_inj := harc'_inj
    arc_symm := harc'_symm
    arc_avoids := harc'_avoids
  }
  refine ⟨D', ?_, ?_⟩
  · intro e he
    let d0 := cDart e (hK_edge he)
    have hed0 : d0.edge = e := hcDart_edge e (hK_edge he)
    have hinner := inner_eq_image_dart D' d0
    rw [hed0] at hinner
    rw [hinner]
    have hd0K : d0.edge ∈ K := hed0 ▸ he
    have hd0_eq : d0 = cDart d0.edge d0.edge_mem := by
      simp only [hed0]; rfl
    ext x
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t, ht, ?_⟩
      change newArc e he t = arc' d0 t
      dsimp only [arc']
      rw [dif_pos hd0K, dif_pos hd0_eq]
      exact (hnew_congr hd0K he hed0 t).symm
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t, ht, ?_⟩
      change arc' d0 t = newArc e he t
      dsimp only [arc']
      rw [dif_pos hd0K, dif_pos hd0_eq]
      exact hnew_congr hd0K he hed0 t
  · intro e he hnotK
    let d0 := cDart e he
    have hed0 : d0.edge = e := hcDart_edge e he
    rw [← hed0, inner_eq_image_dart, inner_eq_image_dart]
    have hneK : d0.edge ∉ K := hed0 ▸ hnotK
    congr 1
    funext t
    change arc' d0 t = D.arc d0 t
    dsimp only [arc']
    rw [dif_neg hneK]

/-- Crossing-count drop lemma once the locally chord-replaced drawing `D'` has been built. -/
lemma crossings_drop_of_chord_replacement
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D D' : Drawing G) (hD : D.Good) {p : P} {r : ℝ} (hr_pos : 0 < r)
    (e1 e2 : Sym2 V) (he12 : e1 ≠ e2)
    (K : Finset (Sym2 V)) (he1_K : e1 ∈ K) (he2_K : e2 ∈ K)
    (hK_edge : ∀ {e}, e ∈ K → e ∈ G.edgeSet)
    (hK_inner : ∀ {e}, e ∈ K → p ∈ D.inner e)
    (hr_other : ∀ e ∈ G.edgeSet, e ∉ K → ∀ x ∈ D.inner e, r < dist x p)
    (a b : Sym2 V → P) (A B : Sym2 V → Set P)
    (τ : Equiv.Perm (Sym2 V)) (hτ_case : τ = 1 ∨ τ = Equiv.swap e1 e2)
    (hτ_disj : Disjoint (segment ℝ (a (τ e1)) (b e1)) (segment ℝ (a (τ e2)) (b e2)))
    (hdist_a : ∀ {e}, e ∈ K → dist (a e) p = r)
    (hdist_b : ∀ {e}, e ∈ K → dist (b e) p = r)
    (hab_ne : ∀ {e}, e ∈ K → a e ≠ b e)
    (hcircle_disj : ∀ {e e' : Sym2 V}, e ∈ K → e' ∈ K → e ≠ e' →
      a e ≠ a e' ∧ a e ≠ b e' ∧ b e ≠ a e' ∧ b e ≠ b e')
    (hA_sub : ∀ {e}, e ∈ K → A e ⊆ D.inner e)
    (hB_sub : ∀ {e}, e ∈ K → B e ⊆ D.inner e)
    (hA_out : ∀ {e}, e ∈ K → ∀ x ∈ A e, r < dist x p)
    (hB_out : ∀ {e}, e ∈ K → ∀ x ∈ B e, r < dist x p)
    (hAB_disj : ∀ {e}, e ∈ K → Disjoint (A e) (B e))
    (hD'_inner_K : ∀ {e}, e ∈ K → D'.inner e ⊆ A (τ e) ∪ segment ℝ (a (τ e)) (b e) ∪ B e)
    (hD'_inner_notK : ∀ {e}, e ∈ G.edgeSet → e ∉ K → D'.inner e = D.inner e) :
    D'.Good ∧ D'.crossings.ncard + 2 ≤ D.crossings.ncard := by
  classical
  have hDfin : D.crossings.Finite := hD
  have hτ_K : ∀ {e}, e ∈ K → τ e ∈ K := by
    intro e he
    rcases hτ_case with rfl | rfl
    · exact he
    · by_cases h1 : e = e1
      · subst h1; simpa using he2_K
      · by_cases h2 : e = e2
        · subst h2; simpa using he1_K
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact he
  have hτ_edge : ∀ {e}, e ∈ G.edgeSet → τ e ∈ G.edgeSet := by
    intro e he
    rcases hτ_case with rfl | rfl
    · exact he
    · by_cases h1 : e = e1
      · subst h1; simpa using hK_edge he2_K
      · by_cases h2 : e = e2
        · subst h2; simpa using hK_edge he1_K
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact he
  have hτ_out : ∀ {e}, e ≠ e1 → e ≠ e2 → τ e = e := by
    intro e h1 h2
    rcases hτ_case with rfl | rfl
    · rfl
    · exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hD'_inner_inBall : ∀ {e}, e ∈ K →
      D'.inner e ∩ Metric.closedBall p r ⊆ segment ℝ (a (τ e)) (b e) := by
    intro e he x ⟨hx, hxball⟩
    have hxdist : dist x p ≤ r := Metric.mem_closedBall.mp hxball
    rcases hD'_inner_K he hx with (hxA | hxS) | hxB
    · exfalso; linarith [hA_out (hτ_K he) x hxA]
    · exact hxS
    · exfalso; linarith [hB_out he x hxB]
  have hD'_inner_outBall : ∀ {e}, e ∈ K →
      D'.inner e \ Metric.closedBall p r ⊆ A (τ e) ∪ B e := by
    intro e he x ⟨hx, hxnot⟩
    have hxdist : r < dist x p := not_le.mp (fun h => hxnot (Metric.mem_closedBall.mpr h))
    rcases hD'_inner_K he hx with (hxA | hxS) | hxB
    · exact Or.inl hxA
    · exfalso
      rw [segment_eq_image] at hxS
      rcases hxS with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      linarith [dist_convex_le_of_sphere (hdist_a (hτ_K he)) (hdist_b he) ht0 ht1]
    · exact Or.inr hxB
  let Out' := {c ∈ D'.crossings | c.2.2 ∉ Metric.closedBall p r}
  let In' := {c ∈ D'.crossings | c.2.2 ∈ Metric.closedBall p r}
  let Out := {c ∈ D.crossings | c.2.2 ∉ Metric.closedBall p r}
  let In := {c ∈ D.crossings | c.2.2 ∈ Metric.closedBall p r}
  let σ : P → Equiv.Perm (Sym2 V) := fun x => if x ∈ A e1 ∪ A e2 then τ else 1
  have hσ_inner : ∀ {x : P} {e : Sym2 V}, x ∉ Metric.closedBall p r → e ∈ G.edgeSet →
      x ∈ D'.inner e → x ∈ D.inner (σ x e) := by
    intro x e hxnot he hxD'
    by_cases heK : e ∈ K
    · have hxAB : x ∈ A (τ e) ∪ B e := hD'_inner_outBall heK ⟨hxD', hxnot⟩
      by_cases hxA12 : x ∈ A e1 ∪ A e2
      · have hσe : σ x e = τ e := by dsimp only [σ]; rw [if_pos hxA12]
        rw [hσe]
        rcases hxAB with hxA | hxB
        · exact hA_sub (hτ_K heK) hxA
        · rcases hτ_case with rfl | rfl
          · exact hB_sub heK hxB
          · by_cases h1 : e = e1
            · rw [h1] at hxB ⊢
              have hnotA1 : x ∉ A e1 := Set.disjoint_right.mp (hAB_disj he1_K) hxB
              have hxA2 : x ∈ A e2 := hxA12.resolve_left hnotA1
              simpa [Equiv.swap_apply_left] using hA_sub he2_K hxA2
            · by_cases h2 : e = e2
              · rw [h2] at hxB ⊢
                have hnotA2 : x ∉ A e2 := Set.disjoint_right.mp (hAB_disj he2_K) hxB
                have hxA1 : x ∈ A e1 := hxA12.resolve_right hnotA2
                simpa [Equiv.swap_apply_right] using hA_sub he1_K hxA1
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
                exact hB_sub heK hxB
      · have hσe : σ x e = e := by dsimp only [σ]; rw [if_neg hxA12]; rfl
        rw [hσe]
        rcases hxAB with hxA | hxB
        · by_cases h1 : e = e1
          · subst h1
            rcases hτ_case with rfl | rfl
            · exact absurd (Or.inl hxA) hxA12
            · simp only [Equiv.swap_apply_left] at hxA; exact absurd (Or.inr hxA) hxA12
          · by_cases h2 : e = e2
            · subst h2
              rcases hτ_case with rfl | rfl
              · exact absurd (Or.inr hxA) hxA12
              · simp only [Equiv.swap_apply_right] at hxA; exact absurd (Or.inl hxA) hxA12
            · rw [hτ_out h1 h2] at hxA
              exact hA_sub heK hxA
        · exact hB_sub heK hxB
    · have hxD : x ∈ D.inner e := by rwa [hD'_inner_notK he heK] at hxD'
      have hne1 : e ≠ e1 := fun h => heK (h ▸ he1_K)
      have hne2 : e ≠ e2 := fun h => heK (h ▸ he2_K)
      have hσe : σ x e = e := by
        dsimp only [σ]
        split_ifs
        · exact hτ_out hne1 hne2
        · rfl
      rw [hσe]; exact hxD
  let Φ : Sym2 V × Sym2 V × P → Sym2 V × Sym2 V × P :=
    fun c => (σ c.2.2 c.1, σ c.2.2 c.2.1, c.2.2)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨a1, b1, x1⟩ ⟨a2, b2, x2⟩ h
    simp only [Φ, Prod.mk.injEq] at h
    rcases h with ⟨h1, h2, rfl⟩
    exact Prod.ext ((σ x1).injective h1) (Prod.ext ((σ x1).injective h2) rfl)
  have hΦ_maps : MapsTo Φ Out' Out := by
    rintro ⟨ea, eb, x⟩ ⟨⟨hea, heb, hne, hxa, hxb⟩, hxnot⟩
    have hσ_edge : ∀ e ∈ G.edgeSet, σ x e ∈ G.edgeSet := by
      intro e he; dsimp only [σ]; split_ifs
      · exact hτ_edge he
      · exact he
    refine ⟨⟨hσ_edge ea hea, hσ_edge eb heb, ?_,
      hσ_inner hxnot hea hxa, hσ_inner hxnot heb hxb⟩, hxnot⟩
    intro h; exact hne ((σ x).injective h)
  have hOut_fin : Out.Finite := hDfin.subset (fun _ hc => hc.1)
  have hOut'_fin : Out'.Finite :=
    (hOut_fin.subset hΦ_maps.image_subset).of_finite_image hΦ_inj.injOn
  have hOut'_le : Out'.ncard ≤ Out.ncard := by
    calc Out'.ncard
        = (Φ '' Out').ncard := (Set.ncard_image_of_injective _ hΦ_inj).symm
      _ ≤ Out.ncard := Set.ncard_le_ncard hΦ_maps.image_subset hOut_fin
  -- Region B: inside closedBall p r
  let Q_in : Finset (Sym2 V × Sym2 V) := (K ×ˢ K).filter (fun q => q.1 ≠ q.2)
  let P_in : Finset (Sym2 V × Sym2 V) := (Q_in.erase (e1, e2)).erase (e2, e1)
  let proj : Sym2 V × Sym2 V × P → Sym2 V × Sym2 V := fun c => (c.1, c.2.1)
  have hIn'_in_K : ∀ c ∈ In', c.1 ∈ K ∧ c.2.1 ∈ K := by
    rintro ⟨ea, eb, x⟩ ⟨⟨hea, heb, _, hxa, hxb⟩, hxball⟩
    have hmemK : ∀ e ∈ G.edgeSet, x ∈ D'.inner e → e ∈ K := by
      intro e he hx
      by_contra hnotK
      rw [hD'_inner_notK he hnotK] at hx
      have hlt := hr_other e he hnotK x hx
      have hle := Metric.mem_closedBall.mp hxball
      linarith
    exact ⟨hmemK ea hea hxa, hmemK eb heb hxb⟩
  have hproj_maps : proj '' In' ⊆ (P_in : Set (Sym2 V × Sym2 V)) := by
    rintro _ ⟨⟨ea, eb, x⟩, hc, rfl⟩
    obtain ⟨heaK, hebK⟩ := hIn'_in_K (ea, eb, x) hc
    have hxa : x ∈ segment ℝ (a (τ ea)) (b ea) := hD'_inner_inBall heaK ⟨hc.1.2.2.2.1, hc.2⟩
    have hxb : x ∈ segment ℝ (a (τ eb)) (b eb) := hD'_inner_inBall hebK ⟨hc.1.2.2.2.2, hc.2⟩
    have hne12 : (ea, eb) ≠ (e1, e2) := by
      intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact Set.disjoint_left.mp hτ_disj hxa hxb
    have hne21 : (ea, eb) ≠ (e2, e1) := by
      intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact Set.disjoint_left.mp hτ_disj hxb hxa
    simp only [Finset.mem_coe, P_in, Q_in, Finset.mem_erase, Finset.mem_filter, Finset.mem_product]
    exact ⟨hne21, hne12, ⟨heaK, hebK⟩, hc.1.2.2.1⟩
  have hproj_inj : Set.InjOn proj In' := by
    rintro ⟨ea, eb, x1⟩ h1 ⟨ea', eb', x2⟩ h2 heq
    simp only [proj, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    obtain ⟨heaK, hebK⟩ := hIn'_in_K (ea, eb, x1) h1
    have hne : ea ≠ eb := h1.1.2.2.1
    have hτne : τ ea ≠ τ eb := fun h => hne (τ.injective h)
    have h12 : a (τ ea) ≠ b ea := by
      by_cases hEq : τ ea = ea
      · rw [hEq]; exact hab_ne heaK
      · exact (hcircle_disj (hτ_K heaK) heaK hEq).2.1
    have h13 : a (τ ea) ≠ a (τ eb) := (hcircle_disj (hτ_K heaK) (hτ_K hebK) hτne).1
    have h23 : b ea ≠ a (τ eb) := by
      by_cases hEq : ea = τ eb
      · rw [← hEq]; exact (hab_ne heaK).symm
      · exact (hcircle_disj heaK (hτ_K hebK) hEq).2.2.1
    have hsub := segment_inter_subsingleton_of_sphere (b2 := b eb)
      (hdist_a (hτ_K heaK)) (hdist_b heaK) (hdist_a (hτ_K hebK)) h12 h13 h23
    have hx1 : x1 ∈ segment ℝ (a (τ ea)) (b ea) ∩ segment ℝ (a (τ eb)) (b eb) :=
      ⟨hD'_inner_inBall heaK ⟨h1.1.2.2.2.1, h1.2⟩, hD'_inner_inBall hebK ⟨h1.1.2.2.2.2, h1.2⟩⟩
    have hx2 : x2 ∈ segment ℝ (a (τ ea)) (b ea) ∩ segment ℝ (a (τ eb)) (b eb) :=
      ⟨hD'_inner_inBall heaK ⟨h2.1.2.2.2.1, h2.2⟩, hD'_inner_inBall hebK ⟨h2.1.2.2.2.2, h2.2⟩⟩
    rw [hsub hx1 hx2]
  have hIn'_fin : In'.Finite :=
    (P_in.finite_toSet.subset hproj_maps).of_finite_image hproj_inj
  have hIn'_le : In'.ncard ≤ P_in.card := by
    calc In'.ncard
        = (proj '' In').ncard := hproj_inj.ncard_image.symm
      _ ≤ (P_in : Set (Sym2 V × Sym2 V)).ncard := Set.ncard_le_ncard hproj_maps P_in.finite_toSet
      _ = P_in.card := Set.ncard_coe_finset P_in
  have hQ_card : P_in.card + 2 = Q_in.card := by
    have h12_mem : (e1, e2) ∈ Q_in := by simp [Q_in, he1_K, he2_K, he12]
    have h21_mem : (e2, e1) ∈ Q_in.erase (e1, e2) := by
      refine Finset.mem_erase.mpr ⟨?_, by simp [Q_in, he1_K, he2_K, he12.symm]⟩
      intro h; exact he12 (congrArg Prod.fst h).symm
    have hc1 : P_in.card + 1 = (Q_in.erase (e1, e2)).card := Finset.card_erase_add_one h21_mem
    have hc2 : (Q_in.erase (e1, e2)).card + 1 = Q_in.card := Finset.card_erase_add_one h12_mem
    omega
  have hIn_fin : In.Finite := hDfin.subset (fun _ hc => hc.1)
  have hQ_le_In : Q_in.card ≤ In.ncard := by
    let emb : Sym2 V × Sym2 V → Sym2 V × Sym2 V × P := fun q => (q.1, q.2, p)
    have hemb_inj : Function.Injective emb := by
      intro q1 q2 h
      simp only [emb, Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
    have hmaps : emb '' (Q_in : Set (Sym2 V × Sym2 V)) ⊆ In := by
      rintro _ ⟨⟨ea, eb⟩, hq, rfl⟩
      simp only [Finset.mem_coe, Q_in, Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨⟨hK_edge hq.1.1, hK_edge hq.1.2, hq.2, hK_inner hq.1.1, hK_inner hq.1.2⟩,
        Metric.mem_closedBall_self (le_of_lt hr_pos)⟩
    calc Q_in.card
        = (Q_in : Set (Sym2 V × Sym2 V)).ncard := (Set.ncard_coe_finset Q_in).symm
      _ = (emb '' (Q_in : Set (Sym2 V × Sym2 V))).ncard := (Set.ncard_image_of_injective _ hemb_inj).symm
      _ ≤ In.ncard := Set.ncard_le_ncard hmaps hIn_fin
  have hD'_union : D'.crossings = Out' ∪ In' := by
    ext c
    by_cases h : c.2.2 ∈ Metric.closedBall p r
    · simp only [Out', In', mem_union, mem_ofPred_eq, h, not_true_eq_false, and_false, false_or, and_true]
    · simp only [Out', In', mem_union, mem_ofPred_eq, h, not_false_eq_true, and_true, and_false, or_false]
  have hD_union : D.crossings = Out ∪ In := by
    ext c
    by_cases h : c.2.2 ∈ Metric.closedBall p r
    · simp only [Out, In, mem_union, mem_ofPred_eq, h, not_true_eq_false, and_false, false_or, and_true]
    · simp only [Out, In, mem_union, mem_ofPred_eq, h, not_false_eq_true, and_true, and_false, or_false]
  have hD'_disj : Disjoint Out' In' := by
    rw [Set.disjoint_left]; rintro c hc1 hc2; exact hc1.2 hc2.2
  have hD_disj : Disjoint Out In := by
    rw [Set.disjoint_left]; rintro c hc1 hc2; exact hc1.2 hc2.2
  have hD'_good : D'.Good := by
    show D'.crossings.Finite
    rw [hD'_union]
    exact hOut'_fin.union hIn'_fin
  have hD'_card : D'.crossings.ncard = Out'.ncard + In'.ncard := by
    rw [hD'_union, Set.ncard_union_eq hD'_disj hOut'_fin hIn'_fin]
  have hD_card : D.crossings.ncard = Out.ncard + In.ncard := by
    rw [hD_union, Set.ncard_union_eq hD_disj hOut_fin hIn_fin]
  refine ⟨hD'_good, ?_⟩
  omega

/-- Local uncrossing of two adjacent edges at a common interior point `p`, even in the presence
of arbitrary multiple crossings through `p`. -/
lemma exists_fewer_crossings_of_adj_crossing
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : Drawing G) (hD : D.Good)
    {u v1 v2 : V} (hadj1 : G.Adj u v1) (hadj2 : G.Adj u v2) (hv12 : v1 ≠ v2)
    {p : P} (hp1 : p ∈ D.inner s(u, v1)) (hp2 : p ∈ D.inner s(u, v2)) :
    ∃ D' : Drawing G, D'.Good ∧ D'.crossings.ncard + 2 ≤ D.crossings.ncard := by
  classical
  have hDfin : D.crossings.Finite := hD
  let d1 : G.Dart := ⟨(u, v1), hadj1⟩
  let d2 : G.Dart := ⟨(u, v2), hadj2⟩
  let e1 : Sym2 V := s(u, v1)
  let e2 : Sym2 V := s(u, v2)
  have he1_mem : e1 ∈ G.edgeSet := hadj1
  have he2_mem : e2 ∈ G.edgeSet := hadj2
  have he12 : e1 ≠ e2 := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hv12 h2
    · exact hadj2.ne h1
  have hp_avoid : p ∉ range D.pos := by
    have hp1' : p ∈ D.inner d1.edge := hp1
    rw [inner_eq_image_dart] at hp1'
    rcases hp1' with ⟨t, ht, rfl⟩
    exact D.arc_avoids d1 t ht
  obtain ⟨r, hr_pos, hr_vert, hr_other, hr_cross⟩ := exists_ball_radius D hD hp_avoid
  let K : Finset (Sym2 V) := Finset.univ.filter (fun e => e ∈ G.edgeSet ∧ p ∈ D.inner e)
  have he1_K : e1 ∈ K := by simp [K, he1_mem, e1, hp1]
  have he2_K : e2 ∈ K := by simp [K, he2_mem, e2, hp2]
  have hK_edge : ∀ {e}, e ∈ K → e ∈ G.edgeSet := fun he => (Finset.mem_filter.mp he).2.1
  have hK_inner : ∀ {e}, e ∈ K → p ∈ D.inner e := fun he => (Finset.mem_filter.mp he).2.2
  have hK_iff : ∀ {e}, e ∈ G.edgeSet → p ∈ D.inner e → e ∈ K := fun h1 h2 => by simp [K, h1, h2]
  have hex_dart : ∀ e : Sym2 V, e ∈ G.edgeSet → ∃ d : G.Dart, d.edge = e := by
    intro e he
    induction e using Sym2.ind with
    | _ x y => exact ⟨⟨(x, y), he⟩, rfl⟩
  let cDart : (e : Sym2 V) → e ∈ G.edgeSet → G.Dart := fun e he =>
    if e = e1 then d1 else if e = e2 then d2 else Classical.choose (hex_dart e he)
  have hcDart_edge : ∀ (e : Sym2 V) (he : e ∈ G.edgeSet), (cDart e he).edge = e := by
    intro e he
    dsimp only [cDart]
    split_ifs with h1 h2
    · rw [h1]; rfl
    · rw [h2]; rfl
    · exact Classical.choose_spec (hex_dart e he)
  have hcDart_e1 : cDart e1 he1_mem = d1 := by simp [cDart]
  have hcDart_e2 : cDart e2 he2_mem = d2 := by simp [cDart, he12.symm]
  have hex_ee : ∀ e : Sym2 V, ∃ s1 s2 : unitInterval,
      ∀ he : e ∈ K,
        0 < (s1 : ℝ) ∧ s1 < s2 ∧ (s2 : ℝ) < 1 ∧
        dist (D.arc (cDart e (hK_edge he)) s1) p = r ∧
        dist (D.arc (cDart e (hK_edge he)) s2) p = r ∧
        (∀ t : unitInterval, t < s1 → r < dist (D.arc (cDart e (hK_edge he)) t) p) ∧
        (∀ t : unitInterval, s2 < t → r < dist (D.arc (cDart e (hK_edge he)) t) p) := by
    intro e
    by_cases he : e ∈ K
    · let d := cDart e (hK_edge he)
      have hp_d : p ∈ D.inner d.edge := by rw [hcDart_edge e (hK_edge he)]; exact hK_inner he
      rw [inner_eq_image_dart] at hp_d
      obtain ⟨t0, _, ht0⟩ := hp_d
      obtain ⟨s1, s2, hs10, hs1t, hts2, hs21, hd1, hd2, ho1, ho2⟩ :=
        exists_entry_exit_ball hr_pos (D.arc d) t0 ht0 (hr_vert d.fst) (hr_vert d.snd)
      exact ⟨s1, s2, fun _ => ⟨hs10, lt_trans hs1t hts2, hs21, hd1, hd2, ho1, ho2⟩⟩
    · exact ⟨0, 0, fun h => absurd h he⟩
  choose s1 s2 hee using hex_ee
  let a : Sym2 V → P := fun e =>
    if he : e ∈ K then D.arc (cDart e (hK_edge he)) (s1 e) else p
  let b : Sym2 V → P := fun e =>
    if he : e ∈ K then D.arc (cDart e (hK_edge he)) (s2 e) else p
  let A : Sym2 V → Set P := fun e =>
    if he : e ∈ K then
      (D.arc (cDart e (hK_edge he))) '' {t : unitInterval | 0 < (t : ℝ) ∧ t < s1 e}
    else ∅
  let B : Sym2 V → Set P := fun e =>
    if he : e ∈ K then
      (D.arc (cDart e (hK_edge he))) '' {t : unitInterval | s2 e < t ∧ (t : ℝ) < 1}
    else ∅
  have ha_eq : ∀ {e} (he : e ∈ K), a e = D.arc (cDart e (hK_edge he)) (s1 e) :=
    fun he => dif_pos he
  have hb_eq : ∀ {e} (he : e ∈ K), b e = D.arc (cDart e (hK_edge he)) (s2 e) :=
    fun he => dif_pos he
  have hA_eq : ∀ {e} (he : e ∈ K),
      A e = (D.arc (cDart e (hK_edge he))) '' {t : unitInterval | 0 < (t : ℝ) ∧ t < s1 e} :=
    fun he => dif_pos he
  have hB_eq : ∀ {e} (he : e ∈ K),
      B e = (D.arc (cDart e (hK_edge he))) '' {t : unitInterval | s2 e < t ∧ (t : ℝ) < 1} :=
    fun he => dif_pos he
  have hdist_a : ∀ {e}, e ∈ K → dist (a e) p = r := fun he => by
    rw [ha_eq he]; exact (hee _ he).2.2.2.1
  have hdist_b : ∀ {e}, e ∈ K → dist (b e) p = r := fun he => by
    rw [hb_eq he]; exact (hee _ he).2.2.2.2.1
  have ha_mem : ∀ {e}, e ∈ K → a e ∈ D.inner e := by
    intro e he
    let d := cDart e (hK_edge he)
    have hmem : D.arc d (s1 e) ∈ D.inner d.edge := by
      rw [inner_eq_image_dart]
      exact ⟨s1 e, ⟨(hee e he).1, lt_trans (hee e he).2.1 (hee e he).2.2.1⟩, rfl⟩
    rw [ha_eq he]; rwa [hcDart_edge e (hK_edge he)] at hmem
  have hb_mem : ∀ {e}, e ∈ K → b e ∈ D.inner e := by
    intro e he
    let d := cDart e (hK_edge he)
    have hmem : D.arc d (s2 e) ∈ D.inner d.edge := by
      rw [inner_eq_image_dart]
      exact ⟨s2 e, ⟨lt_trans (hee e he).1 (hee e he).2.1, (hee e he).2.2.1⟩, rfl⟩
    rw [hb_eq he]; rwa [hcDart_edge e (hK_edge he)] at hmem
  have hA_sub : ∀ {e}, e ∈ K → A e ⊆ D.inner e := by
    intro e he x hx
    rw [hA_eq he] at hx
    rcases hx with ⟨t, ⟨ht0, hts⟩, rfl⟩
    let d := cDart e (hK_edge he)
    have hmem : D.arc d t ∈ D.inner d.edge := by
      rw [inner_eq_image_dart]
      exact ⟨t, ⟨ht0, lt_trans hts (lt_trans (hee e he).2.1 (hee e he).2.2.1)⟩, rfl⟩
    rwa [hcDart_edge e (hK_edge he)] at hmem
  have hB_sub : ∀ {e}, e ∈ K → B e ⊆ D.inner e := by
    intro e he x hx
    rw [hB_eq he] at hx
    rcases hx with ⟨t, ⟨hts, ht1⟩, rfl⟩
    let d := cDart e (hK_edge he)
    have hmem : D.arc d t ∈ D.inner d.edge := by
      rw [inner_eq_image_dart]
      exact ⟨t, ⟨lt_trans (lt_trans (hee e he).1 (hee e he).2.1) hts, ht1⟩, rfl⟩
    rwa [hcDart_edge e (hK_edge he)] at hmem
  have hA_out : ∀ {e}, e ∈ K → ∀ x ∈ A e, r < dist x p := by
    intro e he x hx
    rw [hA_eq he] at hx
    rcases hx with ⟨t, ⟨_, hts⟩, rfl⟩
    exact (hee e he).2.2.2.2.2.1 t hts
  have hB_out : ∀ {e}, e ∈ K → ∀ x ∈ B e, r < dist x p := by
    intro e he x hx
    rw [hB_eq he] at hx
    rcases hx with ⟨t, ⟨hts, _⟩, rfl⟩
    exact (hee e he).2.2.2.2.2.2 t hts
  have hAB_disj : ∀ {e}, e ∈ K → Disjoint (A e) (B e) := by
    intro e he
    rw [Set.disjoint_left]
    intro x hxA hxB
    rw [hA_eq he] at hxA; rw [hB_eq he] at hxB
    rcases hxA with ⟨t1, ⟨_, ht1⟩, rfl⟩
    rcases hxB with ⟨t2, ⟨ht2, _⟩, heq⟩
    have ht12 : t1 = t2 := D.arc_inj _ heq.symm
    subst ht12
    exact not_lt_of_gt (lt_trans ht1 (hee e he).2.1) ht2
  have hab_ne : ∀ {e}, e ∈ K → a e ≠ b e := by
    intro e he h
    rw [ha_eq he, hb_eq he] at h
    exact ne_of_lt (hee e he).2.1 (D.arc_inj _ h)
  have hcircle_disj : ∀ {e e' : Sym2 V}, e ∈ K → e' ∈ K → e ≠ e' →
      a e ≠ a e' ∧ a e ≠ b e' ∧ b e ≠ a e' ∧ b e ≠ b e' := by
    intro e e' he he' hne
    have hkill : ∀ x, dist x p = r → x ∈ D.inner e → x ∈ D.inner e' → False := by
      intro x hdx hx1 hx2
      have hc : (e, e', x) ∈ D.crossings := ⟨hK_edge he, hK_edge he', hne, hx1, hx2⟩
      have hxp : x ≠ p := fun h => by rw [h, dist_self] at hdx; linarith
      have hlt := hr_cross (e, e', x) hc hxp
      linarith
    refine ⟨fun h => hkill _ (hdist_a he) (ha_mem he) (h ▸ ha_mem he'),
            fun h => hkill _ (hdist_a he) (ha_mem he) (h ▸ hb_mem he'),
            fun h => hkill _ (hdist_b he) (hb_mem he) (h ▸ ha_mem he'),
            fun h => hkill _ (hdist_b he) (hb_mem he) (h ▸ hb_mem he')⟩
  have h4 := hcircle_disj he1_K he2_K he12
  have hchord_cases := chord_disjoint_of_sphere
    (hdist_a he1_K) (hdist_b he1_K) (hdist_a he2_K) (hdist_b he2_K)
    (hab_ne he1_K) h4.1 h4.2.1 h4.2.2.1 h4.2.2.2 (hab_ne he2_K)
  have hex_tau : ∃ τ : Equiv.Perm (Sym2 V),
      (τ = 1 ∨ τ = Equiv.swap e1 e2) ∧
      Disjoint (segment ℝ (a (τ e1)) (b e1)) (segment ℝ (a (τ e2)) (b e2)) := by
    rcases hchord_cases with hdisj | hdisj
    · exact ⟨1, Or.inl rfl, hdisj⟩
    · refine ⟨Equiv.swap e1 e2, Or.inr rfl, ?_⟩
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hdisj.symm
  obtain ⟨τ, hτ_case, hτ_disj⟩ := hex_tau
  have hτ_K : ∀ {e}, e ∈ K → τ e ∈ K := by
    intro e he
    rcases hτ_case with rfl | rfl
    · exact he
    · by_cases h1 : e = e1
      · subst h1; simpa using he2_K
      · by_cases h2 : e = e2
        · subst h2; simpa using he1_K
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact he
  have hτ_fst : ∀ (e : Sym2 V) (he : e ∈ K),
      (cDart (τ e) (hK_edge (hτ_K he))).fst = (cDart e (hK_edge he)).fst := by
    intro e he
    rcases hτ_case with rfl | rfl
    · rfl
    · by_cases h1 : e = e1
      · subst h1
        have hswap : Equiv.swap e1 e2 e1 = e2 := Equiv.swap_apply_left e1 e2
        simp only [hswap, hcDart_e1, hcDart_e2]; rfl
      · by_cases h2 : e = e2
        · subst h2
          have hswap : Equiv.swap e1 e2 e2 = e1 := Equiv.swap_apply_right e1 e2
          simp only [hswap, hcDart_e1, hcDart_e2]; rfl
        · have hswap : Equiv.swap e1 e2 e = e := Equiv.swap_apply_of_ne_of_ne h1 h2
          simp only [hswap]
  have hex_new : ∀ (e : Sym2 V) (he : e ∈ K),
      ∃ γ : Path (D.pos (cDart e (hK_edge he)).fst) (D.pos (cDart e (hK_edge he)).snd),
        Function.Injective γ ∧
        γ '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} ⊆
          A (τ e) ∪ segment ℝ (a (τ e)) (b e) ∪ B e := by
    intro e he
    have heτ : τ e ∈ K := hτ_K he
    let d_src := cDart (τ e) (hK_edge heτ)
    let d_dst := cDart e (hK_edge he)
    have hfst : D.pos d_src.fst = D.pos d_dst.fst := congrArg D.pos (hτ_fst e he)
    have hne_end : D.pos d_src.fst ≠ D.pos d_dst.snd := by
      rw [hfst]; exact D.pos_inj.ne d_dst.adj.ne
    have hab_τ : D.arc d_src (s1 (τ e)) ≠ D.arc d_dst (s2 e) := by
      rw [← ha_eq heτ, ← hb_eq he]
      by_cases hEq : τ e = e
      · rw [hEq]; exact hab_ne he
      · exact (hcircle_disj heτ he hEq).2.1
    have hfin_inter : ((D.arc d_src '' {t : unitInterval | t < s1 (τ e)}) ∩
        (D.arc d_dst '' {t : unitInterval | s2 e < t})).Finite := by
      by_cases hEq : τ e = e
      · have hempty : ((D.arc d_src '' {t : unitInterval | t < s1 (τ e)}) ∩
            (D.arc d_dst '' {t : unitInterval | s2 e < t})) = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_image, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          rintro ⟨t1, ht1, rfl⟩ ⟨t2, ht2, heq⟩
          have hd_eq : d_src = d_dst := by
            dsimp only [d_src, d_dst]; simp only [hEq]
          rw [hd_eq] at heq
          have ht12 : t1 = t2 := D.arc_inj d_dst heq.symm
          subst ht12
          rw [hEq] at ht1
          exact not_lt_of_gt (lt_trans ht1 (hee e he).2.1) ht2
        rw [hempty]; exact finite_empty
      · have hsub : ((D.arc d_src '' {t : unitInterval | t < s1 (τ e)}) ∩
            (D.arc d_dst '' {t : unitInterval | s2 e < t})) ⊆
            range D.pos ∪ (fun c : Sym2 V × Sym2 V × P => c.2.2) '' D.crossings := by
          rintro x ⟨⟨t1, ht1, rfl⟩, ⟨t2, ht2, heq⟩⟩
          by_cases ht10 : (t1 : ℝ) = 0
          · left
            have h0 : t1 = 0 := Subtype.ext ht10
            rw [h0, (D.arc d_src).source]; exact mem_range_self _
          · by_cases ht21 : (t2 : ℝ) = 1
            · left
              have h1 : t2 = 1 := Subtype.ext ht21
              rw [← heq, h1, (D.arc d_dst).target]; exact mem_range_self _
            · right
              have hx1 : D.arc d_src t1 ∈ D.inner (τ e) := by
                have hm : D.arc d_src t1 ∈ D.inner d_src.edge := by
                  rw [inner_eq_image_dart]
                  exact ⟨t1, ⟨lt_of_le_of_ne t1.2.1 (Ne.symm ht10),
                    lt_trans ht1 (lt_trans (hee _ heτ).2.1 (hee _ heτ).2.2.1)⟩, rfl⟩
                rwa [hcDart_edge (τ e) (hK_edge heτ)] at hm
              have hx2 : D.arc d_src t1 ∈ D.inner e := by
                have hm : D.arc d_dst t2 ∈ D.inner d_dst.edge := by
                  rw [inner_eq_image_dart]
                  exact ⟨t2, ⟨lt_trans (lt_trans (hee _ he).1 (hee _ he).2.1) ht2,
                    lt_of_le_of_ne t2.2.2 ht21⟩, rfl⟩
                rw [heq] at hm
                rwa [hcDart_edge e (hK_edge he)] at hm
              exact ⟨(τ e, e, D.arc d_src t1), ⟨hK_edge heτ, hK_edge he, hEq, hx1, hx2⟩, rfl⟩
        exact ((Set.finite_range D.pos).union (hDfin.image _)).subset hsub
    obtain ⟨γ0, hγ0_inj, hγ0_sub⟩ := exists_injective_splice hne_end
      (D.arc d_src) (D.arc_inj d_src) (s1 (τ e)) (hee _ heτ).1
      (D.arc d_dst) (D.arc_inj d_dst) (s2 e) (hee _ he).2.2.1
      (hee _ heτ).2.2.2.1 (hee _ he).2.2.2.2.1 hab_τ
      (hee _ heτ).2.2.2.2.2.1 (hee _ he).2.2.2.2.2.2 hfin_inter
    refine ⟨pathCast γ0 hfst rfl, pathCast_inj γ0 hfst rfl hγ0_inj, ?_⟩
    rw [hA_eq heτ, ha_eq heτ, hb_eq he, hB_eq he]
    exact hγ0_sub
  choose newArc hnew_inj hnew_sub using hex_new
  have hnew_avoids : ∀ e (he : e ∈ K) (t : unitInterval), (t : ℝ) ∈ Ioo (0 : ℝ) 1 →
      newArc e he t ∉ range D.pos := by
    intro e he t ht
    have hx := hnew_sub e he ⟨t, ht, rfl⟩
    rcases hx with (hxA | hxS) | hxB
    · have hxD := hA_sub (hτ_K he) hxA
      simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq] at hxD
      rcases hxD with ⟨d', _, t', ht', heq⟩
      rw [← heq]; exact D.arc_avoids d' t' ht'
    · rintro ⟨v, hv⟩
      rw [segment_eq_image] at hxS
      rcases hxS with ⟨u', ⟨hu0, hu1⟩, hu_eq⟩
      dsimp only at hu_eq
      have hle := dist_convex_le_of_sphere (hdist_a (hτ_K he)) (hdist_b he) hu0 hu1
      rw [hu_eq, ← hv] at hle
      linarith [hr_vert v]
    · have hxD := hB_sub he hxB
      simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq] at hxD
      rcases hxD with ⟨d', _, t', ht', heq⟩
      rw [← heq]; exact D.arc_avoids d' t' ht'
  obtain ⟨D', hD'_K_eq, hD'_notK⟩ :=
    build_modified_drawing D K cDart hcDart_edge hK_edge newArc hnew_inj hnew_avoids
  have hD'_K_sub : ∀ {e}, e ∈ K → D'.inner e ⊆ A (τ e) ∪ segment ℝ (a (τ e)) (b e) ∪ B e := by
    intro e he; rw [hD'_K_eq e he]; exact hnew_sub e he
  have hr_other_K : ∀ e ∈ G.edgeSet, e ∉ K → ∀ x ∈ D.inner e, r < dist x p := by
    intro e he hnotK x hx
    exact hr_other e he (fun hp => hnotK (hK_iff he hp)) x hx
  have hdrop := crossings_drop_of_chord_replacement D D' hD hr_pos e1 e2 he12 K he1_K he2_K
    hK_edge hK_inner hr_other_K
    a b A B τ hτ_case hτ_disj hdist_a hdist_b hab_ne hcircle_disj
    hA_sub hB_sub hA_out hB_out hAB_disj hD'_K_sub (fun {e} he hnotK => hD'_notK e he hnotK)
  exact ⟨D', hdrop.1, hdrop.2⟩



lemma even_card_of_fpf_invol {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x) (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  generalize hk : s.card = k
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    by_cases hempty : s = ∅
    · subst hempty; simp [← hk]
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      let s' := (s.erase x).erase (f x)
      have hfx : f x ∈ s := hmem x hx
      have hfx_ne : f x ≠ x := hne x hx
      have hfx_mem' : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfx⟩
      have hcard' : s'.card + 2 = s.card := by
        have h1 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx_mem'
        have h2 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        omega
      have heven' : Even s'.card := by
        refine ih s'.card (by omega) s' ?_ ?_ ?_ rfl
        · intro y hy
          have hy1 := Finset.mem_erase.mp hy
          have hy2 := Finset.mem_erase.mp hy1.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hy2.2⟩⟩
          · intro heq
            have : y = x := by rw [← hinv y hy2.2, heq, hinv x hx]
            exact hy2.1 this
          · intro heq
            have : y = f x := by rw [← hinv y hy2.2, heq]
            exact hy1.1 this
        · intro y hy
          exact hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        · intro y hy
          exact hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      rcases heven' with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩

lemma even_crossings_ncard {V : Type} {G : SimpleGraph V} (D : Drawing G) (hD : D.Good) :
    Even D.crossings.ncard := by
  classical
  have hfin : D.crossings.Finite := hD
  rw [Set.ncard_eq_toFinset_card D.crossings hfin]
  refine even_card_of_fpf_invol hfin.toFinset (fun c => (c.2.1, c.1, c.2.2)) ?_ ?_ ?_
  · intro c hc
    rw [Set.Finite.mem_toFinset] at hc ⊢
    exact ⟨hc.2.1, hc.1, hc.2.2.1.symm, hc.2.2.2.2, hc.2.2.2.1⟩
  · intro c _; rfl
  · intro c hc heq
    rw [Set.Finite.mem_toFinset] at hc
    exact hc.2.2.1 (congrArg Prod.fst heq).symm

lemma exists_good_drawing_completeBipartiteGraph (m n : ℕ) :
    ∃ D : Drawing (completeBipartiteGraph (Fin m) (Fin n)), D.Good := by
  let pos : Fin m ⊕ Fin n → P := fun v =>
    match v with
    | Sum.inl i => WithLp.toLp 2 ![((i.val + 1 : ℕ) : ℝ), 0]
    | Sum.inr j => WithLp.toLp 2 ![0, ((j.val + 1 : ℕ) : ℝ)]
  have hpos_inj : Function.Injective pos := by
    intro v1 v2 h
    cases v1 with
    | inl i1 =>
      cases v2 with
      | inl i2 =>
        have h0 := congrArg (fun p : P => p.ofLp 0) h
        change ((i1.val + 1 : ℕ) : ℝ) = ((i2.val + 1 : ℕ) : ℝ) at h0
        have : i1.val + 1 = i2.val + 1 := by exact_mod_cast h0
        exact congrArg Sum.inl (Fin.ext (by omega))
      | inr j2 =>
        have h0 := congrArg (fun p : P => p.ofLp 0) h
        have hpos : (0 : ℝ) < ((i1.val + 1 : ℕ) : ℝ) := by positivity
        change ((i1.val + 1 : ℕ) : ℝ) = 0 at h0
        linarith
    | inr j1 =>
      cases v2 with
      | inl i2 =>
        have h0 := congrArg (fun p : P => p.ofLp 0) h
        have hpos : (0 : ℝ) < ((i2.val + 1 : ℕ) : ℝ) := by positivity
        change (0 : ℝ) = ((i2.val + 1 : ℕ) : ℝ) at h0
        linarith
      | inr j2 =>
        have h1 := congrArg (fun p : P => p.ofLp 1) h
        change ((j1.val + 1 : ℕ) : ℝ) = ((j2.val + 1 : ℕ) : ℝ) at h1
        have : j1.val + 1 = j2.val + 1 := by exact_mod_cast h1
        exact congrArg Sum.inr (Fin.ext (by omega))
  let D : Drawing (completeBipartiteGraph (Fin m) (Fin n)) := {
    pos := pos
    pos_inj := hpos_inj
    arc := fun d => {
      toFun := fun t => (1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd
      continuous_toFun :=
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      source' := by simp
      target' := by simp
    }
    arc_inj := fun d t1 t2 heq => by
      have hne : pos d.snd - pos d.fst ≠ 0 := sub_ne_zero.mpr (hpos_inj.ne d.adj.ne.symm)
      have hsub : ((t1 : ℝ) - (t2 : ℝ)) • (pos d.snd - pos d.fst) = 0 := by
        have h1 : (1 - (t1 : ℝ)) • pos d.fst + (t1 : ℝ) • pos d.snd =
            pos d.fst + (t1 : ℝ) • (pos d.snd - pos d.fst) := by module
        have h2 : (1 - (t2 : ℝ)) • pos d.fst + (t2 : ℝ) • pos d.snd =
            pos d.fst + (t2 : ℝ) • (pos d.snd - pos d.fst) := by module
        dsimp only [Path.coe_mk_mk] at heq
        rw [h1, h2] at heq
        have h3 := add_left_cancel heq
        rw [sub_smul, h3, sub_self]
      have h0 : (t1 : ℝ) - (t2 : ℝ) = 0 := (smul_eq_zero.mp hsub).resolve_right hne
      exact Subtype.ext (sub_eq_zero.mp h0)
    arc_symm := fun d => by
      apply Path.ext; funext t
      change (1 - (t : ℝ)) • pos d.snd + (t : ℝ) • pos d.fst =
        (1 - (1 - (t : ℝ))) • pos d.fst + (1 - (t : ℝ)) • pos d.snd
      module
    arc_avoids := fun d t ⟨ht0, ht1⟩ ⟨v, hv⟩ => by
      have hpos_x : 0 < ((1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd).ofLp 0 := by
        rcases d with ⟨⟨u, w⟩, hadj⟩
        cases u with
        | inl i =>
          cases w with
          | inl _ => simp [completeBipartiteGraph] at hadj
          | inr j =>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_zero]
            have : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
            nlinarith
        | inr j =>
          cases w with
          | inl i =>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_zero]
            have : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
            nlinarith
          | inr _ => simp [completeBipartiteGraph] at hadj
      have hpos_y : 0 < ((1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd).ofLp 1 := by
        rcases d with ⟨⟨u, w⟩, hadj⟩
        cases u with
        | inl i =>
          cases w with
          | inl _ => simp [completeBipartiteGraph] at hadj
          | inr j =>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_one,
              Matrix.cons_val_zero]
            have : (0 : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by positivity
            nlinarith
        | inr j =>
          cases w with
          | inl i =>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_one,
              Matrix.cons_val_zero]
            have : (0 : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by positivity
            nlinarith
          | inr _ => simp [completeBipartiteGraph] at hadj
      cases v with
      | inl i =>
        have h1 := congrArg (fun p : P => p.ofLp 1) hv
        dsimp only [Path.coe_mk_mk] at h1
        change (0 : ℝ) = _ at h1
        linarith
      | inr j =>
        have h0 := congrArg (fun p : P => p.ofLp 0) hv
        dsimp only [Path.coe_mk_mk] at h0
        change (0 : ℝ) = _ at h0
        linarith
  }
  have hedge_form : ∀ e : Sym2 (Fin m ⊕ Fin n),
      e ∈ (completeBipartiteGraph (Fin m) (Fin n)).edgeSet →
        ∃ i : Fin m, ∃ j : Fin n, e = s(Sum.inl i, Sum.inr j) := by
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      cases u with
      | inl i =>
        cases w with
        | inl _ => simp [completeBipartiteGraph] at he
        | inr j => exact ⟨i, j, rfl⟩
      | inr j =>
        cases w with
        | inl i => exact ⟨i, j, Sym2.eq_swap⟩
        | inr _ => simp [completeBipartiteGraph] at he
  have hinner_eq : ∀ (i : Fin m) (j : Fin n) (p : P),
      p ∈ D.inner s(Sum.inl i, Sum.inr j) →
        ∃ u : ℝ, 0 < u ∧ u < 1 ∧
          p.ofLp 0 = u * ((i.val + 1 : ℕ) : ℝ) ∧
          p.ofLp 1 = (1 - u) * ((j.val + 1 : ℕ) : ℝ) := by
    intro i j p hp
    simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq] at hp
    rcases hp with ⟨d, hd, t, ⟨ht0, ht1⟩, rfl⟩
    have hedge : s(d.fst, d.snd) = s(Sum.inl i, Sum.inr j) := hd
    rw [Sym2.eq_iff] at hedge
    rcases hedge with ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩
    · refine ⟨1 - (t : ℝ), by linarith, by linarith, ?_, ?_⟩ <;> simp [D, pos, hfst, hsnd]
    · refine ⟨(t : ℝ), ht0, ht1, ?_, ?_⟩ <;> simp [D, pos, hfst, hsnd]
  let proj : Sym2 (Fin m ⊕ Fin n) × Sym2 (Fin m ⊕ Fin n) × P →
      Sym2 (Fin m ⊕ Fin n) × Sym2 (Fin m ⊕ Fin n) := fun q => (q.1, q.2.1)
  have hproj_inj : Set.InjOn proj D.crossings := by
    rintro ⟨e1, e2, p1⟩ hp1 ⟨e1', e2', p2⟩ hp2 heq
    simp only [proj, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    obtain ⟨i1, j1, rfl⟩ := hedge_form e1 hp1.1
    obtain ⟨i2, j2, rfl⟩ := hedge_form e2 hp1.2.1
    have huniq : ∀ p : P, p ∈ D.inner s(Sum.inl i1, Sum.inr j1) →
        p ∈ D.inner s(Sum.inl i2, Sum.inr j2) →
        p.ofLp 0 = (((i1.val + 1 : ℕ) : ℝ) * ((i2.val + 1 : ℕ) : ℝ) *
          (((j2.val + 1 : ℕ) : ℝ) - ((j1.val + 1 : ℕ) : ℝ))) /
          (((i1.val + 1 : ℕ) : ℝ) * ((j2.val + 1 : ℕ) : ℝ) -
           ((i2.val + 1 : ℕ) : ℝ) * ((j1.val + 1 : ℕ) : ℝ)) ∧
        p.ofLp 1 = (((j1.val + 1 : ℕ) : ℝ) * ((j2.val + 1 : ℕ) : ℝ) *
          (((i1.val + 1 : ℕ) : ℝ) - ((i2.val + 1 : ℕ) : ℝ))) /
          (((i1.val + 1 : ℕ) : ℝ) * ((j2.val + 1 : ℕ) : ℝ) -
           ((i2.val + 1 : ℕ) : ℝ) * ((j1.val + 1 : ℕ) : ℝ)) := by
      intro p hpa hpb
      obtain ⟨u1, hu10, hu11, hx1, hy1⟩ := hinner_eq i1 j1 p hpa
      obtain ⟨u2, hu20, hu21, hx2, hy2⟩ := hinner_eq i2 j2 p hpb
      set a1 : ℝ := ((i1.val + 1 : ℕ) : ℝ)
      set b1 : ℝ := ((j1.val + 1 : ℕ) : ℝ)
      set a2 : ℝ := ((i2.val + 1 : ℕ) : ℝ)
      set b2 : ℝ := ((j2.val + 1 : ℕ) : ℝ)
      have ha1 : 0 < a1 := by positivity
      have hb1 : 0 < b1 := by positivity
      have ha2 : 0 < a2 := by positivity
      have hb2 : 0 < b2 := by positivity
      have heqx : u1 * a1 = u2 * a2 := hx1.symm.trans hx2
      have heqy : (1 - u1) * b1 = (1 - u2) * b2 := hy1.symm.trans hy2
      have hu1_eq : u1 * (a1 * b2 - a2 * b1) = a2 * (b2 - b1) := by
        linear_combination b2 * heqx + a2 * heqy
      have hdet : a1 * b2 - a2 * b1 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hu1_eq
        have hb : b2 = b1 := by
          have : b2 - b1 = 0 := (mul_eq_zero.mp hu1_eq.symm).resolve_left (ne_of_gt ha2)
          linarith
        have ha : a1 = a2 := by
          have : (a1 - a2) * b1 = 0 := by linear_combination h0 - a1 * hb
          have : a1 - a2 = 0 := (mul_eq_zero.mp this).resolve_right (ne_of_gt hb1)
          linarith
        have hi : i1 = i2 := Fin.ext (by
          have ha' : ((i1.val + 1 : ℕ) : ℝ) = ((i2.val + 1 : ℕ) : ℝ) := ha
          have : i1.val + 1 = i2.val + 1 := by exact_mod_cast ha'
          omega)
        have hj : j1 = j2 := Fin.ext (by
          have hb' : ((j2.val + 1 : ℕ) : ℝ) = ((j1.val + 1 : ℕ) : ℝ) := hb
          have : j2.val + 1 = j1.val + 1 := by exact_mod_cast hb'
          omega)
        exact hp1.2.2.1 (by rw [hi, hj])
      have hu1_val : u1 = a2 * (b2 - b1) / (a1 * b2 - a2 * b1) :=
        eq_div_of_mul_eq hdet hu1_eq
      constructor
      · rw [hx1, hu1_val]; ring
      · rw [hy1, hu1_val, one_sub_div hdet]; ring
    obtain ⟨h1x, h1y⟩ := huniq p1 hp1.2.2.2.1 hp1.2.2.2.2
    obtain ⟨h2x, h2y⟩ := huniq p2 hp2.2.2.2.1 hp2.2.2.2.2
    have hp : p1 = p2 := by
      ext k; fin_cases k
      · exact h1x.trans h2x.symm
      · exact h1y.trans h2y.symm
    rw [hp]
  exact ⟨D, (Set.toFinite (proj '' D.crossings)).of_finite_image hproj_inj⟩

lemma exists_drawing_pullback_emb {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) (D : Drawing H) (hD : D.Good) :
    ∃ D' : Drawing G, D'.Good ∧
      D'.crossings.ncard ≤
        {c ∈ D.crossings | c.1 ∈ (Sym2.map e) '' G.edgeSet ∧
          c.2.1 ∈ (Sym2.map e) '' G.edgeSet}.ncard := by
  let mapD : G.Dart → H.Dart := fun d => ⟨(e d.fst, e d.snd), e.map_rel_iff.mpr d.adj⟩
  let D' : Drawing G := {
    pos := fun v => D.pos (e v)
    pos_inj := D.pos_inj.comp e.injective
    arc := fun d => D.arc (mapD d)
    arc_inj := fun d => D.arc_inj (mapD d)
    arc_symm := fun d => D.arc_symm (mapD d)
    arc_avoids := fun d t ht ⟨v, hv⟩ => D.arc_avoids (mapD d) t ht ⟨e v, hv⟩
  }
  let f : Sym2 V × Sym2 V × P → Sym2 W × Sym2 W × P :=
    fun p => (Sym2.map e p.1, Sym2.map e p.2.1, p.2.2)
  have hf_inj : Function.Injective f := by
    intro p q h
    rcases p with ⟨a1, b1, x1⟩
    rcases q with ⟨a2, b2, x2⟩
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (Sym2.map.injective e.injective h.1)
      (Prod.ext (Sym2.map.injective e.injective h.2.1) h.2.2)
  have hinner : ∀ u : Sym2 V, D'.inner u ⊆ D.inner (Sym2.map e u) := by
    intro u x hx
    simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq] at hx ⊢
    rcases hx with ⟨d, hd, t, ht, rfl⟩
    refine ⟨mapD d, ?_, t, ht, rfl⟩
    rw [← hd]; rfl
  have hedge : ∀ u : Sym2 V, u ∈ G.edgeSet → Sym2.map e u ∈ H.edgeSet := by
    intro u hu
    induction u using Sym2.ind with
    | _ a b => exact e.map_rel_iff.mpr hu
  let T := {c ∈ D.crossings | c.1 ∈ (Sym2.map e) '' G.edgeSet ∧ c.2.1 ∈ (Sym2.map e) '' G.edgeSet}
  have hmaps : MapsTo f D'.crossings T := by
    rintro ⟨e1, e2, x⟩ ⟨he1, he2, hne, hx1, hx2⟩
    refine ⟨⟨hedge e1 he1, hedge e2 he2, ?_, hinner e1 hx1, hinner e2 hx2⟩,
      ⟨e1, he1, rfl⟩, ⟨e2, he2, rfl⟩⟩
    intro h; exact hne (Sym2.map.injective e.injective h)
  have hT_fin : T.Finite := hD.subset (fun _ hc => hc.1)
  have hfin : D'.crossings.Finite :=
    (hT_fin.subset hmaps.image_subset).of_finite_image hf_inj.injOn
  have hcard : D'.crossings.ncard ≤ T.ncard := by
    calc D'.crossings.ncard
        = (f '' D'.crossings).ncard := (Set.ncard_image_of_injective _ hf_inj).symm
      _ ≤ T.ncard := Set.ncard_le_ncard hmaps.image_subset hT_fin
  exact ⟨D', hfin, hcard⟩

lemma kleitman_H1_of_no_adj
    (hno_adj : ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      (D : Drawing G), D.Good →
      ∀ {u v1 v2 : V}, G.Adj u v1 → G.Adj u v2 → v1 ≠ v2 →
      ∀ {p : P}, p ∈ D.inner s(u, v1) → p ∈ D.inner s(u, v2) →
      ∃ D' : Drawing G, D'.Good ∧ D'.crossings.ncard + 2 ≤ D.crossings.ncard) :
    OMA.R_wp_turan_s_brick_factory_problem_R1.H1 := by
  classical
  intro m n hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hsub1 : k + 1 - 1 = k := by omega
  rw [hsub1]
  let G := completeBipartiteGraph (Fin (k + 1)) (Fin n)
  let G' := completeBipartiteGraph (Fin k) (Fin n)
  obtain ⟨D0, hD0⟩ := exists_good_drawing_completeBipartiteGraph (k + 1) n
  have hne : {c | ∃ D : Drawing G, D.Good ∧ c = D.crossings.ncard / 2}.Nonempty :=
    ⟨_, D0, hD0, rfl⟩
  obtain ⟨D, hD, hcr⟩ := Nat.sInf_mem hne
  have hDfin : D.crossings.Finite := hD
  change cr G = D.crossings.ncard / 2 at hcr
  have heven : Even D.crossings.ncard := even_crossings_ncard D hD
  have h2cr : 2 * cr G = D.crossings.ncard := by
    rcases heven with ⟨r, hr⟩
    rw [hcr, hr]; omega
  -- No two adjacent edges cross in D
  have hno_adj_D : ∀ c ∈ D.crossings, ∀ v : Fin (k + 1) ⊕ Fin n, ¬ (v ∈ c.1 ∧ v ∈ c.2.1) := by
    rintro ⟨e1, e2, p⟩ hc v ⟨hv1, hv2⟩
    obtain ⟨v1, rfl⟩ := Sym2.mem_iff_exists.mp hv1
    obtain ⟨v2, rfl⟩ := Sym2.mem_iff_exists.mp hv2
    have hv12 : v1 ≠ v2 := by
      intro h; subst h; exact hc.2.2.1 rfl
    obtain ⟨D', hD', hlt⟩ := hno_adj D hD hc.1 hc.2.1 hv12 hc.2.2.2.1 hc.2.2.2.2
    have hle : cr G ≤ D'.crossings.ncard / 2 := Nat.sInf_le ⟨D', hD', rfl⟩
    omega
  -- For each i : Fin (k + 1), deleting Sum.inl i gives a Good drawing of G'
  have hdel : ∀ i : Fin (k + 1),
      2 * cr G' ≤ (hDfin.toFinset.filter (fun c => Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1)).card := by
    intro i
    let f : Fin k ⊕ Fin n → Fin (k + 1) ⊕ Fin n := fun x =>
      match x with
      | Sum.inl a => Sum.inl (i.succAbove a)
      | Sum.inr b => Sum.inr b
    let emb : G' ↪g G := {
      toFun := f
      inj' := by
        intro x y h
        cases x <;> cases y <;> simp [f] at h
        · exact congrArg Sum.inl h
        · exact congrArg Sum.inr h
      map_rel_iff' := by
        intro x y
        change G.Adj (f x) (f y) ↔ G'.Adj x y
        cases x <;> cases y <;> simp [f, G, G', completeBipartiteGraph]
    }
    obtain ⟨Di, hDi, hcard⟩ := exists_drawing_pullback_emb emb D hD
    have hcr_le : cr G' ≤ Di.crossings.ncard / 2 := Nat.sInf_le ⟨Di, hDi, rfl⟩
    have h2le : 2 * cr G' ≤ Di.crossings.ncard := by omega
    let T := {c ∈ D.crossings | c.1 ∈ (Sym2.map emb) '' G'.edgeSet ∧
      c.2.1 ∈ (Sym2.map emb) '' G'.edgeSet}
    let U := {c ∈ D.crossings | Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1}
    change Di.crossings.ncard ≤ T.ncard at hcard
    have hTU : T ⊆ U := by
      rintro c ⟨hc, ⟨e1, _, he1⟩, ⟨e2, _, he2⟩⟩
      refine ⟨hc, ?_, ?_⟩
      · rw [← he1, Sym2.mem_map]
        rintro ⟨x, _, hx⟩
        cases x with
        | inl a =>
          simp only [emb, RelEmbedding.coe_mk] at hx
          exact Fin.succAbove_ne i a (Sum.inl.inj hx)
        | inr b => simp [emb] at hx
      · rw [← he2, Sym2.mem_map]
        rintro ⟨x, _, hx⟩
        cases x with
        | inl a =>
          simp only [emb, RelEmbedding.coe_mk] at hx
          exact Fin.succAbove_ne i a (Sum.inl.inj hx)
        | inr b => simp [emb] at hx
    have hU_fin : U.Finite := hDfin.subset (fun _ hc => hc.1)
    have hle_U : T.ncard ≤ U.ncard := Set.ncard_le_ncard hTU hU_fin
    have hU_card : U.ncard = (hDfin.toFinset.filter (fun c => Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1)).card := by
      rw [Set.ncard_eq_toFinset_card U hU_fin]
      congr 1
      ext c
      simp [U]
      tauto
    omega
  -- Sum over all i : Fin (k + 1)
  have hsum_le : (k + 1) * (2 * cr G') ≤
      ∑ i : Fin (k + 1), (hDfin.toFinset.filter (fun c => Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1)).card := by
    calc (k + 1) * (2 * cr G')
        = ∑ _i : Fin (k + 1), (2 * cr G') := by simp
      _ ≤ ∑ i : Fin (k + 1), (hDfin.toFinset.filter (fun c => Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1)).card :=
          Finset.sum_le_sum (fun i _ => hdel i)
  have hswap :
      ∑ i : Fin (k + 1), (hDfin.toFinset.filter (fun c => Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1)).card =
      ∑ c ∈ hDfin.toFinset, (Finset.univ.filter (fun i : Fin (k + 1) => Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hfiber : ∀ c ∈ hDfin.toFinset,
      (Finset.univ.filter (fun i : Fin (k + 1) => Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1)).card =
        k + 1 - 2 := by
    intro c hc
    rw [Set.Finite.mem_toFinset] at hc
    have hedge_form : ∀ e : Sym2 (Fin (k + 1) ⊕ Fin n), e ∈ G.edgeSet →
        ∃ i : Fin (k + 1), ∃ j : Fin n, e = s(Sum.inl i, Sum.inr j) := by
      intro e he
      induction e using Sym2.ind with
      | _ u w =>
        cases u with
        | inl i =>
          cases w with
          | inl _ => simp [G, completeBipartiteGraph] at he
          | inr j => exact ⟨i, j, rfl⟩
        | inr j =>
          cases w with
          | inl i => exact ⟨i, j, Sym2.eq_swap⟩
          | inr _ => simp [G, completeBipartiteGraph] at he
    obtain ⟨i1, j1, he1⟩ := hedge_form c.1 hc.1
    obtain ⟨i2, j2, he2⟩ := hedge_form c.2.1 hc.2.1
    have hi12 : i1 ≠ i2 := by
      intro h; subst h
      exact hno_adj_D c hc (Sum.inl i1) ⟨by rw [he1]; simp, by rw [he2]; simp⟩
    have hfilt : (Finset.univ.filter (fun i : Fin (k + 1) => Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1)) =
        (Finset.univ.erase i1).erase i2 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, he1, he2,
        Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false]
      tauto
    rw [hfilt]
    have hi2_mem : i2 ∈ (Finset.univ : Finset (Fin (k + 1))).erase i1 :=
      Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i2⟩
    have h1 : ((Finset.univ : Finset (Fin (k + 1))).erase i1 |>.erase i2).card + 1 =
        ((Finset.univ : Finset (Fin (k + 1))).erase i1).card := Finset.card_erase_add_one hi2_mem
    have h2 : ((Finset.univ : Finset (Fin (k + 1))).erase i1).card + 1 =
        (Finset.univ : Finset (Fin (k + 1))).card := Finset.card_erase_add_one (Finset.mem_univ i1)
    rw [Finset.card_fin] at h2
    omega
  have hsum_eq :
      ∑ c ∈ hDfin.toFinset, (Finset.univ.filter (fun i : Fin (k + 1) => Sum.inl i ∉ c.1 ∧ Sum.inl i ∉ c.2.1)).card =
      (k + 1 - 2) * (2 * cr G) := by
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_eq_toFinset_card D.crossings hDfin, ← h2cr, Nat.mul_comm]
  have hfinal : (k + 1) * (2 * cr G') ≤ (k + 1 - 2) * (2 * cr G) := by
    omega
  have hfinal2 : 2 * ((k + 1) * cr G') ≤ 2 * ((k + 1 - 2) * cr G) := by
    linarith
  exact Nat.le_of_mul_le_mul_left hfinal2 (by norm_num)

end OMA.H1Proof

theorem OMA.solution : OMA.R_wp_turan_s_brick_factory_problem_R1.H1 := by
  exact OMA.H1Proof.kleitman_H1_of_no_adj OMA.H1Proof.exists_fewer_crossings_of_adj_crossing
