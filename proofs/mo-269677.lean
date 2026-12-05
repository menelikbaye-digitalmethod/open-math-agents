import OMAStatements.S_mo_269677

open OMA.S_mo_269677

private lemma dist_fin2_eq (a₁ b₁ a₂ b₂ : ℝ) :
    dist (!₂[a₁, b₁] : EuclideanSpace ℝ (Fin 2)) !₂[a₂, b₂] =
      Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma sum_abs_eq (g : EuclideanSpace ℝ (Fin 2) → ℝ) (a b : ℝ) :
    g !₂[a, b] + g !₂[a, -b] = g !₂[a, |b|] + g !₂[a, -|b|] := by
  rcases le_total 0 b with hb | hb
  · simp [abs_of_nonneg hb]
  · simp [abs_of_nonpos hb, add_comm]

private lemma kantorovichDist_eq (f : ℝ → ℝ) (x y : ℝ) :
    kantorovichDist f x y = Real.sqrt ((x - y) ^ 2 + (|f x| - |f y|) ^ 2) := by
  set d := Real.sqrt ((x - y) ^ 2 + (|f x| - |f y|) ^ 2)
  set S : Set ℝ := {r : ℝ | ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ, LipschitzWith 1 g ∧
    r = |(g !₂[x, f x] + g !₂[x, -f x]) / 2 - (g !₂[y, f y] + g !₂[y, -f y]) / 2|}
  have hd_nonneg : 0 ≤ d := Real.sqrt_nonneg _
  have hd_mem : d ∈ S := by
    by_cases hd0 : d = 0
    · refine ⟨fun _ => 0, (LipschitzWith.const 0).weaken zero_le_one, ?_⟩
      simp [hd0]
    · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
      let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun u =>
        (u 0 * (x - y) + |u 1| * (|f x| - |f y|)) / d
      refine ⟨g, ?_, ?_⟩
      · rw [lipschitzWith_iff_dist_le_mul]
        intro u v
        rw [NNReal.coe_one, one_mul, Real.dist_eq]
        have hdiff : g u - g v =
            ((u 0 - v 0) * (x - y) + (|u 1| - |v 1|) * (|f x| - |f y|)) / d := by
          dsimp [g]; ring
        rw [hdiff, abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
        have h1 : |(u 0 - v 0) * (x - y) + (|u 1| - |v 1|) * (|f x| - |f y|)| ≤
            |u 0 - v 0| * |x - y| + |u 1 - v 1| * |(|f x| - |f y|)| := by
          have habs : |(|u 1| - |v 1|)| ≤ |u 1 - v 1| := abs_abs_sub_abs_le_abs_sub (u 1) (v 1)
          have hmul : |(|u 1| - |v 1|)| * |(|f x| - |f y|)| ≤
              |u 1 - v 1| * |(|f x| - |f y|)| :=
            mul_le_mul_of_nonneg_right habs (abs_nonneg _)
          have htri := abs_add_le ((u 0 - v 0) * (x - y)) ((|u 1| - |v 1|) * (|f x| - |f y|))
          rw [abs_mul, abs_mul] at htri
          linarith
        have hdist : dist u v = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
          rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
          simp [Real.dist_eq, sq_abs]
        have hcs : (|u 0 - v 0| * |x - y| + |u 1 - v 1| * |(|f x| - |f y|)|) ^ 2 ≤
            (dist u v * d) ^ 2 := by
          rw [hdist, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          have hsq : |u 0 - v 0| ^ 2 = (u 0 - v 0) ^ 2 := sq_abs _
          have hsq1 : |u 1 - v 1| ^ 2 = (u 1 - v 1) ^ 2 := sq_abs _
          have hsq2 : |x - y| ^ 2 = (x - y) ^ 2 := sq_abs _
          have hsq3 : |(|f x| - |f y|)| ^ 2 = (|f x| - |f y|) ^ 2 := sq_abs _
          nlinarith [sq_nonneg (|u 0 - v 0| * |(|f x| - |f y|)| - |u 1 - v 1| * |x - y|)]
        have hle := Real.sqrt_le_sqrt hcs
        rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (mul_nonneg dist_nonneg hd_nonneg)] at hle
        exact h1.trans hle
      · have hval : |(g !₂[x, f x] + g !₂[x, -f x]) / 2 -
            (g !₂[y, f y] + g !₂[y, -f y]) / 2| = d := by
          have hgx : g !₂[x, f x] = (x * (x - y) + |f x| * (|f x| - |f y|)) / d := by
            simp [g]
          have hgx' : g !₂[x, -f x] = (x * (x - y) + |f x| * (|f x| - |f y|)) / d := by
            simp [g]
          have hgy : g !₂[y, f y] = (y * (x - y) + |f y| * (|f x| - |f y|)) / d := by
            simp [g]
          have hgy' : g !₂[y, -f y] = (y * (x - y) + |f y| * (|f x| - |f y|)) / d := by
            simp [g]
          rw [hgx, hgx', hgy, hgy']
          have hcalc : ((x * (x - y) + |f x| * (|f x| - |f y|)) / d +
              (x * (x - y) + |f x| * (|f x| - |f y|)) / d) / 2 -
              ((y * (x - y) + |f y| * (|f x| - |f y|)) / d +
              (y * (x - y) + |f y| * (|f x| - |f y|)) / d) / 2 =
              ((x - y) ^ 2 + (|f x| - |f y|) ^ 2) / d := by ring
          rw [hcalc, ← Real.sq_sqrt (by positivity : 0 ≤ (x - y) ^ 2 + (|f x| - |f y|) ^ 2)]
          change |(d ^ 2) / d| = d
          rw [sq, mul_div_cancel_right₀ d hd0, abs_of_nonneg hd_nonneg]
        exact hval.symm
  have hbdd : ∀ r ∈ S, r ≤ d := by
    rintro r ⟨g, hg, rfl⟩
    rw [sum_abs_eq g x (f x), sum_abs_eq g y (f y)]
    have hsplit : (g !₂[x, |f x|] + g !₂[x, -|f x|]) / 2 -
        (g !₂[y, |f y|] + g !₂[y, -|f y|]) / 2 =
        ((g !₂[x, |f x|] - g !₂[y, |f y|]) + (g !₂[x, -|f x|] - g !₂[y, -|f y|])) / 2 := by ring
    rw [hsplit, abs_div]
    norm_num only
    have h1 : |g !₂[x, |f x|] - g !₂[y, |f y|]| ≤ d := by
      have := lipschitzWith_iff_dist_le_mul.mp hg !₂[x, |f x|] !₂[y, |f y|]
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_fin2_eq] at this
      exact this
    have h2 : |g !₂[x, -|f x|] - g !₂[y, -|f y|]| ≤ d := by
      have := lipschitzWith_iff_dist_le_mul.mp hg !₂[x, -|f x|] !₂[y, -|f y|]
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_fin2_eq] at this
      have hsq : (-|f x| - -|f y|) ^ 2 = (|f x| - |f y|) ^ 2 := by ring
      rwa [hsq] at this
    linarith [abs_add_le (g !₂[x, |f x|] - g !₂[y, |f y|]) (g !₂[x, -|f x|] - g !₂[y, -|f y|])]
  exact le_antisymm (csSup_le ⟨d, hd_mem⟩ hbdd) (le_csSup ⟨d, hbdd⟩ hd_mem)

private lemma kantorovichDist_le_mul_iff (f : ℝ → ℝ) (x y L : ℝ) (hL : 1 ≤ L) :
    kantorovichDist f x y ≤ L * |x - y| ↔
      |(|f x| - |f y|)| ≤ Real.sqrt (L ^ 2 - 1) * |x - y| := by
  rw [kantorovichDist_eq]
  have hL0 : 0 ≤ L := by linarith
  have hL1 : 0 ≤ L ^ 2 - 1 := by nlinarith
  have h1 : Real.sqrt ((x - y) ^ 2 + (|f x| - |f y|) ^ 2) ≤ L * |x - y| ↔
      (x - y) ^ 2 + (|f x| - |f y|) ^ 2 ≤ (L * |x - y|) ^ 2 := by
    constructor
    · intro h
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt (by positivity)] at this
    · intro h
      have := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_sq (mul_nonneg hL0 (abs_nonneg _))] at this
  have h2 : |(|f x| - |f y|)| ≤ Real.sqrt (L ^ 2 - 1) * |x - y| ↔
      (|f x| - |f y|) ^ 2 ≤ (Real.sqrt (L ^ 2 - 1) * |x - y|) ^ 2 := by
    constructor
    · intro h
      have := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs] at this
    · intro h
      have := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))] at this
  rw [h1, h2, mul_pow, mul_pow, Real.sq_sqrt hL1, sq_abs]
  constructor <;> intro h <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_269677.main := by
  refine ⟨kantorovichDist_eq, ?_, ?_, kantorovichDist_le_mul_iff, ?_⟩
  · intro f A _
    constructor
    · intro h x hx y hy
      have hxy := (kantorovichDist_le_mul_iff f x y 1 le_rfl).mp (by simpa using h x hx y hy)
      simp only [one_pow, sub_self, Real.sqrt_zero, zero_mul, abs_le] at hxy
      linarith
    · intro h x hx y hy
      rw [kantorovichDist_eq, h x hx y hy, sub_self, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq_eq_abs]
  · intro f
    constructor
    · rintro ⟨A, hA_sub, hvol, hlip⟩
      have hne : A.Nonempty := by
        by_contra h_empty
        rw [Set.not_nonempty_iff_eq_empty] at h_empty
        rw [h_empty, Set.sdiff_empty, Real.volume_Icc] at hvol
        norm_num at hvol
      obtain ⟨x₀, hx₀⟩ := hne
      refine ⟨|f x₀|, MeasureTheory.measure_mono_null ?_ hvol⟩
      intro x hx
      refine ⟨hx.1, fun hxA => hx.2 ?_⟩
      have hxy := (kantorovichDist_le_mul_iff f x x₀ 1 le_rfl).mp (by simpa using hlip x hxA x₀ hx₀)
      simp only [one_pow, sub_self, Real.sqrt_zero, zero_mul, abs_le] at hxy
      linarith
    · rintro ⟨c, hc⟩
      refine ⟨{x ∈ Set.Icc (0 : ℝ) 1 | |f x| = c}, fun x hx => hx.1, ?_, ?_⟩
      · have hsub : Set.Icc (0 : ℝ) 1 \ {x ∈ Set.Icc (0 : ℝ) 1 | |f x| = c} ⊆
            {x ∈ Set.Icc (0 : ℝ) 1 | |f x| ≠ c} :=
          fun x hx => ⟨hx.1, fun h => hx.2 ⟨hx.1, h⟩⟩
        exact MeasureTheory.measure_mono_null hsub hc
      · intro x hx y hy
        rw [kantorovichDist_eq, hx.2, hy.2, sub_self, zero_pow two_ne_zero, add_zero,
          Real.sqrt_sq_eq_abs]
  · dsimp only
    rintro ⟨A, L, hA_sub, hvol, hlip⟩
    let f : ℝ → ℝ := Set.indicator (Set.Icc (1 / 2 : ℝ) 1) (fun _ => 1)
    set ε : ℝ := min (1 / 4 : ℝ) (1 / (4 * max L 1))
    have hε_pos : 0 < ε := by positivity
    have hε_le : ε ≤ 1 / 4 := min_le_left _ _
    have hε_L : ε ≤ 1 / (4 * max L 1) := min_le_right _ _
    have hex_left : ∃ x ∈ A, x ∈ Set.Ioo (1 / 2 - ε) (1 / 2) := by
      by_contra hnone
      have hsub : Set.Ioo (1 / 2 - ε) (1 / 2) ⊆ Set.Icc (0 : ℝ) 1 \ A :=
        fun z hz => ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, fun hzA => hnone ⟨z, hzA, hz⟩⟩
      have h0 := MeasureTheory.measure_mono_null hsub hvol
      rw [Real.volume_Ioo] at h0
      have hpos : (0 : ENNReal) < ENNReal.ofReal (1 / 2 - (1 / 2 - ε)) :=
        ENNReal.ofReal_pos.mpr (by linarith)
      rw [h0] at hpos
      exact lt_irrefl 0 hpos
    have hex_right : ∃ y ∈ A, y ∈ Set.Ioo (1 / 2 : ℝ) (1 / 2 + ε) := by
      by_contra hnone
      have hsub : Set.Ioo (1 / 2 : ℝ) (1 / 2 + ε) ⊆ Set.Icc (0 : ℝ) 1 \ A :=
        fun z hz => ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, fun hzA => hnone ⟨z, hzA, hz⟩⟩
      have h0 := MeasureTheory.measure_mono_null hsub hvol
      rw [Real.volume_Ioo] at h0
      have hpos : (0 : ENNReal) < ENNReal.ofReal (1 / 2 + ε - 1 / 2) :=
        ENNReal.ofReal_pos.mpr (by linarith)
      rw [h0] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨x, hxA, hx1, hx2⟩ := hex_left
    obtain ⟨y, hyA, hy1, hy2⟩ := hex_right
    have hfx : f x = 0 := Set.indicator_of_notMem (fun h => by linarith [h.1]) _
    have hfy : f y = 1 := by
      have hy_mem : y ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
      exact Set.indicator_of_mem hy_mem (fun _ => (1 : ℝ))
    have hk_ge : 1 ≤ kantorovichDist f x y := by
      rw [kantorovichDist_eq, hfx, hfy]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((x - y) ^ 2 + (|(0 : ℝ)| - |(1 : ℝ)|) ^ 2) :=
          Real.sqrt_le_sqrt (by norm_num; positivity)
    have hk_le := hlip x hxA y hyA
    have hxy_pos : 0 < |x - y| := abs_pos.mpr (by linarith)
    have hxy_lt : |x - y| < 2 * ε := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      linarith
    rcases le_or_gt L 0 with hL0 | hL0
    · have : L * |x - y| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hL0 (abs_nonneg _)
      linarith
    · have hL_le : L ≤ max L 1 := le_max_left _ _
      have hprod : L * (2 * ε) ≤ 1 / 2 := by
        have h2 : ε * (4 * max L 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hε_L
        nlinarith
      have : L * |x - y| < L * (2 * ε) := mul_lt_mul_of_pos_left hxy_lt hL0
      linarith
