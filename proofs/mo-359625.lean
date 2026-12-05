import OMAStatements.S_mo_359625

open OMA.S_mo_359625 Set Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_359625.main := by
  classical
  intro n hn g q
  have evalD (h : Curve) (t : ℝ) : (distancePoly h q).eval t = distanceSq h q t := by
    simp [distancePoly, distanceSq, position, eval_finset_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have inside (h : Curve) {v : ℝ} (hv : v ∈ candidates h q) : v ∈ Icc 0 1 := by
    simp only [candidates, Finset.mem_insert, Finset.mem_filter] at hv
    rcases hv with rfl | rfl | ⟨_, h₁, h₂⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨h₁.le, h₂.le⟩
  have attain (h : Curve) : ∃ t ∈ candidates h q,
      ∀ v ∈ Icc (0:ℝ) 1, distanceSq h q t ≤ distanceSq h q v := by
    let p := distancePoly h q
    by_cases hc : p.derivative = 0
    · refine ⟨0, by simp [candidates], ?_⟩
      intro v hv
      rw [← evalD h 0, ← evalD h v]
      change p.eval 0 ≤ p.eval v
      rw [eq_C_of_derivative_eq_zero hc]
      simp
    obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) p.continuous.continuousOn
    refine ⟨t, ?_, ?_⟩
    · by_cases h0 : t = 0
      · simp [candidates, h0]
      by_cases h1 : t = 1
      · simp [candidates, h1]
      have h0t := lt_of_le_of_ne ht.1 (Ne.symm h0)
      have ht1 := lt_of_le_of_ne ht.2 h1
      have hl := hm.isLocalMin (Icc_mem_nhds h0t ht1)
      have hr : p.derivative.eval t = 0 := (p.hasDerivAt t).deriv.symm.trans hl.deriv_eq_zero
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hc).mpr hr), h0t, ht1⟩))
    · intro v hv
      have hh : p.eval t ≤ p.eval v := hm hv
      simpa only [p, evalD] using hh
  have box (h : Curve) (t : ℝ) (ht : t ∈ Icc 0 1) :
      boxDistanceSq h q ≤ distanceSq h q t := by
    apply Finset.sum_le_sum
    intro k _
    let lo := min (h.a k) (min (h.b k) (h.c k))
    let hi := max (h.a k) (max (h.b k) (h.c k))
    have weights (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
        0 ≤ (1-t)^2*a + 2*(1-t)*t*b + t^2*c := by
      have := ht.1
      have := sub_nonneg.mpr ht.2
      positivity
    have low : lo ≤ position h t k := by
      have hw := weights (h.a k-lo) (h.b k-lo) (h.c k-lo)
        (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr ((min_le_right _ _).trans (min_le_left _ _)))
        (sub_nonneg.mpr ((min_le_right _ _).trans (min_le_right _ _)))
      unfold position
      linarith only [hw]
    have high : position h t k ≤ hi := by
      have hw := weights (hi-h.a k) (hi-h.b k) (hi-h.c k)
        (sub_nonneg.mpr (le_max_left _ _)) (sub_nonneg.mpr ((le_max_left _ _).trans (le_max_right _ _)))
        (sub_nonneg.mpr ((le_max_right _ _).trans (le_max_right _ _)))
      unfold position
      linarith only [hw]
    have hb : max 0 (max (lo-q k) (q k-hi)) ≤ |position h t k-q k| := by
      apply max_le (abs_nonneg _)
      apply max_le ((sub_le_sub_right low _).trans (le_abs_self _))
      have := neg_le_abs (position h t k-q k)
      linarith
    simpa only [sq_abs] using pow_le_pow_left₀ (le_max_left 0 _) hb 2
  choose τ hτ hmin using fun i => attain (g i)
  constructor
  · obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (fun i : Fin n => distanceSq (g i) q (τ i))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact ⟨i, τ i, hτ i, fun j v hv => (hi j (Finset.mem_univ _)).trans (hmin j v hv)⟩
  · intro i t ht
    constructor
    · intro h j _ v hv
      exact h j v (inside _ hv)
    · intro h j v hv
      by_cases he : boxDistanceSq (g j) q < distanceSq (g i) q t
      · exact (h j he (τ j) (hτ j)).trans (hmin j v hv)
      · exact (le_of_not_gt he).trans (box _ v hv)
