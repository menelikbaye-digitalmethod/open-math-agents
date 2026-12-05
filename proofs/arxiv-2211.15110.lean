import OMAStatements.S_arxiv_2211_15110

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2211_15110.main := by
  intro n hn a ha hpos
  -- elementary symmetric sums of degree 1 and 2
  have e1 : ∀ (s : Finset (Fin n)) (x : Fin n → ℝ),
      ∑ t ∈ s.powersetCard 1, ∏ i ∈ t, x i = ∑ i ∈ s, x i := by
    intro s x
    rw [powersetCard_one, sum_map]
    simp
  have e2 : ∀ (s : Finset (Fin n)) (x : Fin n → ℝ),
      2 * ∑ t ∈ s.powersetCard 2, ∏ i ∈ t, x i = (∑ i ∈ s, x i) ^ 2 - ∑ i ∈ s, x i ^ 2 := by
    intro s x
    induction s using Finset.induction_on with
    | empty => rw [powersetCard_eq_empty.2 (by simp)]; simp
    | insert j s hj ih =>
      rw [powersetCard_succ_insert hj, sum_union, sum_image, sum_insert hj, sum_insert hj]
      · have h1 : ∑ t ∈ s.powersetCard 1, ∏ i ∈ insert j t, x i =
            x j * ∑ i ∈ s, x i := by
          rw [← e1 s x, mul_sum]
          refine sum_congr rfl fun t ht => ?_
          rw [prod_insert]
          exact fun h => hj ((mem_powersetCard.1 ht).1 h)
        rw [h1]
        linear_combination ih
      · intro t ht u hu h
        have ht' := (mem_powersetCard.1 (Finset.mem_coe.1 ht)).1
        have hu' := (mem_powersetCard.1 (Finset.mem_coe.1 hu)).1
        rw [← erase_insert (fun h => hj (ht' h)), ← erase_insert (fun h => hj (hu' h)), h]
      · rw [disjoint_left]
        intro t ht ht2
        obtain ⟨u, -, rfl⟩ := mem_image.1 ht2
        exact hj ((mem_powersetCard.1 ht).1 (mem_insert_self j u))
  -- complement formula
  set P := ∏ i, a i with hP
  have hPpos : 0 < P := prod_pos fun i _ => hpos i
  have compl : ∀ k ≤ n, OMA.S_arxiv_2211_15110.sigma a (n - k) =
      P * ∑ t ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ t, (a i)⁻¹ := by
    intro k hk
    unfold OMA.S_arxiv_2211_15110.sigma
    rw [mul_sum]
    refine sum_nbij' (fun t => tᶜ) (fun t => tᶜ) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_powersetCard, subset_univ, true_and] at ht ⊢
      rw [card_compl, ht, Fintype.card_fin]; omega
    · intro t ht
      simp only [mem_powersetCard, subset_univ, true_and] at ht ⊢
      rw [card_compl, ht, Fintype.card_fin]
    · intro t _; simp
    · intro t _; simp
    · intro t _
      rw [prod_inv_distrib, hP, ← prod_mul_prod_compl t a]
      have : (∏ i ∈ tᶜ, a i) ≠ 0 := (prod_pos fun i _ => hpos i).ne'
      field_simp
  set x : Fin n → ℝ := fun i => (a i)⁻¹ with hx
  set S1 := ∑ i, x i
  set S2 := ∑ i, x i ^ 2
  set E2 := ∑ t ∈ (univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ t, x i
  have hσn : OMA.S_arxiv_2211_15110.sigma a n = P := by
    have := compl 0 (by omega); simpa using this
  have hσ1 : OMA.S_arxiv_2211_15110.sigma a (n - 1) = P * S1 := by
    rw [compl 1 (by omega), e1]
  have hσ2 : OMA.S_arxiv_2211_15110.sigma a (n - 2) = P * E2 := compl 2 hn
  have hE2 : 2 * E2 = S1 ^ 2 - S2 := e2 univ x
  rw [hσn, hσ1, hσ2]
  set i0 : Fin n := ⟨0, by omega⟩
  have hx0 : ∀ i, x i0 ≤ x i := fun i =>
    inv_anti₀ (hpos i) (ha (show i0 ≤ i from Fin.le_iff_val_le_val.2 (Nat.zero_le _)))
  -- termwise bound via Jordan's inequality
  have term : ∀ i : Fin n, 2 ^ n * P * (x i ^ 2 - x i0 * x i) ≤
      2 ^ (n - 1) * Real.pi * (P / (a i0 * a i)) *
        (1 / Real.tan (Real.pi / 2 * (a i / a i0))) := by
    intro i
    have hai := hpos i
    have ha0 := hpos i0
    have hle : a i ≤ a i0 := ha (show i0 ≤ i from Fin.le_iff_val_le_val.2 (Nat.zero_le _))
    set t := Real.pi / 2 * (a i / a i0) with ht
    have hr : 0 < a i / a i0 := div_pos hai ha0
    have hr1 : a i / a i0 ≤ 1 := (div_le_one ha0).2 hle
    have tpos : 0 < t := by positivity
    have tle : t ≤ Real.pi / 2 := by
      rw [ht]; exact mul_le_of_le_one_right (by positivity) hr1
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi tpos (by linarith [Real.pi_pos])
    have hsinle : Real.sin t ≤ t := Real.sin_le tpos.le
    have hcos : 2 / Real.pi * (Real.pi / 2 - t) ≤ Real.cos t := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.mul_le_sin (by linarith) (by linarith)
    have hcos0 : 0 ≤ Real.cos t := by
      have : 0 ≤ 2 / Real.pi * (Real.pi / 2 - t) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have hcot : 2 / Real.pi * (Real.pi / 2 - t) / t ≤ 1 / Real.tan t := by
      rw [Real.tan_eq_sin_div_cos, one_div_div]
      calc 2 / Real.pi * (Real.pi / 2 - t) / t ≤ Real.cos t / t :=
            div_le_div_of_nonneg_right hcos tpos.le
        _ ≤ Real.cos t / Real.sin t :=
            div_le_div_of_nonneg_left hcos0 hsin hsinle
    have hc : 0 ≤ 2 ^ (n - 1) * Real.pi * (P / (a i0 * a i)) := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcot hc)
    have h2 : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
      rw [← pow_succ]; congr 1; omega
    rw [h2, ht]
    simp only [hx]
    field_simp
    ring_nf
    nlinarith [Real.pi_pos]
  have hsum : 2 ^ n * P * (S2 - x i0 * S1) ≤ ∑ i ∈ univ.filter (fun i : Fin n => 0 < i.val),
      2 ^ (n - 1) * Real.pi * (P / (a i0 * a i)) *
        (1 / Real.tan (Real.pi / 2 * (a i / a i0))) := by
    calc 2 ^ n * P * (S2 - x i0 * S1)
        = ∑ i ∈ univ.filter (fun i : Fin n => 0 < i.val), 2 ^ n * P * (x i ^ 2 - x i0 * x i) := by
          rw [sum_filter_of_ne, ← mul_sum, sum_sub_distrib, ← mul_sum]
          intro i _ hne
          by_contra h
          apply hne
          have : i = i0 := Fin.ext (by simp only [i0]; omega)
          rw [this]; ring
      _ ≤ _ := sum_le_sum fun i _ => term i
  have hS1 : (n : ℝ) * x i0 ≤ S1 := by
    have := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin n))) => hx0 i)
    simpa using this
  have hx0pos : 0 < x i0 := inv_pos.2 (hpos i0)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hS1pos : 0 < S1 := lt_of_lt_of_le (mul_pos hnpos hx0pos) hS1
  have key : ((n : ℝ) - 1) / n * S1 ^ 2 ≤ S1 ^ 2 - x i0 * S1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hnpos]
    nlinarith
  have h2pos : 0 < (2 : ℝ) ^ n * P := by positivity
  rw [ge_iff_le]
  calc ((n : ℝ) - 1) / n * 2 ^ n * ((P * S1) ^ 2 / P)
      = 2 ^ n * P * (((n : ℝ) - 1) / n * S1 ^ 2) := by
        field_simp
    _ ≤ 2 ^ n * P * (S1 ^ 2 - x i0 * S1) := mul_le_mul_of_nonneg_left key h2pos.le
    _ = 2 ^ n * P * (S2 - x i0 * S1) + 2 ^ (n + 1) * (P * E2) := by
        rw [pow_succ]; linear_combination (-(2 ^ n * P)) * hE2
    _ ≤ _ := by linarith [hsum]
