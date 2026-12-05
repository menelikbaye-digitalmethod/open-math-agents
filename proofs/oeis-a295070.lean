import OMAStatements.S_oeis_a295070

theorem OMA.solution : type_of% @OMA.S_oeis_a295070.main := by
  intro a b ha hb hc h0 h1 hb0 hrec
  have hr : ∀ n, a (n + 2) = a n + b (n + 1) + b n := fun n => hrec (n + 2) (by omega)
  have hB : ∀ j, j + 3 ≤ b j := fun j => hb0 ▸ hb.add_le_nat j 0
  have hA : ∀ j, 2 * j ≤ a j := by
    rintro (_ | _ | j); simp; simp [h1]; linarith [hr j, hB j, hB (j + 1)]
  have hbl : ∀ n, b n ≤ 2 * n + 3 := fun n => by
    by_contra h
    have := (Finset.card_le_card (s := .Icc 1 (2 * n + 3)) (t := (Finset.range n).image b ∪
      (Finset.range (n + 2)).image a) fun m hm => ?_).trans ((Finset.card_union_le _ _).trans
      (add_le_add Finset.card_image_le Finset.card_image_le))
    · simp at this; omega
    simp at hm ⊢
    rcases (em _).imp_right (hc m (by omega)).not_left.1 with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact .inr ⟨j, by linarith [hA j], rfl⟩
    · exact .inl ⟨j, hb.lt_iff_lt.1 (by omega), rfl⟩
  have hsq : ∀ n, n ^ 2 ≤ 2 * a n := fun n =>
    Nat.twoStepInduction (by simp) (by simp [h1]) (fun n _ _ => by nlinarith [hr n, hB n, hB (n + 1)]) n
  have hd : ∀ n, a (n + 1) ≤ a n + 4 * n + 6 := by
    rintro (_ | m); simp [h0, h1]; linarith [hr m, ha m.lt_add_one, hb m.lt_add_one, hbl (m + 1)]
  have := Filter.eventually_ge_atTop 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (20 : ℝ)).const_add 1)
    (this.mono fun n hn => ?_) (this.mono fun n hn => ?_)
  all_goals have hp : (0 : ℝ) < a n := by have := hA n; norm_cast; omega
  · exact (one_le_div hp).2 (by exact_mod_cast (ha n.lt_add_one).le)
  · have : 20 / (n : ℝ) * n = 20 := div_mul_cancel₀ _ (by positivity)
    have : (a (n + 1) : ℝ) ≤ a n + 4 * n + 6 := by exact_mod_cast hd n
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left (by exact_mod_cast hsq n : (n : ℝ) ^ 2 ≤ 2 * a n)
      (by positivity : (0 : ℝ) ≤ 20 / n)]
