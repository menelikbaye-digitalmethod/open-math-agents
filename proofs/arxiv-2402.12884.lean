import OMAStatements.S_arxiv_2402_12884

open Finset OMA.S_arxiv_2402_12884 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_12884.main := by
  classical
  refine ⟨(2 : ℝ) ^ (-(1 / 3 : ℝ)), Real.rpow_pos_of_pos (by norm_num) _, fun n G => ?_⟩
  let D := darts G
  let N : ℝ := D.card
  let p (e : Fin n × Fin n) : ℝ := (G.degree e.1 : ℝ) * G.degree e.2
  let s (e : Fin n × Fin n) := Real.sqrt (p e)
  have hR : 0 ≤ randic G := div_nonneg (sum_nonneg fun _ _ => inv_nonneg.2 (Real.sqrt_nonneg _)) (by norm_num)
  have h2R : ∑ e ∈ D, (s e)⁻¹ = 2 * randic G := by unfold randic; change (∑ e ∈ D, (s e)⁻¹) = 2 * ((∑ e ∈ D, (s e)⁻¹) / 2); ring
  have hp (e) (he : e ∈ D) : 0 < p e := by
    have ha : G.Adj e.1 e.2 := (mem_filter.1 he).2
    exact mul_pos (by exact_mod_cast (G.degree_pos_iff_exists_adj _).2 ⟨_, ha⟩)
      (by exact_mod_cast (G.degree_pos_iff_exists_adj _).2 ⟨_, ha.symm⟩)
  have hdeg : ∑ v : Fin n, (G.degree v : ℝ) = N := by
    have hcard : ∑ v : Fin n, G.degree v = D.card := by
      rw [← filter_true_of_mem (s := D) (p := fun e => e.1 ∈ (univ : Finset (Fin n))) fun _ _ => mem_univ _,
        ← sum_card_fiberwise_eq_card_filter]
      refine sum_congr rfl fun v _ => ?_
      rw [← G.card_neighborFinset_eq_degree]
      exact card_bij (fun w _ => (v, w)) (fun w hw => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (G.mem_neighborFinset ..).1 hw⟩, rfl⟩)
        (fun _ _ _ _ h => congrArg Prod.snd h)
        fun e he => let ⟨h1, h2⟩ := mem_filter.1 he; ⟨e.2, (G.mem_neighborFinset ..).2 (h2 ▸ (mem_filter.1 h1).2), Prod.ext h2.symm rfl⟩
    dsimp [N]; exact_mod_cast hcard
  have hsp : ∑ e ∈ D, p e ≤ N ^ 2 := calc
    _ ≤ ∑ e ∈ (univ : Finset (Fin n)) ×ˢ univ, p e := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by dsimp [p]; positivity
    _ = (∑ v : Fin n, (G.degree v : ℝ)) * ∑ v : Fin n, (G.degree v : ℝ) := by rw [sum_product, sum_mul_sum]
    _ = N ^ 2 := by rw [hdeg, sq]
  have hN : N ≤ 4 * randic G ^ 2 := by
    have hA : N ^ 2 ≤ (∑ e ∈ D, s e) * (2 * randic G) := by
      simpa [h2R, N] using sum_sq_le_sum_mul_sum_of_sq_le_mul D (r := fun _ => (1 : ℝ)) (f := s) (g := fun e => (s e)⁻¹)
        (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => inv_nonneg.2 (Real.sqrt_nonneg _))
        fun e he => by rw [mul_inv_cancel₀ (Real.sqrt_pos.2 (hp e he)).ne']; norm_num
    have hB : (∑ e ∈ D, s e) ^ 2 ≤ N ^ 3 := by
      have c : (∑ e ∈ D, s e) ^ 2 ≤ N * ∑ e ∈ D, p e := by
        simpa [N] using sum_sq_le_sum_mul_sum_of_sq_le_mul D (r := s) (f := fun _ => (1 : ℝ)) (g := p)
          (fun _ _ => zero_le_one) (fun e he => (hp e he).le) fun e he => by rw [Real.sq_sqrt (hp e he).le, one_mul]
      nlinarith [show 0 ≤ N by positivity]
    by_cases bz : N = 0
    · nlinarith [sq_nonneg (randic G)]
    have h0 : 0 < N := lt_of_le_of_ne (by positivity) (Ne.symm bz)
    have hE : N ^ 3 * N ≤ N ^ 3 * (2 * randic G) ^ 2 := by
      nlinarith [mul_le_mul hA hA (sq_nonneg _) (by positivity), mul_le_mul_of_nonneg_right hB (sq_nonneg (2 * randic G))]
    nlinarith [le_of_mul_le_mul_left hE (pow_pos h0 3)]
  have hM (M) (hM : isMatching G M) : ((M.card / 2 : ℕ) : ℝ) ^ 2 ≤ 2 * randic G ^ 3 := by
    have hw : ∑ e ∈ M, (s e)⁻¹ ≤ 2 * randic G :=
      (sum_le_sum_of_subset_of_nonneg hM.1 fun _ _ _ => inv_nonneg.2 (Real.sqrt_nonneg _)).trans_eq h2R
    have h1 : ∑ e ∈ M, (G.degree e.1 : ℝ) ≤ N := by
      rw [← hdeg, ← sum_image (f := fun v => (G.degree v : ℝ)) fun a ha b hb e => hM.2.2 ha hb e]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
    have h2 : ∑ e ∈ M, (G.degree e.2 : ℝ) = ∑ e ∈ M, (G.degree e.1 : ℝ) :=
      sum_bij (fun e _ => e.swap) hM.2.1 (fun _ _ _ _ e => congrArg Prod.swap e) (fun b hb => ⟨b.swap, hM.2.1 b hb, rfl⟩) fun _ _ => rfl
    have hs : ∑ e ∈ M, s e ≤ N := by
      have h := sum_le_sum fun e he => two_mul_le_add_of_sq_le_mul (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Real.sq_sqrt (hp e (hM.1 he)).le).le
      rw [← mul_sum, sum_add_distrib, h2] at h; linarith
    have hc : (M.card : ℝ) ^ 2 ≤ (∑ e ∈ M, s e) * ∑ e ∈ M, (s e)⁻¹ := by
      simpa using sum_sq_le_sum_mul_sum_of_sq_le_mul M (r := fun _ => (1 : ℝ)) (f := s) (g := fun e => (s e)⁻¹)
        (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => inv_nonneg.2 (Real.sqrt_nonneg _))
        fun e he => by rw [mul_inv_cancel₀ (Real.sqrt_pos.2 (hp e (hM.1 he))).ne']; norm_num
    have hd : 2 * ((M.card / 2 : ℕ) : ℝ) ≤ M.card := by exact_mod_cast show 2 * (M.card / 2) ≤ M.card by omega
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ((M.card / 2 : ℕ) : ℝ)) hd 2
    have hbd := hc.trans (mul_le_mul hs hw (sum_nonneg fun _ _ => inv_nonneg.2 (Real.sqrt_nonneg _)) (by positivity))
    nlinarith
  have hcube : (matchingNumber G : ℝ) ^ 2 ≤ 2 * randic G ^ 3 := by
    let S := D.powerset.filter (isMatching G)
    by_cases hS : S.Nonempty
    · have ⟨M, hm, hmax⟩ := exists_max_image S (·.card / 2) hS
      have e : matchingNumber G = M.card / 2 := le_antisymm (Finset.sup_le fun K hK => hmax K hK) (le_sup (f := (·.card / 2)) hm)
      exact e ▸ hM M (mem_filter.1 hm).2
    · have : matchingNumber G = 0 := by change S.sup _ = 0; rw [not_nonempty_iff_eq_empty.1 hS]; rfl
      rw [this]; simp; positivity
  refine (pow_le_pow_iff_left₀ (by positivity) hR (by decide : 3 ≠ 0)).1 ?_
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num; linarith
