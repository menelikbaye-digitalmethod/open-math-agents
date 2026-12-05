import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R1

open Finset Real in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1.H2 :=
  fun M N q S hM hN _ hS hlog => by
  let K := N + M
  have hsK : S.card ≤ K := by have := card_le_card hS; simp at this; omega
  let G x := S.image fun b => x + N - b
  let Ω : Finset (Fin q → ℕ) := Fintype.piFinset fun _ => range K
  let Miss x : Finset (Fin q → ℕ) := Fintype.piFinset fun _ => range K \ G x
  have hex : ∃ σ ∈ Ω, ∀ x ∈ Icc 1 M, σ ∉ Miss x := by
    by_contra! hcon
    have hle : K ^ q ≤ M * (K - S.card) ^ q := calc
      K ^ q = Ω.card := by simp [Ω]
      _ ≤ ((Icc 1 M).biUnion Miss).card := card_le_card fun σ hσ =>
          let ⟨x, hx, hm⟩ := hcon σ hσ; mem_biUnion.2 ⟨x, hx, hm⟩
      _ ≤ ∑ x ∈ Icc 1 M, (Miss x).card := card_biUnion_le
      _ = ∑ x ∈ Icc 1 M, (K - S.card) ^ q := sum_congr rfl fun x hx => by
          have hsub : G x ⊆ range K := fun _ hy => by
            obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
            have := mem_Icc.1 (hS hb); have := mem_Icc.1 hx; exact mem_range.2 (by omega)
          have hgc : (G x).card = S.card := card_image_of_injOn fun b1 hb1 b2 hb2 _ => by
            have := mem_Icc.1 (hS hb1); have := mem_Icc.1 (hS hb2); omega
          simp [Miss, card_sdiff_of_subset hsub, hgc]
      _ = M * (K - S.card) ^ q := by simp
    have hR : (K : ℝ) ^ q ≤ M * ((K : ℝ) - S.card) ^ q := by
      simpa [Nat.cast_sub hsK] using (by exact_mod_cast hle : ((K ^ q : ℕ) : ℝ) ≤ (M * (K - S.card) ^ q : ℕ))
    have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hsKr : (S.card : ℝ) ≤ K := by exact_mod_cast hsK
    have h2 : (((K : ℝ) - S.card) / K) ^ q ≤ exp (q * -((S.card : ℝ) / K)) := by
      rw [exp_nat_mul]
      refine pow_le_pow_left₀ (div_nonneg (by linarith) hKr.le) ?_ q
      rw [sub_div, div_self hKr.ne']
      linarith [add_one_le_exp (-((S.card : ℝ) / K))]
    have h4 : (q : ℝ) * -((S.card : ℝ) / K) < -log M := by
      rw [mul_neg, mul_div_assoc', neg_lt_neg_iff, lt_div_iff₀ hKr]
      dsimp [K]; push_cast; linarith
    have h5 := mul_lt_mul_of_pos_left ((div_lt_iff₀ (pow_pos hKr q)).1 <| div_pow ((K : ℝ) - S.card) K q ▸
      h2.trans_lt ((exp_lt_exp.2 h4).trans_eq (by rw [exp_neg, exp_log hMr]))) hMr
    rw [← mul_assoc, mul_inv_cancel₀ hMr.ne', one_mul] at h5
    linarith
  obtain ⟨σ, hσΩ, hσ⟩ := hex
  refine ⟨σ, fun x hx => ?_⟩
  have hm := hσ x hx
  simp only [Miss, Fintype.mem_piFinset, not_forall, mem_sdiff, not_and, not_not] at hm
  obtain ⟨t, ht⟩ := hm
  obtain ⟨b, hb, _⟩ := mem_image.1 (ht (Fintype.mem_piFinset.1 hσΩ t))
  have := mem_Icc.1 (hS hb)
  exact ⟨t, b, hb, by omega⟩
