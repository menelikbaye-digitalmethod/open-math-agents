import OMAReductions.R_Erdos101_erdos_101_R9_H2_R4

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R4.H2 := by
  intro ε hε
  refine ⟨ε / 2, by positivity, 1, fun V W hN hcap hW4 hden => ?_⟩
  let I (w v : Fin 3 → ℝ) : Prop := w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
  let f (U : Finset (Fin 3 → ℝ)) := W.filter (fun w => V.filter (I w) ⊆ U)
  let Fam := V.powerset.filter (fun U => (W.card : ℝ) - ε / 2 * V.card * (V.card - U.card) ≤ (f U).card)
  have hVF : V ∈ Fam := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset_self V, ?_⟩
    have : f V = W := Finset.filter_true_of_mem (fun _ _ => Finset.filter_subset _ _)
    simp [this]
  obtain ⟨U, hUF, hUmin⟩ := Finset.exists_min_image Fam Finset.card ⟨V, hVF⟩
  obtain ⟨hUVp, hUpot⟩ := Finset.mem_filter.mp hUF
  have hUV : U ⊆ V := Finset.mem_powerset.mp hUVp
  have hmin : ∀ v ∈ U, ε / 2 * U.card ≤ ((f U).filter (I · v)).card := fun v hv => by
    have hUVc : (U.card : ℝ) ≤ V.card := by exact_mod_cast Finset.card_le_card hUV
    suffices ε / 2 * V.card ≤ ((f U).filter (I · v)).card from
      (mul_le_mul_of_nonneg_left hUVc (by positivity)).trans this
    by_contra! hlt
    have hfE : f (U.erase v) = (f U).filter (fun w => ¬ I w v) := by
      ext w; simp only [f, Finset.mem_filter]
      exact ⟨fun ⟨hwW, hsub⟩ => ⟨⟨hwW, hsub.trans (Finset.erase_subset _ _)⟩,
          fun hwv => Finset.notMem_erase v U (hsub (Finset.mem_filter.mpr ⟨hUV hv, hwv⟩))⟩,
        fun ⟨⟨hwW, hsub⟩, hwv⟩ => ⟨hwW, fun x hx => Finset.mem_erase.mpr
          ⟨fun hxv => hwv (hxv ▸ (Finset.mem_filter.mp hx).2), hsub hx⟩⟩⟩
    have hsplit : (((f U).filter (I · v)).card : ℝ) + ((f (U.erase v)).card : ℝ) = (f U).card := by
      rw [hfE]; exact_mod_cast Finset.card_filter_add_card_filter_not (I · v)
    have hU1 : 1 ≤ U.card := Finset.card_pos.mpr ⟨v, hv⟩
    have hmem : U.erase v ∈ Fam := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hUV), ?_⟩
      rw [Finset.card_erase_of_mem hv, Nat.cast_sub hU1, Nat.cast_one]
      nlinarith
    have := hUmin (U.erase v) hmem
    rw [Finset.card_erase_of_mem hv] at this; omega
  have hb4 : ∀ w ∈ f U, (U.filter (I w)).card = 4 := fun w hw => by
    obtain ⟨hwW, hsub⟩ := Finset.mem_filter.mp hw
    have : U.filter (I w) = V.filter (I w) := by
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hx, h⟩ => ⟨hUV hx, h⟩, fun ⟨hx, h⟩ => ⟨hsub (Finset.mem_filter.mpr ⟨hx, h⟩), h⟩⟩
    rw [this]; exact hW4 w hwW
  have h12 : 12 * (f U).card ≤ U.card * V.card := by
    have hs1 : 4 * (f U).card = ∑ v ∈ U, ((f U).filter (I · v)).card := by
      calc 4 * (f U).card = ∑ _w ∈ f U, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ w ∈ f U, (U.filter (I w)).card := (Finset.sum_congr rfl hb4).symm
        _ = _ := by simp only [Finset.card_filter]; exact Finset.sum_comm
    have hs2 : ∑ v ∈ U, 3 * ((f U).filter (I · v)).card ≤ ∑ _v ∈ U, V.card :=
      Finset.sum_le_sum fun v hv => by
        have hsubf : f U ⊆ W := Finset.filter_subset _ W
        have := Finset.card_le_card (Finset.filter_subset_filter (I · v) hsubf)
        have : 3 * (W.filter (I · v)).card ≤ V.card - 1 := hcap v (hUV hv); omega
    rw [← Finset.mul_sum, ← hs1, Finset.sum_const, smul_eq_mul] at hs2; omega
  have h12R : (12 * (f U).card : ℝ) ≤ U.card * V.card := by exact_mod_cast h12
  have hbig : ε / 2 * (V.card : ℝ) ^ 2 < (f U).card := by
    have : 0 ≤ ε / 2 * V.card * U.card := by positivity
    nlinarith
  have hUVc : (U.card : ℝ) ≤ V.card := by exact_mod_cast Finset.card_le_card hUV
  have hVpos : (0 : ℝ) < V.card := by exact_mod_cast hN
  refine ⟨U, f U, hUV, Finset.filter_subset _ _, ?_, ?_, hb4, hmin⟩
  · by_contra! h
    have : (U.card : ℝ) * V.card < ε / 2 * V.card * V.card := mul_lt_mul_of_pos_right h hVpos
    nlinarith
  · have : (U.card : ℝ) ^ 2 ≤ (V.card : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hUVc 2
    nlinarith
