import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R1_H1_R1

/-! Pigeonhole: colour the box by the colour of the weighted projection and take a largest fibre. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R1_H1_R1.H2
  intro k N hk hN f
  intro G p
  have hq1 : 1 ≤ N / (k * k + 1) := Nat.div_pos hN (by positivity)
  have hqN : N / (k * k + 1) * (k * k + 1) ≤ N := Nat.div_mul_le_self N (k * k + 1)
  have hp : ∀ x ∈ G, p x ∈ Finset.Icc 1 N := by
    intro x hx
    simp only [G, Fintype.mem_piFinset, Finset.mem_Iic] at hx
    have hsum : ∑ j : Fin k, j.val * x j ≤ ∑ _j : Fin k, k * (N / (k * k + 1)) := by
      apply Finset.sum_le_sum
      intro j _
      exact Nat.mul_le_mul (le_of_lt j.isLt) (hx j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    simp only [p, Finset.mem_Icc]
    constructor
    · omega
    · nlinarith
  have hGne : G.Nonempty := ⟨fun _ => 0, by simp [G]⟩
  have hmaps : ∀ x ∈ G, f (p x) ∈ (Finset.Icc 1 N).image f :=
    fun x hx => Finset.mem_image_of_mem f (hp x hx)
  have htne : ((Finset.Icc 1 N).image f).Nonempty := by
    obtain ⟨x, hx⟩ := hGne
    exact ⟨_, hmaps x hx⟩
  have key : ∃ c ∈ (Finset.Icc 1 N).image f,
      G.card ≤ (G.filter (fun x => f (p x) = c)).card * ((Finset.Icc 1 N).image f).card := by
    by_contra hcon
    push_neg at hcon
    have h1 : G.card = ∑ c ∈ (Finset.Icc 1 N).image f, (G.filter (fun x => f (p x) = c)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have h2 : ∑ c ∈ (Finset.Icc 1 N).image f,
        (G.filter (fun x => f (p x) = c)).card * ((Finset.Icc 1 N).image f).card
          < ∑ _c ∈ (Finset.Icc 1 N).image f, G.card :=
      Finset.sum_lt_sum_of_nonempty htne hcon
    rw [← Finset.sum_mul, ← h1, Finset.sum_const, smul_eq_mul, Nat.mul_comm] at h2
    exact lt_irrefl _ h2
  obtain ⟨c, _, hcard⟩ := key
  refine ⟨G.filter (fun x => f (p x) = c), Finset.filter_subset _ _, c, ?_, hcard, ?_⟩
  · have hG : 0 < G.card := Finset.card_pos.mpr hGne
    rcases Nat.eq_zero_or_pos (G.filter (fun x => f (p x) = c)).card with h0 | h0
    · rw [h0, Nat.zero_mul] at hcard
      omega
    · exact h0
  · intro x hx
    rw [Finset.mem_filter] at hx
    exact ⟨hp x hx.1, hx.2⟩
