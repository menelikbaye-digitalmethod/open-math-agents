import OMAReductions.R_Erdos101_erdos_101_R12_H2_R3_H2_R1

theorem OMApg_main (ρ : ℝ) (hρ : 0 < ρ) : ∃ c : ℝ, 0 < c ∧
    ∀ (U : Finset (EuclideanSpace ℝ (Fin 2))) (deg : EuclideanSpace ℝ (Fin 2) → ℕ),
      (∀ p ∈ U, 3 * deg p ≤ U.card - 1) →
      (∀ p ∈ U, ρ * (U.card : ℝ) ≤ (deg p : ℝ)) →
      ∃ W : Finset (EuclideanSpace ℝ (Fin 2)), ∃ D : ℕ,
        W ⊆ U ∧ c * (U.card : ℝ) ≤ (W.card : ℝ) ∧
        ρ * (U.card : ℝ) ≤ (D : ℝ) ∧ 3 * D ≤ U.card - 1 ∧
        c * ρ * (U.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) ∧
        ∀ p ∈ W, D ≤ deg p ∧ deg p < 2 * D := by
  have hJpos : (0 : ℝ) < ((Nat.log 2 ⌈1 / ρ⌉₊ + 1 : ℕ) : ℝ) := by positivity
  refine ⟨1 / ((Nat.log 2 ⌈1 / ρ⌉₊ + 1 : ℕ) : ℝ), by positivity, ?_⟩
  intro U deg h1 h2
  rcases Finset.eq_empty_or_nonempty U with hU | hU
  · subst hU
    exact ⟨∅, 0, by simp, by simp, by simp, by simp, by simp, by simp⟩
  have hn : 0 < U.card := Finset.card_pos.2 hU
  have hnR : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hn
  have hd0 : 0 < ⌈ρ * (U.card : ℝ)⌉₊ := Nat.ceil_pos.2 (mul_pos hρ hnR)
  have hd0le : ∀ p ∈ U, ⌈ρ * (U.card : ℝ)⌉₊ ≤ deg p := fun p hp => Nat.ceil_le.2 (h2 p hp)
  have hd0R : ρ * (U.card : ℝ) ≤ (⌈ρ * (U.card : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hbig : U.card ≤ ⌈ρ * (U.card : ℝ)⌉₊ * ⌈1 / ρ⌉₊ := by
    have h3 : (1 / ρ : ℝ) ≤ (⌈1 / ρ⌉₊ : ℝ) := Nat.le_ceil _
    have h4 : (U.card : ℝ) ≤ (⌈ρ * (U.card : ℝ)⌉₊ : ℝ) * (⌈1 / ρ⌉₊ : ℝ) := by
      calc (U.card : ℝ) = (ρ * (U.card : ℝ)) * (1 / ρ) := by field_simp
        _ ≤ (⌈ρ * (U.card : ℝ)⌉₊ : ℝ) * (⌈1 / ρ⌉₊ : ℝ) :=
          mul_le_mul hd0R h3 (by positivity) (by positivity)
    exact_mod_cast h4
  have hmaps : ∀ p ∈ U, Nat.log 2 (deg p / ⌈ρ * (U.card : ℝ)⌉₊) ∈
      Finset.range (Nat.log 2 ⌈1 / ρ⌉₊ + 1) := by
    intro p hp
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.log_mono_right
    apply Nat.div_le_of_le_mul
    have := h1 p hp
    calc deg p ≤ U.card := by omega
      _ ≤ ⌈ρ * (U.card : ℝ)⌉₊ * ⌈1 / ρ⌉₊ := hbig
  have hb : (Finset.range (Nat.log 2 ⌈1 / ρ⌉₊ + 1)).card •
      ((U.card : ℝ) / ((Nat.log 2 ⌈1 / ρ⌉₊ + 1 : ℕ) : ℝ)) ≤ (U.card : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul]
    exact le_of_eq (by field_simp)
  obtain ⟨y, _, hy⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps
    (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero _)) hb
  have hWdeg : ∀ p ∈ U.filter (fun p => Nat.log 2 (deg p / ⌈ρ * (U.card : ℝ)⌉₊) = y),
      ⌈ρ * (U.card : ℝ)⌉₊ * 2 ^ y ≤ deg p ∧ deg p < 2 * (⌈ρ * (U.card : ℝ)⌉₊ * 2 ^ y) := by
    intro p hp
    obtain ⟨hpU, hpy⟩ := Finset.mem_filter.1 hp
    have hx : deg p / ⌈ρ * (U.card : ℝ)⌉₊ ≠ 0 :=
      (Nat.div_pos (hd0le p hpU) hd0).ne'
    have hlo : 2 ^ y ≤ deg p / ⌈ρ * (U.card : ℝ)⌉₊ := by
      rw [← hpy]; exact Nat.pow_log_le_self 2 hx
    have hhi : deg p / ⌈ρ * (U.card : ℝ)⌉₊ < 2 ^ (y + 1) := by
      rw [← hpy]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    have hm1 : ⌈ρ * (U.card : ℝ)⌉₊ * (deg p / ⌈ρ * (U.card : ℝ)⌉₊) ≤ deg p :=
      Nat.mul_div_le _ _
    have hm2 : deg p < ⌈ρ * (U.card : ℝ)⌉₊ * (deg p / ⌈ρ * (U.card : ℝ)⌉₊ + 1) :=
      Nat.lt_mul_div_succ _ hd0
    constructor
    · exact (Nat.mul_le_mul_left _ hlo).trans hm1
    · calc deg p < ⌈ρ * (U.card : ℝ)⌉₊ * (deg p / ⌈ρ * (U.card : ℝ)⌉₊ + 1) := hm2
        _ ≤ ⌈ρ * (U.card : ℝ)⌉₊ * 2 ^ (y + 1) := Nat.mul_le_mul_left _ hhi
        _ = 2 * (⌈ρ * (U.card : ℝ)⌉₊ * 2 ^ y) := by ring
  have hWpos : (0 : ℝ) <
      ((U.filter (fun p => Nat.log 2 (deg p / ⌈ρ * (U.card : ℝ)⌉₊) = y)).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hy
  have hWne : (U.filter (fun p => Nat.log 2 (deg p / ⌈ρ * (U.card : ℝ)⌉₊) = y)).Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast hWpos
  obtain ⟨p0, hp0⟩ := hWne
  have hDR : ρ * (U.card : ℝ) ≤ ((⌈ρ * (U.card : ℝ)⌉₊ * 2 ^ y : ℕ) : ℝ) := by
    have h5 : ⌈ρ * (U.card : ℝ)⌉₊ ≤ ⌈ρ * (U.card : ℝ)⌉₊ * 2 ^ y :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have h6 : (⌈ρ * (U.card : ℝ)⌉₊ : ℝ) ≤ ((⌈ρ * (U.card : ℝ)⌉₊ * 2 ^ y : ℕ) : ℝ) := by
      exact_mod_cast h5
    exact hd0R.trans h6
  refine ⟨U.filter (fun p => Nat.log 2 (deg p / ⌈ρ * (U.card : ℝ)⌉₊) = y),
    ⌈ρ * (U.card : ℝ)⌉₊ * 2 ^ y, Finset.filter_subset _ _, ?_, hDR, ?_, ?_, hWdeg⟩
  · rw [one_div, inv_mul_eq_div]; exact hy
  · have := (hWdeg p0 hp0).1
    have := h1 p0 (Finset.mem_filter.1 hp0).1
    omega
  · calc 1 / ((Nat.log 2 ⌈1 / ρ⌉₊ + 1 : ℕ) : ℝ) * ρ * (U.card : ℝ) ^ 2
        = ((U.card : ℝ) / ((Nat.log 2 ⌈1 / ρ⌉₊ + 1 : ℕ) : ℝ)) * (ρ * (U.card : ℝ)) := by ring
      _ ≤ _ := mul_le_mul hy hDR (by positivity) (by positivity)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R3_H2_R1.H1 := by
  intro ρ hρ
  obtain ⟨c, hc, h⟩ := OMApg_main ρ hρ
  refine ⟨c, hc, 0, ?_⟩
  intro U Q _ deg
  exact h U deg
