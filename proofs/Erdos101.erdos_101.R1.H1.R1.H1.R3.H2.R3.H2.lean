import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3
-- Credit: @davidtorcivia
-- Cauchy-Schwarz on pencil sizes, then prune: lines all of whose points are light number at most rho |W|^2 / 3.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3.H2 := by
  classical
  intro ρ hρ W U hUW A hA h3
  let d : EuclideanSpace ℝ (Fin 2) → ℕ := fun p => (A.filter (fun L => p ∈ L)).card
  have hdc : ∀ (U' : Finset (EuclideanSpace ℝ (Fin 2)))
      (A' : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
      ∑ p ∈ U', (A'.filter (fun L => p ∈ L)).card = ∑ L ∈ A', (U'.filter (fun p => p ∈ L)).card := by
    intro U' A'
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hUW' : (U.card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast Finset.card_le_card hUW
  have hWnn : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
  have part1 : (9 * ρ ^ 2) * (W.card : ℝ) ^ 3 ≤ ∑ p ∈ U, (d p : ℝ) ^ 2 := by
    have h3A : 3 * A.card ≤ ∑ p ∈ U, d p := by
      show 3 * A.card ≤ ∑ p ∈ U, (A.filter (fun L => p ∈ L)).card
      rw [hdc U A]
      have := Finset.card_nsmul_le_sum A (fun L => (U.filter (fun p => p ∈ L)).card) 3 h3
      rw [smul_eq_mul] at this
      omega
    have h3A' : 3 * (A.card : ℝ) ≤ ∑ p ∈ U, (d p : ℝ) := by exact_mod_cast h3A
    have hcs : (∑ p ∈ U, (d p : ℝ)) ^ 2 ≤ (U.card : ℝ) * ∑ p ∈ U, (d p : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hS2nn : (0 : ℝ) ≤ ∑ p ∈ U, (d p : ℝ) ^ 2 := Finset.sum_nonneg (fun p _ => by positivity)
    have hb : (0 : ℝ) ≤ 3 * (ρ * (W.card : ℝ) ^ 2) := by positivity
    have hmain : (W.card : ℝ) * ((9 * ρ ^ 2) * (W.card : ℝ) ^ 3) ≤
        (W.card : ℝ) * ∑ p ∈ U, (d p : ℝ) ^ 2 := by
      calc (W.card : ℝ) * ((9 * ρ ^ 2) * (W.card : ℝ) ^ 3) = (3 * (ρ * (W.card : ℝ) ^ 2)) ^ 2 := by ring
        _ ≤ (3 * (A.card : ℝ)) ^ 2 := pow_le_pow_left₀ hb (by linarith) 2
        _ ≤ (∑ p ∈ U, (d p : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h3A' 2
        _ ≤ (U.card : ℝ) * ∑ p ∈ U, (d p : ℝ) ^ 2 := hcs
        _ ≤ (W.card : ℝ) * ∑ p ∈ U, (d p : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hUW' hS2nn
    by_cases h0 : W.card = 0
    · simpa [h0] using hS2nn
    · have hpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      exact le_of_mul_le_mul_left hmain hpos
  let Uhi := U.filter (fun p => ρ * (W.card : ℝ) ≤ (d p : ℝ))
  let Ulo := U.filter (fun p => ¬ ρ * (W.card : ℝ) ≤ (d p : ℝ))
  let Ahi := A.filter (fun L => ∃ p ∈ Uhi, p ∈ L)
  let Bad := A.filter (fun L => ¬ ∃ p ∈ Uhi, p ∈ L)
  have hsplit : Ahi.card + Bad.card = A.card := Finset.card_filter_add_card_filter_not _
  have hbad3 : 3 * Bad.card ≤ ∑ L ∈ Bad, (U.filter (fun p => p ∈ L)).card := by
    have := Finset.card_nsmul_le_sum Bad (fun L => (U.filter (fun p => p ∈ L)).card) 3
      (fun L hL => h3 L (Finset.mem_filter.mp hL).1)
    rw [smul_eq_mul] at this
    omega
  have hbadeq : ∀ L ∈ Bad, U.filter (fun p => p ∈ L) = Ulo.filter (fun p => p ∈ L) := by
    intro L hL
    ext p
    simp only [Ulo, Finset.mem_filter]
    constructor
    · rintro ⟨hpU, hpL⟩
      exact ⟨⟨hpU, fun hhi => (Finset.mem_filter.mp hL).2 ⟨p, Finset.mem_filter.mpr ⟨hpU, hhi⟩, hpL⟩⟩, hpL⟩
    · rintro ⟨⟨hpU, _⟩, hpL⟩
      exact ⟨hpU, hpL⟩
  have h4 : ∑ L ∈ Bad, (U.filter (fun p => p ∈ L)).card =
      ∑ p ∈ Ulo, (Bad.filter (fun L => p ∈ L)).card := by
    rw [Finset.sum_congr rfl (fun L hL => by rw [hbadeq L hL])]
    exact (hdc Ulo Bad).symm
  have h5 : ∀ p ∈ Ulo, ((Bad.filter (fun L => p ∈ L)).card : ℝ) ≤ ρ * (W.card : ℝ) := by
    intro p hp
    have hlt := not_le.mp (Finset.mem_filter.mp hp).2
    have hle : (Bad.filter (fun L => p ∈ L)).card ≤ d p :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have hle' : ((Bad.filter (fun L => p ∈ L)).card : ℝ) ≤ (d p : ℝ) := by exact_mod_cast hle
    linarith
  have h6 : (3 : ℝ) * (Bad.card : ℝ) ≤ ρ * (W.card : ℝ) ^ 2 := by
    have a1 : (3 : ℝ) * (Bad.card : ℝ) ≤ ∑ p ∈ Ulo, ((Bad.filter (fun L => p ∈ L)).card : ℝ) := by
      have := hbad3
      rw [h4] at this
      exact_mod_cast this
    have a2 := Finset.sum_le_card_nsmul Ulo (fun p => ((Bad.filter (fun L => p ∈ L)).card : ℝ))
      (ρ * (W.card : ℝ)) h5
    rw [nsmul_eq_mul] at a2
    have a3 : (Ulo.card : ℝ) ≤ (W.card : ℝ) := by
      exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans hUW)
    have a4 : (Ulo.card : ℝ) * (ρ * (W.card : ℝ)) ≤ (W.card : ℝ) * (ρ * (W.card : ℝ)) :=
      mul_le_mul_of_nonneg_right a3 (by positivity)
    calc (3 : ℝ) * (Bad.card : ℝ) ≤ _ := a1
      _ ≤ _ := a2
      _ ≤ _ := a4
      _ = ρ * (W.card : ℝ) ^ 2 := by ring
  refine ⟨part1, Uhi, Finset.filter_subset _ _, Ahi, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · have hs : (Ahi.card : ℝ) + (Bad.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hsplit
    linarith
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro L hL
    exact (Finset.mem_filter.mp hL).2
