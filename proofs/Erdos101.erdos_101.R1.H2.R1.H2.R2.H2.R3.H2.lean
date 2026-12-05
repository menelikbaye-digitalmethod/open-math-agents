import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R2.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R2.H2.R3
-- Credit: @davidtorcivia
-- Pigeonhole: a point of maximal pencil size in each colour class carries more than η n lines.

namespace OMA.PH

lemma pick {α : Type*} (η : ℝ) (hη : 0 < η) (n : ℕ) (X : Finset α) (d : α → ℕ) (b : ℕ)
    (hXn : X.card ≤ n) (hb : b ≤ ∑ x ∈ X, d x) (hlt : η * (n : ℝ) ^ 2 < (b : ℝ)) :
    ∃ x₀ ∈ X, η * (n : ℝ) < (d x₀ : ℝ) ∧ b ≤ d x₀ * X.card := by
  have hbpos : (0 : ℝ) < (b : ℝ) := lt_of_le_of_lt (by positivity) hlt
  have hne : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hb
    subst hb
    simp at hbpos
  obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image X d hne
  have hle : b ≤ d x₀ * X.card := by
    have := Finset.sum_le_card_nsmul X d (d x₀) hmax
    rw [smul_eq_mul] at this
    calc b ≤ ∑ x ∈ X, d x := hb
      _ ≤ X.card * d x₀ := this
      _ = d x₀ * X.card := mul_comm _ _
  refine ⟨x₀, hx₀, ?_, hle⟩
  have hn : (0 : ℝ) < (n : ℝ) := by
    have : 0 < X.card := Finset.card_pos.mpr hne
    exact_mod_cast lt_of_lt_of_le this hXn
  have h1 : (b : ℝ) ≤ (d x₀ : ℝ) * (n : ℝ) := by
    have h2 : (b : ℝ) ≤ (d x₀ : ℝ) * (X.card : ℝ) := by exact_mod_cast hle
    have h3 : (X.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hXn
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
  have h4 : η * (n : ℝ) * (n : ℝ) < (d x₀ : ℝ) * (n : ℝ) := by
    calc η * (n : ℝ) * (n : ℝ) = η * (n : ℝ) ^ 2 := by ring
      _ < (b : ℝ) := hlt
      _ ≤ _ := h1
  exact lt_of_mul_lt_mul_right h4 hn.le

end OMA.PH

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R3.H2 := by
  classical
  intro η hη n S X Y Z hSn hX hY hZ B hBX hBY hBZ hlt
  have hc : ∀ {T : Finset (EuclideanSpace ℝ (Fin 2))}, T ⊆ S → T.card ≤ n :=
    fun h => (Finset.card_le_card h).trans hSn
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.PH.pick η hη n X (fun x => (B.filter (fun L => x ∈ L)).card) B.card (hc hX) hBX hlt
  · exact OMA.PH.pick η hη n Y (fun x => (B.filter (fun L => x ∈ L)).card) B.card (hc hY) hBY hlt
  · exact OMA.PH.pick η hη n Z (fun x => (B.filter (fun L => x ∈ L)).card) B.card (hc hZ) hBZ hlt
