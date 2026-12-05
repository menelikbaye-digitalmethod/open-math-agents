import OMAReductions.R_OeisA227923_conjecture_1_R1

/-! A reduction of the prime-pair representation problem using residues modulo 5. -/

-- Reduction OeisA227923.conjecture_1.R1.H2.R1 of step OeisA227923.conjecture_1.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA227923_conjecture_1_R1_H2_R1

private def sophieIndex (x : ℕ) : Prop :=
  (6 * x - 1).Prime ∧ (12 * x - 1).Prime

private def twinIndex (y : ℕ) : Prop :=
  (6 * y - 1).Prime ∧ (6 * y + 1).Prime

private def endpoint (n : ℕ) : Prop :=
  twinIndex (n - 1) ∨ sophieIndex (n - 1)

/-- For totals congruent to 1 modulo 5, the interior residue pair is (4, 2). -/
def H1 : Prop :=
  ∀ m : ℕ, 300 < 5 * m + 6 → ¬ endpoint (5 * m + 6) →
    ∃ u v : ℕ, u + v = m ∧
      (30 * u + 23).Prime ∧ (60 * u + 47).Prime ∧
      (30 * v + 11).Prime ∧ (30 * v + 13).Prime

/-- For totals congruent to 3 modulo 5, the interior residue pair is (0, 3). -/
def H2 : Prop :=
  ∀ m : ℕ, 300 < 5 * m + 8 → ¬ endpoint (5 * m + 8) →
    ∃ u v : ℕ, u + v = m ∧
      (30 * u + 29).Prime ∧ (60 * u + 59).Prime ∧
      (30 * v + 17).Prime ∧ (30 * v + 19).Prime

/-- The other totals have several admissible residue pairs modulo 5. -/
def H3 : Prop :=
  ∀ n : ℕ, 300 < n → (n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 4) →
    ¬ endpoint n →
    ∃ r s u v : ℕ, (r = 2 ∨ r = 4 ∨ r = 5) ∧
      (s = 2 ∨ s = 3 ∨ s = 5) ∧ 5 * (u + v) + r + s = n ∧
      sophieIndex (5 * u + r) ∧ twinIndex (5 * v + s)

private theorem a_pos_of_indices {n x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hsum : x + y = n) (hs : sophieIndex x) (ht : twinIndex y) :
    0 < OeisA227923.a n := by
  have hsub : n - x = y := by omega
  unfold OeisA227923.a
  apply Finset.card_pos.mpr
  exact ⟨x, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
      dsimp only
      rw [hsub]
      exact ⟨hs.1, hs.2, ht.1, ht.2⟩⟩⟩

theorem main : H1 → H2 → H3 → OMA.R_OeisA227923_conjecture_1_R1.H2 := by
  intro h1 h2 h3 n hn
  by_cases he : endpoint n
  · rcases he with ht | hs
    · exact a_pos_of_indices (x := 1) (y := n - 1) (by decide) (by omega)
        (by omega) (by unfold sophieIndex; decide : sophieIndex 1) ht
    · exact a_pos_of_indices (x := n - 1) (y := 1) (by omega) (by decide)
        (by omega) hs (by unfold twinIndex; decide : twinIndex 1)
  · by_cases hmod1 : n % 5 = 1
    · let m := (n - 6) / 5
      have hm : n = 5 * m + 6 := by dsimp [m]; omega
      obtain ⟨u, v, huv, hp, hq, hr, hs⟩ :=
        h1 m (by omega) (by simpa only [← hm] using he)
      refine a_pos_of_indices (x := 5 * u + 4) (y := 5 * v + 2)
        (by omega) (by omega) (by omega) ?_ ?_
      · unfold sophieIndex
        rw [show 6 * (5 * u + 4) - 1 = 30 * u + 23 by omega,
          show 12 * (5 * u + 4) - 1 = 60 * u + 47 by omega]
        exact ⟨hp, hq⟩
      · unfold twinIndex
        rw [show 6 * (5 * v + 2) - 1 = 30 * v + 11 by omega,
          show 6 * (5 * v + 2) + 1 = 30 * v + 13 by omega]
        exact ⟨hr, hs⟩
    · by_cases hmod3 : n % 5 = 3
      · let m := (n - 8) / 5
        have hm : n = 5 * m + 8 := by dsimp [m]; omega
        obtain ⟨u, v, huv, hp, hq, hr, hs⟩ :=
          h2 m (by omega) (by simpa only [← hm] using he)
        refine a_pos_of_indices (x := 5 * u + 5) (y := 5 * v + 3)
          (by omega) (by omega) (by omega) ?_ ?_
        · unfold sophieIndex
          rw [show 6 * (5 * u + 5) - 1 = 30 * u + 29 by omega,
            show 12 * (5 * u + 5) - 1 = 60 * u + 59 by omega]
          exact ⟨hp, hq⟩
        · unfold twinIndex
          rw [show 6 * (5 * v + 3) - 1 = 30 * v + 17 by omega,
            show 6 * (5 * v + 3) + 1 = 30 * v + 19 by omega]
          exact ⟨hr, hs⟩
      · obtain ⟨r, s, u, v, hr, hs, hsum, hp, hq⟩ := h3 n hn (by omega) he
        exact a_pos_of_indices (x := 5 * u + r) (y := 5 * v + s)
          (by omega) (by omega) (by omega) hp hq

end OMA.R_OeisA227923_conjecture_1_R1_H2_R1
