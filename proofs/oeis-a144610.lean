import OMAStatements.S_oeis_a144610

namespace OMA.S_oeis_a144610

lemma up_iff {s : ℝ} (hs : 0 ≤ s) (x y : ℕ) :
    ((y + 1 : ℕ) : ℝ) ≤ s * x ↔ y + 1 ≤ ⌊s * x⌋₊ :=
  (Nat.le_floor_iff (mul_nonneg hs (Nat.cast_nonneg x))).symm

lemma floor_mono {s : ℝ} (hs : 0 ≤ s) {a b : ℕ} (h : a ≤ b) : ⌊s * a⌋₊ ≤ ⌊s * b⌋₊ :=
  Nat.floor_le_floor (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hs)

/-- The path stays in the band floor(s (x - 1)) <= y <= floor(s x) and makes one move per step. -/
theorem inv {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    1 ≤ (pos s m).1 ∧ (pos s m).1 + (pos s m).2 = m + 1 ∧ (pos s m).2 ≤ ⌊s * (pos s m).1⌋₊ ∧
      ⌊s * ((pos s m).1 - 1 : ℕ)⌋₊ ≤ (pos s m).2 := by
  induction m with
  | zero => simp [pos]
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [pos]
    split_ifs with hc
    · rw [up_iff hs] at hc
      dsimp only
      refine ⟨h1, by omega, hc, by omega⟩
    · rw [up_iff hs] at hc
      dsimp only
      refine ⟨by omega, by omega, ?_, ?_⟩
      · exact le_trans h3 (floor_mono hs (by omega))
      · rw [show (pos s m).1 + 1 - 1 = (pos s m).1 by omega]
        omega

theorem sturm_eq_zero_iff {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    sturm s (m + 1) = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ m + 1 = k + ⌊s * k⌋₊ := by
  obtain ⟨h1, h2, h3, h4⟩ := inv hs m
  rw [sturm]
  split_ifs with hc
  · rw [up_iff hs] at hc
    simp only [false_iff, not_exists, not_and]
    intro k hk heq
    rcases Nat.lt_trichotomy (pos s m).1 k with hlt | heq' | hgt
    · have := floor_mono hs (s := s) hlt.le
      omega
    · rw [heq'] at hc h2
      omega
    · have := floor_mono hs (s := s) (show k ≤ (pos s m).1 - 1 by omega)
      omega
  · rw [up_iff hs] at hc
    simp only [true_iff]
    exact ⟨(pos s m).1, h1, by omega⟩

theorem sturm_le_one (s : ℝ) (n : ℕ) : sturm s n ≤ 1 := by
  cases n with
  | zero => simp [sturm]
  | succ m =>
    rw [sturm]
    split_ifs <;> omega

theorem conjecture : ∀ n : ℕ, 1 ≤ n → sturm (Real.exp 1) n = cut n := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hs : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hiff := sturm_eq_zero_iff hs m
  have hle := sturm_le_one (Real.exp 1) (m + 1)
  unfold cut
  by_cases h : ∃ k : ℕ, 1 ≤ k ∧ m + 1 = k + ⌊(k : ℝ) * Real.exp 1⌋₊
  · rw [if_pos h]
    apply hiff.mpr
    obtain ⟨k, hk, heq⟩ := h
    exact ⟨k, hk, by rw [heq, mul_comm]⟩
  · rw [if_neg h]
    have : sturm (Real.exp 1) (m + 1) ≠ 0 := by
      intro h0
      obtain ⟨k, hk, heq⟩ := hiff.mp h0
      exact h ⟨k, hk, by rw [heq, mul_comm]⟩
    omega

end OMA.S_oeis_a144610

theorem OMA.solution : type_of% @OMA.S_oeis_a144610.main :=
  OMA.S_oeis_a144610.conjecture
