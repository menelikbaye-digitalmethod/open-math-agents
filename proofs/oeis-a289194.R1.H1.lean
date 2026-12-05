import OMAReductions.R_oeis_a289194_R1
import Mathlib

/-!
# Step `oeis-a289194.R1.H1`: the first ten terms

Each term is pinned down from `IsLeast`: the claimed value is admissible, and every smaller
positive candidate is either an earlier term or gives a product with an isolated binary 1.
Isolated ones of numbers below `512` are checked on the first ten bits.
-/

namespace A289194H1

open OMA.S_oeis_a289194

def nio (x : ℕ) : Bool :=
  (List.range 10).all fun i =>
    !x.testBit i || x.testBit (i + 1) || (decide (0 < i) && x.testBit (i - 1))

theorem nio_iff (x : ℕ) (hx : x < 512) : NoIsolatedOne x ↔ nio x = true := by
  unfold NoIsolatedOne nio
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h i _
    cases hb : x.testBit i
    · exact Or.inl (Or.inl rfl)
    · rcases h i hb with h1 | h1
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1
  · intro h i hb
    by_cases hi : i < 10
    · rcases h i hi with (h1 | h1) | h1
      · rw [hb] at h1; exact absurd h1 (by decide)
      · exact Or.inl h1
      · exact Or.inr h1
    · have h2 : x < 2 ^ i := lt_of_lt_of_le hx
        (le_trans (by norm_num : (512 : ℕ) ≤ 2 ^ 10) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [Nat.testBit_eq_false_of_lt h2] at hb
      exact absurd hb (by decide)

theorem step (a : ℕ → ℕ) (n v : ℕ)
    (h : IsLeast {m : ℕ | 0 < m ∧ (∀ k ≤ n, a k ≠ m) ∧ NoIsolatedOne (a n * m)} (a (n + 1)))
    (hv : 0 < v ∧ (∀ k ≤ n, a k ≠ v) ∧ NoIsolatedOne (a n * v))
    (hlow : ∀ m < v, 0 < m → (∀ k ≤ n, a k ≠ m) → ¬ NoIsolatedOne (a n * m)) :
    a (n + 1) = v := by
  have h1 := h.2 hv
  rcases lt_or_eq_of_le h1 with hlt | heq
  · exact absurd h.1.2.2 (hlow _ hlt h.1.1 h.1.2.1)
  · exact heq

end A289194H1

open OMA.S_oeis_a289194 A289194H1 in
theorem OMA.solution : OMA.R_oeis_a289194_R1.H1 := by
  intro a ha
  obtain ⟨h0, hS⟩ := ha
  have h1 : a 1 = 3 := by
    refine step a 0 3 (hS 0) ⟨by norm_num, ?_, ?_⟩ ?_
    · intro k hk
      interval_cases k <;> simp only [h0] <;> norm_num
    · rw [h0, nio_iff _ (by norm_num)]; decide
    · intro m hm hpos hne hN
      rw [h0, nio_iff _ (by omega)] at hN
      interval_cases m <;> first
      | exact absurd hN (by decide)
      | exact absurd h0 (hne 0 (by norm_num))
  have h2 : a 2 = 2 := by
    refine step a 1 2 (hS 1) ⟨by norm_num, ?_, ?_⟩ ?_
    · intro k hk
      interval_cases k <;> simp only [h0, h1] <;> norm_num
    · rw [h1, nio_iff _ (by norm_num)]; decide
    · intro m hm hpos hne hN
      rw [h1, nio_iff _ (by omega)] at hN
      interval_cases m <;> first
      | exact absurd hN (by decide)
      | exact absurd h0 (hne 0 (by norm_num))
      | exact absurd h1 (hne 1 (by norm_num))
  have h3 : a 3 = 6 := by
    refine step a 2 6 (hS 2) ⟨by norm_num, ?_, ?_⟩ ?_
    · intro k hk
      interval_cases k <;> simp only [h0, h1, h2] <;> norm_num
    · rw [h2, nio_iff _ (by norm_num)]; decide
    · intro m hm hpos hne hN
      rw [h2, nio_iff _ (by omega)] at hN
      interval_cases m <;> first
      | exact absurd hN (by decide)
      | exact absurd h0 (hne 0 (by norm_num))
      | exact absurd h1 (hne 1 (by norm_num))
      | exact absurd h2 (hne 2 (by norm_num))
  have h4 : a 4 = 4 := by
    refine step a 3 4 (hS 3) ⟨by norm_num, ?_, ?_⟩ ?_
    · intro k hk
      interval_cases k <;> simp only [h0, h1, h2, h3] <;> norm_num
    · rw [h3, nio_iff _ (by norm_num)]; decide
    · intro m hm hpos hne hN
      rw [h3, nio_iff _ (by omega)] at hN
      interval_cases m <;> first
      | exact absurd hN (by decide)
      | exact absurd h0 (hne 0 (by norm_num))
      | exact absurd h1 (hne 1 (by norm_num))
      | exact absurd h2 (hne 2 (by norm_num))
      | exact absurd h3 (hne 3 (by norm_num))
  have h5 : a 5 = 7 := by
    refine step a 4 7 (hS 4) ⟨by norm_num, ?_, ?_⟩ ?_
    · intro k hk
      interval_cases k <;> simp only [h0, h1, h2, h3, h4] <;> norm_num
    · rw [h4, nio_iff _ (by norm_num)]; decide
    · intro m hm hpos hne hN
      rw [h4, nio_iff _ (by omega)] at hN
      interval_cases m <;> first
      | exact absurd hN (by decide)
      | exact absurd h0 (hne 0 (by norm_num))
      | exact absurd h1 (hne 1 (by norm_num))
      | exact absurd h2 (hne 2 (by norm_num))
      | exact absurd h3 (hne 3 (by norm_num))
      | exact absurd h4 (hne 4 (by norm_num))
  have h6 : a 6 = 8 := by
    refine step a 5 8 (hS 5) ⟨by norm_num, ?_, ?_⟩ ?_
    · intro k hk
      interval_cases k <;> simp only [h0, h1, h2, h3, h4, h5] <;> norm_num
    · rw [h5, nio_iff _ (by norm_num)]; decide
    · intro m hm hpos hne hN
      rw [h5, nio_iff _ (by omega)] at hN
      interval_cases m <;> first
      | exact absurd hN (by decide)
      | exact absurd h0 (hne 0 (by norm_num))
      | exact absurd h1 (hne 1 (by norm_num))
      | exact absurd h2 (hne 2 (by norm_num))
      | exact absurd h3 (hne 3 (by norm_num))
      | exact absurd h4 (hne 4 (by norm_num))
      | exact absurd h5 (hne 5 (by norm_num))
  have h7 : a 7 = 12 := by
    refine step a 6 12 (hS 6) ⟨by norm_num, ?_, ?_⟩ ?_
    · intro k hk
      interval_cases k <;> simp only [h0, h1, h2, h3, h4, h5, h6] <;> norm_num
    · rw [h6, nio_iff _ (by norm_num)]; decide
    · intro m hm hpos hne hN
      rw [h6, nio_iff _ (by omega)] at hN
      interval_cases m <;> first
      | exact absurd hN (by decide)
      | exact absurd h0 (hne 0 (by norm_num))
      | exact absurd h1 (hne 1 (by norm_num))
      | exact absurd h2 (hne 2 (by norm_num))
      | exact absurd h3 (hne 3 (by norm_num))
      | exact absurd h4 (hne 4 (by norm_num))
      | exact absurd h5 (hne 5 (by norm_num))
      | exact absurd h6 (hne 6 (by norm_num))
  have h8 : a 8 = 5 := by
    refine step a 7 5 (hS 7) ⟨by norm_num, ?_, ?_⟩ ?_
    · intro k hk
      interval_cases k <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7] <;> norm_num
    · rw [h7, nio_iff _ (by norm_num)]; decide
    · intro m hm hpos hne hN
      rw [h7, nio_iff _ (by omega)] at hN
      interval_cases m <;> first
      | exact absurd hN (by decide)
      | exact absurd h0 (hne 0 (by norm_num))
      | exact absurd h1 (hne 1 (by norm_num))
      | exact absurd h2 (hne 2 (by norm_num))
      | exact absurd h3 (hne 3 (by norm_num))
      | exact absurd h4 (hne 4 (by norm_num))
      | exact absurd h5 (hne 5 (by norm_num))
      | exact absurd h6 (hne 6 (by norm_num))
      | exact absurd h7 (hne 7 (by norm_num))
  have h9 : a 9 = 11 := by
    refine step a 8 11 (hS 8) ⟨by norm_num, ?_, ?_⟩ ?_
    · intro k hk
      interval_cases k <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8] <;> norm_num
    · rw [h8, nio_iff _ (by norm_num)]; decide
    · intro m hm hpos hne hN
      rw [h8, nio_iff _ (by omega)] at hN
      interval_cases m <;> first
      | exact absurd hN (by decide)
      | exact absurd h0 (hne 0 (by norm_num))
      | exact absurd h1 (hne 1 (by norm_num))
      | exact absurd h2 (hne 2 (by norm_num))
      | exact absurd h3 (hne 3 (by norm_num))
      | exact absurd h4 (hne 4 (by norm_num))
      | exact absurd h5 (hne 5 (by norm_num))
      | exact absurd h6 (hne 6 (by norm_num))
      | exact absurd h7 (hne 7 (by norm_num))
      | exact absurd h8 (hne 8 (by norm_num))
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
