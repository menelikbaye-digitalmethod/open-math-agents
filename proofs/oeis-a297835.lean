import OMAStatements.S_oeis_a297835
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

theorem OMA.solution : type_of% @OMA.S_oeis_a297835.main := by
  rintro a b ⟨a0, a1, b0, b1, e, ha, hb, c⟩ n hn
  have r : ∀ m, a (m+1+1) + b m = 2 * b (m+1) + 2*m+5 := fun m => by
    have h := e (m+1+1) (by omega)
    simp [a0, a1] at h
    omega
  have g : ∀ n, n + 3 ≤ b n := fun n => by simpa [b0] using hb.add_le_nat n 0
  have M : ∀ n, b n < b (n+1) := fun n => hb n.lt_succ_self
  have A : ∀ J i, a i ≤ a J ∨ a (J+1) ≤ a i := fun J i =>
    (le_or_gt i J).imp (ha.monotone ·) (ha.monotone ·)
  have K : ∀ n y, b n < y → (∀ i, a i ≠ y) → b (n+1) ≤ y := fun n y h1 h2 => by
    obtain ⟨k, rfl⟩ := (c y (by omega)).2 fun ⟨i, h⟩ => h2 i h
    exact hb.monotone (hb.lt_iff_lt.1 h1)
  have S : ∀ n, ∃ j, b n = n+j+3 ∧ a (j+1) < b n ∧ b n < a (j+1+1) ∧
      ∀ k, n = k+1 → b n ≤ b k + 2 := by
    intro n
    induction' n using Nat.strong_induction_on with n ih
    rcases n with _ | n
    · exact ⟨0, by omega, by simp [*], by have := r 0; simp at this ⊢; omega, by simp⟩
    · obtain ⟨j, h2, h3, h4, -⟩ := ih n n.lt_succ_self
      have := M n
      by_cases hcase : b n + 1 = a (j+1+1)
      · have := r j
        have := r (j+1)
        have := g (j+1)
        have := M j
        have := M (j+1)
        obtain ⟨_, -, -, -, h⟩ := ih (j+1) (by omega)
        have := h j rfl
        have := K n (b n + 2) (by omega) fun i h => by have := A (j+1+1) i; omega
        have : a (j+1+1) ≠ b (n+1) := fun h => (c _ (by omega)).1 ⟨_, rfl⟩ ⟨_, h⟩
        exact ⟨j+1, by omega, by omega, by omega, fun k h => by cases h; omega⟩
      · have := K n (b n + 1) (by omega) fun i h => by have := A (j+1) i; omega
        exact ⟨j, by omega, by omega, by omega, fun k h => by cases h; omega⟩
  have h0 := Real.sqrt_nonneg 2
  have hs := Real.mul_self_sqrt zero_le_two
  have hl : 1 ≤ √2 := by nlinarith
  have hu : √2 ≤ 3/2 := by nlinarith
  have B : ∀ n : ℕ, -2 ≤ a (n+1) - (2+√2)*(n+1) ∧ a (n+1) - (2+√2)*(n+1) ≤ 5 := by
    intro n
    induction' n using Nat.strong_induction_on with n ih
    rcases n with _ | m
    · simp [a1]
      linarith
    · obtain ⟨j, h2, h3, h4, h5⟩ := S (m+1)
      have := h5 m rfl
      have := r m
      have := M m
      have hj : j < m ∨ m = 0 ∧ j = 0 := by
        rcases j with _ | q
        · omega
        · have := r q
          have := g (q+1)
          have := M q
          omega
      obtain ⟨h6, h7, h8, h9⟩ : 3*m+10+j ≤ a (m+1+1) ∧ a (m+1+1) ≤ 3*m+11+j ∧
        a (j+1) + 1 ≤ m+j+4 ∧ m+j+5 ≤ a (j+1+1) := by omega
      rify at h6 h7 h8 h9
      have l := (ih j (by omega)).1
      have q : √2*√2*j = 2*j := by rw [hs]
      push_cast
      constructor
      · rcases hj with h | ⟨rfl, -⟩
        · have u := (ih (j+1) (by omega)).2
          push_cast at u
          nlinarith
        · norm_num at h6 ⊢
          linarith
      · nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := (B k).2
  push_cast
  linarith
