import OMAReductions.R_OeisA262824_conjecture_3_R1

/-! Bitmask sumset, the technique introduced for `OeisA262824.conjecture_2.R1.H1` in pull request #125265:
bit `i` of `F S g k` is set iff `i = g a + j` for some `a < k` with bit `j` of `S` set. The four-fold
sumset is built as one number and the kernel checks the bits of the range. -/

def OMA.F (S : ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => F S g k ||| S <<< g k

theorem OMA.hF {S g i} : ∀ {k}, (F S g k).testBit i → ∃ a, g a ≤ i ∧ S.testBit (i - g a)
  | 0, h => by simp [F] at h
  | k + 1, h => by
    simp only [F, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact h.elim hF (⟨k, ·⟩)

open OMA in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA262824_conjecture_3_R1.H1 := by
  intro n hn
  have : ∀ n ≤ 4999, (F (F (F (F 1 (· ^ 2) 71) (· ^ 3) 18) (2 * · ^ 3) 14) (3 * · ^ 4) 7).testBit n := by
    decide +kernel
  obtain ⟨z, _, h⟩ := hF (this n hn)
  obtain ⟨y, _, h⟩ := hF h
  obtain ⟨x, _, h⟩ := hF h
  obtain ⟨w, _, h⟩ := hF h
  exact ⟨w, x, y, z, by rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; omega⟩
