import OMAStatements.S_oeis_a390117

-- Reduction oeis-a390117.R1 of A390117
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a390117_R1

open OMA.S_oeis_a390117

/-- A prime in the residue class 1 modulo 2n with a positive progression
parameter of square at most n. The tight case n = 19 is checked separately. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 19 →
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n + 1).Prime

/-- The corresponding prime in the residue class -1 modulo 2n.
Three small moduli instead use direct witnesses at the original bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 1 → n ≠ 13 → n ≠ 118 →
    ∃ k : ℕ, 0 < k ∧ k ^ 2 ≤ n ∧ (2 * k * n - 1).Prime

lemma le_two_sqrt_of_square {m b : ℕ} (h : m ^ 2 ≤ 4 * b) :
    (m : ℝ) ≤ 2 * Real.sqrt (b : ℝ) := by
  have hh : (m : ℝ) ^ 2 ≤ 4 * (b : ℝ) := by exact_mod_cast h
  have hhalf : ((m : ℝ) / 2) ^ 2 ≤ (b : ℝ) := by nlinarith
  have hroot := Real.le_sqrt_of_sq_le hhalf
  linarith

lemma doubled_square_bound {k n : ℕ} (h : k ^ 2 ≤ n) (c : ℕ) :
    (2 * k) ^ 2 ≤ 4 * (n + c) := by
  rw [mul_pow, show (2 : ℕ) ^ 2 = 4 by decide]
  exact Nat.mul_le_mul_left 4 (h.trans (Nat.le_add_right n c))

lemma least_of_candidate {n m : ℕ} (hm : 1 < m) (hp : (m * n + 1).Prime)
    (hb : m ^ 2 ≤ 4 * (n + 6)) :
    (a n : ℝ) ≤ 2 * Real.sqrt (n + 6) := by
  have ha : a n ≤ m := Nat.sInf_le ⟨hm, hp⟩
  have hac : (a n : ℝ) ≤ (m : ℝ) := by exact_mod_cast ha
  exact hac.trans (by simpa only [Nat.cast_add, Nat.cast_ofNat] using le_two_sqrt_of_square hb)

lemma minus_of_candidate {n m : ℕ} (hm : 0 < m) (hp : (m * n - 1).Prime)
    (hb : m ^ 2 ≤ 4 * (n + 3)) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ 2 * Real.sqrt (n + 3) ∧ (m * n - 1).Prime :=
  ⟨m, hm, by simpa only [Nat.cast_add, Nat.cast_ofNat] using le_two_sqrt_of_square hb, hp⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a390117.main := by
  intro hPlus hMinus
  constructor
  · intro n hn
    by_cases h19 : n = 19
    · subst n
      exact least_of_candidate (m := 10) (by norm_num) (by norm_num) (by norm_num)
    · obtain ⟨k, hk, hsq, hp⟩ := hPlus n hn h19
      exact least_of_candidate (by omega) hp (doubled_square_bound hsq 6)
  · intro n hn
    by_cases h1 : n = 1
    · subst n
      exact minus_of_candidate (m := 3) (by norm_num) (by norm_num) (by norm_num)
    by_cases h13 : n = 13
    · subst n
      exact minus_of_candidate (m := 8) (by norm_num) (by norm_num) (by norm_num)
    by_cases h118 : n = 118
    · subst n
      exact minus_of_candidate (m := 3) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨k, hk, hsq, hp⟩ := hMinus n hn h1 h13 h118
    exact minus_of_candidate (by omega) hp (doubled_square_bound hsq 3)

end OMA.R_oeis_a390117_R1
