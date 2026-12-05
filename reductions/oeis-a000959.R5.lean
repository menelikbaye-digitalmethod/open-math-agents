import OMAStatements.S_oeis_a000959

-- Reduction oeis-a000959.R5 of A000959: Lucky numbers.
-- Credit: @joe-salamy-2
-- Column one of the difference triangle decides the target: at positive depth the
-- head of a row is 1 exactly when the entry of column one is 0 or 2. Rows at positive
-- depth are even in positive columns (every term of `b 2` from position one on is odd),
-- so an entry of column one is 0 or 2 exactly when it is at most 2. The one inequality
-- is split by depth: a finite prefix below depth 200 and its tail from 200 on. The rows
-- of `b 4` equal the rows of `b 2` from depth one on, so both cases follow.
-- R4 leaves row 200 binary; that implies H1 (binarity propagates down the triangle).

namespace OMA.R_oeis_a000959_R5

open OMA.S_oeis_a000959

/-- Column one of the triangle is at most two from depth 200 on. -/
def H1 : Prop :=
  ∀ t : ℕ, 200 ≤ t → gilbreath (b 2) t 1 ≤ 2

/-- Column one of the triangle is at most two below depth 200. A finite computation. -/
def H2 : Prop :=
  ∀ t : ℕ, 1 ≤ t → t < 200 → gilbreath (b 2) t 1 ≤ 2

lemma sieve_odd (k i : ℕ) : s k i % 2 = 1 := by
  induction k generalizing i with
  | zero => simp [s]
  | succ k ih => exact ih _

lemma abs_options (z : ℤ) : |z| = z ∨ |z| = -z := by
  by_cases hz : 0 ≤ z
  · exact Or.inl (abs_of_nonneg hz)
  · exact Or.inr (abs_of_neg (by omega))

/-- At positive depth every positive column is even: the entries of `b 2` from
position one on are all odd. -/
lemma tail_parity (t i : ℕ) (hi : 0 < i) :
    gilbreath (b 2) t i % 2 = if t = 0 then 1 else 0 := by
  induction t generalizing i with
  | zero =>
    simp only [gilbreath, b, if_neg (Nat.ne_of_gt hi), if_true]
    split
    · decide
    · have ho := sieve_odd i i
      unfold lucky
      omega
  | succ t ih =>
    simp only [gilbreath, Nat.succ_ne_zero, if_false]
    have hl := ih i hi
    have hr := ih (i + 1) (by omega)
    rcases abs_options (gilbreath (b 2) t (i + 1) - gilbreath (b 2) t i) with h | h <;>
      rw [h] <;> omega

/-- The rows of `b 4` are the rows of `b 2` from depth one on. -/
lemma same_rows (n i : ℕ) : gilbreath (b 4) (n + 1) i = gilbreath (b 2) (n + 1) i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => decide
    | succ i => simp [gilbreath, b]
  | succ n ih =>
    change |gilbreath (b 4) (n + 1) (i + 1) - gilbreath (b 4) (n + 1) i| =
      |gilbreath (b 2) (n + 1) (i + 1) - gilbreath (b 2) (n + 1) i|
    rw [ih, ih]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000959.main := by
  intro col1_tail col1_head
  have small : ∀ t : ℕ, 1 ≤ t → gilbreath (b 2) t 1 ≤ 2 := by
    intro t ht
    by_cases h : t < 200
    · exact col1_head t ht h
    · exact col1_tail t (by omega)
  have head (n : ℕ) : gilbreath (b 2) (n + 1) 0 = 1 := by
    induction n with
    | zero => decide
    | succ n ih =>
      change |gilbreath (b 2) (n + 1) 1 - gilbreath (b 2) (n + 1) 0| = 1
      rw [ih]
      have parity := tail_parity (n + 1) 1 (by omega)
      rw [if_neg (show n + 1 ≠ 0 by omega)] at parity
      have bound := small (n + 1) (by omega)
      have nonneg : 0 ≤ gilbreath (b 2) (n + 1) 1 := abs_nonneg _
      have two : gilbreath (b 2) (n + 1) 1 = 0 ∨ gilbreath (b 2) (n + 1) 1 = 2 := by omega
      rcases two with h | h <;> rw [h] <;> decide
  intro c hc k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rcases (show c = 2 ∨ c = 4 from hc) with rfl | rfl
  · exact head n
  · exact (same_rows n 0).trans (head n)

end OMA.R_oeis_a000959_R5
