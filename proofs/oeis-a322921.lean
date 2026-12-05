import OMAStatements.S_oeis_a322921
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith

/-! Disproof: kernel-evaluated gcd-with-factorial primality counts give 1006 decompositions of 80080 but only 1005 of 80082. -/

open OMA.S_oeis_a322921 Finset Nat

def q (n : ℕ) : Bool :=
  1 < n && n.gcd (min (n - 1) 282)! == 1

lemma ss (n : ℕ) (h : n ≤ 80082) : q n ↔ n.Prime := by
  by_cases p : n.Prime
  · simp [q, p, p.one_lt, p.coprime_factorial_of_lt, p.pos]
  · simp [q, p]
    intro a b
    have := minFac_sq_le_self (by omega) p
    have := (coprime_factorial_iff (by omega)).1 b
    have := (not_prime_iff_minFac_lt a).1 p
    nlinarith [show 283 ≤ n.minFac by omega]

def c (n s : ℕ) : ℕ → ℕ
  | 0 => if s ≤ n / 2 ∧ q s ∧ q (n - s) then 1 else 0
  | d + 1 => c n s d + c n (s + 2 ^ d) d

lemma ce (n s d : ℕ) (h : n ≤ 80082) : c n s d =
    ∑ j ∈ range (2 ^ d), if s + j ≤ n / 2 ∧ (s + j).Prime ∧ (n - (s + j)).Prime then 1 else 0 := by
  induction d generalizing s with
  | zero =>
    by_cases h' : s ≤ n / 2
    · simp [c, h', ss s (by omega), ss (n - s) (by omega), -sum_boole]
    · simp [c, h', -sum_boole]
  | succ d ih => simp only [c, ih, pow_succ, mul_two, sum_range_add, add_assoc]

lemma ct (n v : ℕ) (h : n ≤ 80082) (e : c n 0 16 = v) : decompositions n = v := by
  rw [← e, ce _ _ _ h, ← card_filter, decompositions]
  apply congrArg
  ext p
  grind

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a322921.main) := by
  intro h
  have : decompositions 80080 ≤ decompositions 80082 := h 80078 (by decide) (by decide) 2 1 (by decide)
  rw [ct _ 1006 (by decide) (by decide +kernel), ct _ 1005 (by decide) (by decide +kernel)] at this
  simp at this
