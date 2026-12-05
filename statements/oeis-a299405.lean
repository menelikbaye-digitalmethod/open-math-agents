import Mathlib

/-!
# A299405: Kimberling's bounds for the anti-tetranacci system

Source: https://oeis.org/A299405
Credit: @ivillar

Status: false as stated (counterexample n = 0: 17*0 - 11 - 4*a(0) = -15 < 0), kept as the target of a
disproof. With the offset 0 of the entry all five lower bounds fail at every n < 20000 (computed). Read
with n + 1 in place of n, the bounds hold for n < 20000 except the upper bound for c, which fails first at
n = 26 (c(26) = 113 and 17*27 - 3 - 4*113 = 4 > 3), so the conjecture is false under that reading too.

A299405 (offset 0): solution (a(n)) of the system of 5 complementary equations in Comments;
data 1, 5, 9, 14, 18, 22, 27, 31, 35, 39, 43, 48, ...

Define sequences a(n), b(n), c(n), d(n) recursively, starting with a(0) = 1, b(0) = 2, c(0) = 3:
a(n) = least new; b(n) = least new; c(n) = least new; d(n) = least new; e(n) = a(n) + b(n) + c(n) + d(n);
where "least new k" means the least positive integer not yet placed.

Conjecture (Clark Kimberling, Apr 22 2018): for all n >= 0,
0 <= 17n - 11 - 4 a(n) <= 4, 0 <= 17n - 7 - 4 b(n) <= 4, 0 <= 17n - 3 - 4 c(n) <= 3,
0 <= 17n + 1 - 4 d(n) <= 3, 0 <= 17n - 5 - e(n) <= 3.

Formalization: `round n` gives (a(n), b(n), c(n), d(n), e(n)) and the set of all numbers placed in rounds
0, ..., n; in round 0, a, b, c are the given values 1, 2, 3 and d(0) is the least new number; in round
n + 1 each of a, b, c, d is the least positive integer not placed before it (in rounds 0..n or earlier in
the same round), and e is their sum. `main` is the conjecture, with the inequalities in ℤ.
-/

namespace OMA.S_oeis_a299405

/-- The least positive integer not in s. -/
noncomputable def leastNew (s : Finset ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ k ∉ s}

/-- Round n: (a(n), b(n), c(n), d(n), e(n)) and the numbers placed in rounds 0, ..., n. -/
noncomputable def round : ℕ → (ℕ × ℕ × ℕ × ℕ × ℕ) × Finset ℕ
  | 0 =>
    let d := leastNew {1, 2, 3}
    ((1, 2, 3, d, 1 + 2 + 3 + d), {1, 2, 3, d, 1 + 2 + 3 + d})
  | n + 1 =>
    let P := (round n).2
    let a := leastNew P
    let b := leastNew (insert a P)
    let c := leastNew (insert b (insert a P))
    let d := leastNew (insert c (insert b (insert a P)))
    ((a, b, c, d, a + b + c + d),
      insert (a + b + c + d) (insert d (insert c (insert b (insert a P)))))

/-- A299405(n). -/
noncomputable def a (n : ℕ) : ℕ := (round n).1.1
/-- A299637(n). -/
noncomputable def b (n : ℕ) : ℕ := (round n).1.2.1
noncomputable def c (n : ℕ) : ℕ := (round n).1.2.2.1
noncomputable def d (n : ℕ) : ℕ := (round n).1.2.2.2.1
/-- e(n) = a(n) + b(n) + c(n) + d(n), the anti-tetranacci sequence. -/
noncomputable def e (n : ℕ) : ℕ := (round n).1.2.2.2.2

/-- Kimberling's conjecture, as stated in the entry (offset 0). -/
theorem main : ∀ n : ℕ,
    (0 ≤ 17 * (n : ℤ) - 11 - 4 * (a n : ℤ) ∧ 17 * (n : ℤ) - 11 - 4 * (a n : ℤ) ≤ 4) ∧
    (0 ≤ 17 * (n : ℤ) - 7 - 4 * (b n : ℤ) ∧ 17 * (n : ℤ) - 7 - 4 * (b n : ℤ) ≤ 4) ∧
    (0 ≤ 17 * (n : ℤ) - 3 - 4 * (c n : ℤ) ∧ 17 * (n : ℤ) - 3 - 4 * (c n : ℤ) ≤ 3) ∧
    (0 ≤ 17 * (n : ℤ) + 1 - 4 * (d n : ℤ) ∧ 17 * (n : ℤ) + 1 - 4 * (d n : ℤ) ≤ 3) ∧
    (0 ≤ 17 * (n : ℤ) - 5 - (e n : ℤ) ∧ 17 * (n : ℤ) - 5 - (e n : ℤ) ≤ 3) := by
  sorry

end OMA.S_oeis_a299405
