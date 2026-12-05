import Mathlib

/-!
# OEIS A357573: largest even k with h(-k) = 2n

Source: https://oeis.org/A357573
Credit: Sudharsan Rajendiran

A357573(n) is the largest even `k` such that `h(-k) = 2n`, where `h(D)` is the class number of the
quadratic field with discriminant `D`, or `0` if no such `k` exists: `232, 1012, 1588, 3448, ...`.
The entry states two conjectures:
1. if A038552(2n) = 3 (mod 4) and a(n) > 0, then a(n) < A038552(2n), where A038552(m) is the
   largest squarefree `k` such that `Q(sqrt(-k))` has class number `m`;
2. (Ralf Stephan, May 2026) every term is congruent to `4` or `16` modulo `24`.

Formalization conventions.
* `h(-k)` refers to the fundamental discriminant `-k` (the discriminant of a quadratic field, as in
  the example, which lists `k = 15, 20, 24, 35, 40, 51, 52, 88, ...` for `h = 2`): `-k` is a
  fundamental discriminant when `k = 3 (mod 4)` is squarefree, or `k = 4m` with `m` squarefree and
  `m = 1, 2 (mod 4)`.
* For a negative fundamental discriminant `D`, the class number of the field is the number of
  reduced primitive positive definite binary quadratic forms `(a, b, c)` with `b^2 - 4ac = D`, i.e.
  `|b| <= a <= c`, with `b >= 0` when `|b| = a` or `a = c`, and `gcd(a, b, c) = 1`. We use this count
  `h k` for `D = -k`.
* The field `Q(sqrt(-k))`, `k` squarefree, has discriminant `-k` if `k = 3 (mod 4)` and `-4k`
  otherwise.
* Largest is `sSup` in `ℕ` (`0` for the empty set, matching the convention of the entry).
* We checked that these definitions give a(1..5) = `232, 1012, 1588, 3448, 5272` and A038552(1..5)
  = `163, 427, 907, 1555, 2683` (searching `k < 120000` resp. `k < 30000`).
-/

namespace OMA.S_oeis_a357573

/-- `-k` is a fundamental discriminant. -/
def IsFundNeg (k : ℕ) : Prop :=
  (k % 4 = 3 ∧ Squarefree k) ∨ (k % 4 = 0 ∧ Squarefree (k / 4) ∧ (k / 4 % 4 = 1 ∨ k / 4 % 4 = 2))

open Classical in
/-- The number of reduced primitive positive definite binary quadratic forms of discriminant `-k`
(the class number `h(-k)` when `-k` is a fundamental discriminant). -/
noncomputable def h (k : ℕ) : ℕ :=
  ((Finset.Icc (1 : ℤ) k ×ˢ Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (1 : ℤ) k).filter
    (fun t : ℤ × ℤ × ℤ =>
      t.2.1 ^ 2 - 4 * t.1 * t.2.2 = -(k : ℤ) ∧ |t.2.1| ≤ t.1 ∧ t.1 ≤ t.2.2 ∧
        ((|t.2.1| = t.1 ∨ t.1 = t.2.2) → 0 ≤ t.2.1) ∧
        Int.gcd (Int.gcd t.1 t.2.1 : ℤ) t.2.2 = 1)).card

/-- A357573(n): the largest even `k` with `-k` fundamental and `h(-k) = 2n` (`0` if none). -/
noncomputable def a (n : ℕ) : ℕ := sSup {k : ℕ | Even k ∧ IsFundNeg k ∧ h k = 2 * n}

/-- The absolute discriminant of `Q(sqrt(-k))` for squarefree `k`. -/
def disc (k : ℕ) : ℕ := if k % 4 = 3 then k else 4 * k

/-- A038552(m): the largest squarefree `k` such that `Q(sqrt(-k))` has class number `m`. -/
noncomputable def A038552 (m : ℕ) : ℕ := sSup {k : ℕ | 1 ≤ k ∧ Squarefree k ∧ h (disc k) = m}

theorem main :
    (∀ n : ℕ, 1 ≤ n → A038552 (2 * n) % 4 = 3 → 0 < a n → a n < A038552 (2 * n)) ∧
    (∀ n : ℕ, 1 ≤ n → a n % 24 = 4 ∨ a n % 24 = 16) := by
  sorry

end OMA.S_oeis_a357573
