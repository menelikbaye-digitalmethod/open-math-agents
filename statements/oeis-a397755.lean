import Mathlib

/-!
# OEIS A397755: every sequence b_n(m) of A397774 reaches 0

Source: https://oeis.org/A397755
Credit: Sudharsan Rajendiran

A397755(n) is the number of steps for the sequence b_n(m) of A397774 to reach 0, or 0 if b_n(m) does
not terminate. The entry conjectures that all terms are positive, i.e. that b_n(m) reaches 0 for every
n >= 1 (verified for n <= 50000).

The sequence b_n(m) (A397774): b(1) = 2n - 1, b(2) = 2; for odd m >= 3, b(m) = b(m-1) + p where p is the
least prime not used before (in this row) such that b(m-1) + p is an odd composite; for even m >= 4,
b(m) = |b(m-1) - b(m-3)|. This is the reading of the worked example of A397774 (b(3) = 2 + 7 = 9,
b(4) = |9 - 1| = 8) and of the data; the comment of A397774 has the words odd and even interchanged.
The row terminates when a 0 appears (0 + p is never composite).

Conventions: `next L` computes the next term from the list L = [b(1), ..., b(m-1)] of earlier terms;
the primes used so far are recovered from the list as b(i) - b(i-1) for odd i >= 3. `b n m` is b_n(m)
for m >= 1 (index 0 is junk). If no admissible prime existed, sInf of the empty set would give p = 0;
such a step can only produce 0 if the previous term is already 0.
-/

namespace OMA.S_oeis_a397755

/-- The primes used so far: b(i) - b(i-1) for odd i >= 3 (list index i - 1, i.e. even list index >= 2). -/
def used (L : List ℕ) : List ℕ :=
  ((List.range L.length).filter (fun i => 2 ≤ i ∧ i % 2 = 0)).map (fun i => L.getD i 0 - L.getD (i - 1) 0)

/-- The next term b(m), m = L.length + 1, from the earlier terms L = [b(1), ..., b(m-1)]. -/
noncomputable def next (L : List ℕ) : ℕ :=
  if (L.length + 1) % 2 = 1 then
    L.getLastD 0 + sInf {p : ℕ | p.Prime ∧ p ∉ used L ∧ Odd (L.getLastD 0 + p) ∧
      1 < L.getLastD 0 + p ∧ ¬ (L.getLastD 0 + p).Prime}
  else
    Int.natAbs ((L.getD (L.length - 1) 0 : ℤ) - (L.getD (L.length - 3) 0 : ℤ))

/-- The first k + 2 terms of b_n. -/
noncomputable def terms (n : ℕ) : ℕ → List ℕ
  | 0 => [2 * n - 1, 2]
  | k + 1 => terms n k ++ [next (terms n k)]

/-- b_n(m) for m >= 1 (row n of A397774). -/
noncomputable def b (n m : ℕ) : ℕ := (terms n m).getD (m - 1) 0

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ b n m = 0 := by
  sorry

end OMA.S_oeis_a397755
