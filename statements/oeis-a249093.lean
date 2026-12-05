import Mathlib

/-!
# OEIS A249093: self-iterations of the Kolakoski sequence

Source: https://oeis.org/A249093
Credit: @max-otc

Claim (conjecture): for every k there is a position n ≥ 2 whose self-iteration length a(n) equals A054352(k), where a(n) = max { k | A000002(n+i-1) = A000002(i), 0 < i ≤ k }.
Conventions: A000002 is 1-indexed. A249093 has offset 2, so n ranges over n ≥ 2. A054352 has offset 0.
A054352 is defined here by the recurrence b(0)=1, b(k+1) = 1 + (sum of the first b(k) terms of A000002). This was checked by hand against the first six listed terms (1,2,4,7,11,18), and the 7th (28) was only checked against the recurrence, not against the OEIS data.
Not stated here: nothing is omitted.
-/

namespace OMA.S_oeis_a249093

/-- One generation step: state is (list, run index i); append run i of value 1 if i is even, else 2. -/
def kStep (s : List ℕ × ℕ) : List ℕ × ℕ :=
  (s.1 ++ List.replicate (s.1.getD s.2 0) (if s.2 % 2 = 0 then 1 else 2), s.2 + 1)

/-- Kolakoski sequence A000002, 1-indexed. -/
def kol (n : ℕ) : ℕ :=
  ((kStep^[n] ([1, 2, 2], 2)).1).getD (n - 1) 0

/-- Sum of the first m terms of A000002. -/
def kSum (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, kol (i + 1)

/-- A054352 (offset 0): b 0 = 1, b (k+1) = 1 + sum of the first b k terms of A000002. -/
def b : ℕ → ℕ
  | 0 => 1
  | k + 1 => 1 + kSum (b k)

/-- A249093: length of the self-iteration starting at position n. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ i, 0 < i → i ≤ k → kol (n + i - 1) = kol i}

theorem main : ∀ k : ℕ, ∃ n : ℕ, 2 ≤ n ∧ a n = b k := by
  sorry

end OMA.S_oeis_a249093
