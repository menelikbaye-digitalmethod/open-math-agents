import Mathlib

/-!
# A302338: a(n) = 3*n + 2^v(n), v the 2-adic valuation

Source: https://oeis.org/A302338
Related: https://oeis.org/A006667 (tripling steps in the 3x+1 problem),
https://oeis.org/A006370 (the Collatz map).

Conjecture (comment in the entry):
"If the 3x+1 (or Collatz) conjecture is true, then for any n > 0, A006667(n) is the least k
such that a^k(n) is a power of two (where a^k denotes the k-th iterate of the sequence)."

Formalization notes.
* `a n = 3 * n + 2 ^ padicValNat 2 n`, offset 1 as in the entry (the data starts at n = 1:
  4, 8, 10, 16, 16, 20, ...).
* `collatz` is A006370: n/2 for even n, 3n+1 for odd n.
* A006667(n) is "the number of tripling steps to reach 1 from n in the 3x+1 problem, or -1 if 1
  is never reached". We take `t` to be the first time the trajectory of `n` under `collatz`
  equals 1 and count the indices `i < t` at which the iterate is odd (each such step is a
  tripling step). If 1 is never reached the value is -1, so the function is integer valued.
* The Collatz conjecture is the hypothesis that every positive integer reaches 1.
* "Power of two" means equal to 2^e for some natural number e (so 1 = 2^0 counts).
-/

namespace OMA.S_oeis_a302338

/-- A302338: `a(n) = 3*n + 2^v(n)`. -/
def a (n : ℕ) : ℕ := 3 * n + 2 ^ padicValNat 2 n

/-- The Collatz map A006370. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Number of odd values among the first `t` iterates `collatz^[i] n`, `i < t`. -/
def tripCount (n t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun i => collatz^[i] n % 2 = 1)).card

open Classical in
/-- A006667: number of tripling steps to reach 1 from `n`, or -1 if 1 is never reached. -/
noncomputable def A006667 (n : ℕ) : ℤ :=
  if h : ∃ t, collatz^[t] n = 1 then (tripCount n (Nat.find h) : ℤ) else -1

/-- If the Collatz conjecture holds, then for every `n > 0`, A006667(n) is the least `k` such
that the `k`-th iterate of `a` at `n` is a power of two. -/
theorem main :
    (∀ n : ℕ, 0 < n → ∃ t : ℕ, collatz^[t] n = 1) →
      ∀ n : ℕ, 0 < n →
        ∃ k : ℕ, A006667 n = (k : ℤ) ∧ IsLeast {j : ℕ | ∃ e : ℕ, a^[j] n = 2 ^ e} k := by
  sorry

end OMA.S_oeis_a302338
