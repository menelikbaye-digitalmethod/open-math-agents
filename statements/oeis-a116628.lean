import Mathlib

/-!
# OEIS A116628: positions where A116624 is a power of 2

Source: https://oeis.org/A116628
Credit: Sudharsan Rajendiran

A116624 is defined by `b(1) = 1` and, for `n > 1`, `b(n)` is the least positive integer not
appearing earlier such that `{b(k) | 1 ≤ k ≤ n}` and `{b(k) XOR b(k-1) | 2 ≤ k ≤ n}` are disjoint
sets of distinct numbers. A116628(n) is the `n`-th position `m ≥ 1` at which `b(m)` is a power of 2.
Conjecture (comment on A116628, checked up to `n = 16`): all the powers of 2 occur in A116624 and
they occur in ascending order, in which case `A116624(a(n)) = 2^(n-1)`. We state both: every power
of 2 occurs in A116624, and `b(a(n)) = 2^(n-1)` for all `n ≥ 1`.

Conventions: `pre n` is the list `[b(1), ..., b(n+1)]`; `xors L` lists the XORs of adjacent
entries of `L`. The candidate `i` with `x = i XOR (last term)` must avoid all previous terms and
all previous XORs, both for `i` and for `x`, and `x ≠ i`. `b 0 = 0` is a junk value (offset 1);
`a (n+1)` is `Nat.nth P n` for `P m := 1 ≤ m ∧ ∃ k, b m = 2 ^ k`.
-/

namespace OMA.S_oeis_a116628

/-- XORs of adjacent entries of a list. -/
def xors (L : List ℕ) : List ℕ :=
  (L.zip L.tail).map (fun p => p.1 ^^^ p.2)

/-- The next term of A116624 after the prefix `L`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {i : ℕ | 0 < i ∧ i ∉ L ∧ i ∉ xors L ∧ (i ^^^ L.getLastD 0) ∉ L ∧
    (i ^^^ L.getLastD 0) ∉ xors L ∧ (i ^^^ L.getLastD 0) ≠ i}

/-- `pre n = [b(1), ..., b(n+1)]`, the first `n+1` terms of A116624. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => pre n ++ [next (pre n)]

/-- A116624(n) for `n ≥ 1` (junk value `0` at `n = 0`). -/
noncomputable def b (n : ℕ) : ℕ :=
  if n = 0 then 0 else (pre (n - 1)).getLastD 0

/-- A116628(n) for `n ≥ 1`: the `n`-th position `m ≥ 1` with `b m` a power of 2. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (fun m => 1 ≤ m ∧ ∃ k : ℕ, b m = 2 ^ k) (n - 1)

theorem main :
    (∀ k : ℕ, ∃ m : ℕ, 1 ≤ m ∧ b m = 2 ^ k) ∧
      (∀ n : ℕ, 1 ≤ n → b (a n) = 2 ^ (n - 1)) := by
  sorry

end OMA.S_oeis_a116628
