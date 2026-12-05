import Mathlib

/-!
# OEIS A327883: index-or-repeat sequence with used occurrences

Source: https://oeis.org/A327883
Credit: Sudharsan Rajendiran

`a(0) = a(1) = 0`; thereafter `a(n+1)` is the index of the earliest as yet unused occurrence of `a(n)`
if `a(n)` has occurred before; otherwise `a(n+1) = a(a(n) - 1)`. Once an occurrence of `a(n)` has been
used it cannot be used again.

The entry lists conjectured formulae, all stated here as one conjunction:
* `a(2^k - 2) = 0` and `a(3 * 2^k - 2) = 0`;
* `a(5 * 2^k - 2) = 1` and `a(7 * 2^k - 2) = 2`;
* `a(11 * 2^(2k) - 2) = a(9 * 2^(2k+1) - 2) = 3`;
* `a(11 * 2^(2k+1) - 2) = a(9 * 2^(2k) - 2) = 4`;
* `a(2k + 1) = A132666(k)` for `k ≥ 1`;
* `a(4k) = k - 1` for `k ≥ 1`;
* the first-level copy subsequence `a(k - 1) = a(4k + 2)` for `k ≥ 1` (also the comment of Carl J
  Love, `a(4m + 2) = a(m - 1)` for `m > 0`);
* the `m`-th level copy subsequence `a(k) = a(4^m (k + 2) - 2)` for `m ≥ 1`, `k ≥ 0`.
All ranges are `k ≥ 0` as in the entry, except that `a(2^k - 2) = 0` is stated for `k ≥ 1`, since
`2^0 - 2` is not a valid index.

Conventions:
* An occurrence of a value `v` before step `n` is an index `i < n` with `a(i) = v`; the state carries
  the list of terms `a(0), ..., a(n)` and the list of used occurrence indices. When `a(n)` has occurred
  before but all its earlier occurrences are used, we fall back to `a(a(n) - 1)` (this case does not
  arise in the first 200000 terms, where the definition reproduces the OEIS data).
* A132666 is defined inline: `b(1) = 1`, `b(n) = 2 b(n-1)` if the least positive integer not among
  `b(1), ..., b(n-1)` exceeds `b(n-1)`, else `b(n) = b(n-1) - 1`.
-/

namespace OMA.S_oeis_a327883

/-- One step: from the terms `L = [a(0), ..., a(n)]` and the used occurrence indices `U`, append
`a(n+1)`. -/
def step (s : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let L := s.1
  let U := s.2
  let n := L.length - 1
  let v := L.getD n 0
  match (List.range n).filter (fun i => L.getD i 0 = v ∧ i ∉ U) with
  | i :: _ => (L ++ [i], i :: U)
  | [] => (L ++ [L.getD (v - 1) 0], U)

/-- The state after `k` steps: terms `a(0), ..., a(k+1)` and used indices. -/
def state : ℕ → List ℕ × List ℕ
  | 0 => ([0, 0], [])
  | k + 1 => step (state k)

/-- A327883(n). -/
def a (n : ℕ) : ℕ := (state n).1.getD n 0

/-- The least positive integer not in the list `L`. -/
noncomputable def mex (L : List ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ m ∉ L}

/-- The terms `b(k+1), b(k), ..., b(1)` of A132666, newest first. -/
noncomputable def bl : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    let L := bl k
    (if L.headD 0 < mex L then 2 * L.headD 0 else L.headD 0 - 1) :: L

/-- A132666(n) for `n ≥ 1`. -/
noncomputable def b (n : ℕ) : ℕ := (bl (n - 1)).headD 0

theorem main :
    (∀ k : ℕ, 1 ≤ k → a (2 ^ k - 2) = 0) ∧
    (∀ k : ℕ, a (3 * 2 ^ k - 2) = 0) ∧
    (∀ k : ℕ, a (5 * 2 ^ k - 2) = 1) ∧
    (∀ k : ℕ, a (7 * 2 ^ k - 2) = 2) ∧
    (∀ k : ℕ, a (11 * 2 ^ (2 * k) - 2) = 3 ∧ a (9 * 2 ^ (2 * k + 1) - 2) = 3) ∧
    (∀ k : ℕ, a (11 * 2 ^ (2 * k + 1) - 2) = 4 ∧ a (9 * 2 ^ (2 * k) - 2) = 4) ∧
    (∀ k : ℕ, 1 ≤ k → a (2 * k + 1) = b k) ∧
    (∀ k : ℕ, 1 ≤ k → (a (4 * k) : ℤ) = k - 1) ∧
    (∀ k : ℕ, 1 ≤ k → a (k - 1) = a (4 * k + 2)) ∧
    (∀ m k : ℕ, 1 ≤ m → a k = a (4 ^ m * (k + 2) - 2)) := by
  sorry

end OMA.S_oeis_a327883
