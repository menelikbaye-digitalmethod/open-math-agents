import Mathlib

/-!
# OEIS A372607: ludic analog of the Fortunate-number product sequence

Source: https://oeis.org/A372607
Credit: Sudharsan Rajendiran

A372607: let `a(1) = 2`, `f(n) = a(1) * a(2) * ... * a(n-1)`, and `a(n) = nextludic(f(n) + 1) - f(n)`
for `n ≥ 2`, where `nextludic(x)` is the smallest ludic number `> x`. The entry conjectures that
every element is a ludic number (analog of Buss' conjecture, A067836).

Conventions: ludic numbers (A003309) are `1` together with the numbers obtained by the sieve:
start with the list `2, 3, 4, ...`; repeatedly take its first element `k` as the next ludic number
and delete every `k`-th element of the current list counted from that first element (positions
`0, k, 2k, ...`, so `k` itself is deleted). Since a deletion only depends on the elements before
it, a number `x ≥ 2` is ludic iff it is one of the heads produced by running the sieve on the
finite list `[2, ..., x]`; this is how `IsLudic` is defined (`sieveHeads` with fuel equal to the
list length, each step removing at least the head).
-/

namespace OMA.S_oeis_a372607

/-- Delete the elements of `l` whose position (counted from `i`) is divisible by `k`. -/
def dropEvery (k : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | i, x :: xs => if i % k = 0 then dropEvery k (i + 1) xs else x :: dropEvery k (i + 1) xs

/-- The successive heads produced by the ludic sieve on a list (with fuel). -/
def sieveHeads : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, k :: rest => k :: sieveHeads f (dropEvery k 0 (k :: rest))

/-- A003309 membership: `x` is a ludic number. -/
def IsLudic (x : ℕ) : Prop :=
  x = 1 ∨ (2 ≤ x ∧ x ∈ sieveHeads x (List.range' 2 (x - 1)))

/-- The smallest ludic number `> x`. -/
noncomputable def nextLudic (x : ℕ) : ℕ := sInf {y : ℕ | x < y ∧ IsLudic y}

/-- A372607, with `seq k = a(k+1)` (0-based internally) defined by strong recursion. -/
noncomputable def seq : ℕ → ℕ
  | 0 => 2
  | k + 1 =>
    let f := ∏ i : Fin (k + 1), seq i
    nextLudic (f + 1) - f

/-- A372607(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := seq (n - 1)

theorem main : ∀ n : ℕ, 1 ≤ n → IsLudic (a n) := by
  sorry

end OMA.S_oeis_a372607
