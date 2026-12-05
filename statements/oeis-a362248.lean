import Mathlib

/-!
# OEIS A362248: number of locations that can reach location n-1 by jumps of size a(i)

Source: https://oeis.org/A362248
Credit: Sudharsan Rajendiran

A362248: a(n) is the number of locations 1..n-1 which can reach i = n-1, where jumps from location
i to i +- a(i) are permitted (within 1..n-1); a(1) = 1. Location n-1 itself is counted.
The entry conjectures that a(n) is also the largest number such that starting point i = n can reach
every previous location (with a(1) = 1 and the same rule for jumps). We state this for `n ≥ 2`
(for `n = 1` there are no previous locations): replacing the value at `n` by `x`, with jumps now
allowed within `1..n`, every location `1..n-1` is reachable from `n` exactly when `x` is in a set
whose greatest element is `a(n)`.

Conventions: `Reach b N i j` means `j` is reachable from `i` by zero or more jumps `x -> x + b x`
or `x -> x - b x`, each landing in `1..N`. Since `a(n)` depends only on `a(1), ..., a(n-1)`, the
sequence is characterized by `IsA362248` (offset 1; the value at `0` is irrelevant since location
`0` is never visited), and the theorem quantifies over every such `a`.
-/

namespace OMA.S_oeis_a362248

/-- `j` is reachable from `i` by jumps `x -> x ± b x` staying within `1..N`. -/
def Reach (b : ℕ → ℕ) (N i j : ℕ) : Prop :=
  Relation.ReflTransGen (fun x y => 1 ≤ y ∧ y ≤ N ∧ (y = x + b x ∨ y + b x = x)) i j

open Classical in
/-- `a` agrees with A362248 at every `n ≥ 1`: `a 1 = 1`, and for `n ≥ 2`, `a n` is the number of
locations `i` in `1..n-1` from which `n-1` is reachable with jumps within `1..n-1`. -/
def IsA362248 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n, 2 ≤ n →
    a n = ((Finset.Icc 1 (n - 1)).filter fun i => Reach a (n - 1) i (n - 1)).card

theorem main : ∀ a : ℕ → ℕ, IsA362248 a → ∀ n, 2 ≤ n →
    IsGreatest {x : ℕ | ∀ j ∈ Finset.Icc 1 (n - 1), Reach (Function.update a n x) n n j} (a n) := by
  sorry

end OMA.S_oeis_a362248
