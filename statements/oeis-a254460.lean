import Mathlib

/-!
# A254460: a(n) is the number of predecessors of the all-ones state of the binary cellular automaton on the n X n grid graph with edges joining diagonal neighbors as well as vertical and horizontal neighbors, whose local rule is f(i,j) = sum of the state at vertex (i,j) and the states at all of its neighbors mod 2.

Source: https://oeis.org/A254460
Credit: @sobrien032

Definition (W. Edwin Clark, 2015; offset 1): On the `n × n` grid `Fin n × Fin n` (non-periodic
boundaries, corresponding to `{1, ..., n} × {1, ..., n}`), `gridGraph n` is the simple graph in
which two distinct vertices `(i, j)` and `(i', j')` are adjacent iff `|i - i'| ≤ 1` and
`|j - j'| ≤ 1` (horizontal, vertical, and diagonal neighbors, i.e., the king's graph). A state of
the binary cellular automaton is a function `s : Fin n × Fin n → ZMod 2`. One step of the local
rule sends `s` to `step n s`, where `(step n s) v` is `s v` plus the sum of `s w` over all
neighbors `w` of `v` in `gridGraph n` (mod 2). Then `a n` is the number of states `s` such that
`step n s` is the all-ones state `fun _ => 1`. The listed terms for `n ≥ 1` are
1, 8, 1, 1, 512, 1, 1, 32768, 1, 1, 2097152, ...

The entry notes that a corollary of Klaus Sutner's 1989 paper is that `a(n) > 0` for all `n`
(which also follows immediately from the conjectured formula below), and states the conjecture:
"Later we discovered the relationship to Sutner's paper. A corollary of that paper is that
a(n) > 0 for all n. An obvious conjecture is that a(n) = 1 for n mod 3 = 0 or 1 and if
n mod 3 = 2 then a(n) = 2^(2n-1)."

Quantifier and arithmetic conventions: Following offset 1 (`%O A254460 1,2`), the conjecture is
stated for all `n ≥ 1`. When `n % 3 = 2`, we have `n ≥ 2`, so `2 * n - 1` has no natural-number
subtraction underflow.
-/

namespace OMA.S_oeis_a254460

/-- The `n × n` grid graph with edges joining vertical, horizontal, and diagonal neighbors. -/
def gridGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) where
  Adj u v := u ≠ v ∧ |(u.1.val : ℤ) - (v.1.val : ℤ)| ≤ 1 ∧ |(u.2.val : ℤ) - (v.2.val : ℤ)| ≤ 1
  symm := ⟨fun u v ⟨hne, h1, h2⟩ =>
    ⟨hne.symm, abs_sub_comm (u.1.val : ℤ) (v.1.val : ℤ) ▸ h1,
      abs_sub_comm (u.2.val : ℤ) (v.2.val : ℤ) ▸ h2⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

open Classical in
/-- One step of the binary cellular automaton on `gridGraph n`: the new state at vertex `v` is the
sum modulo 2 of the state at `v` and the states at all of its neighbors in `gridGraph n`. -/
noncomputable def step (n : ℕ) (s : Fin n × Fin n → ZMod 2) : Fin n × Fin n → ZMod 2 :=
  fun v => s v + ∑ w ∈ (gridGraph n).neighborFinset v, s w

open Classical in
/-- A254460(n): the number of predecessors of the all-ones state under `step n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin n × Fin n → ZMod 2 => step n s = fun _ => 1).card

/-- The conjecture: for every `n ≥ 1`, `a(n) = 1` if `n mod 3 = 0` or `1`, and
`a(n) = 2^(2n - 1)` if `n mod 3 = 2`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ((n % 3 = 0 ∨ n % 3 = 1) → a n = 1) ∧
      (n % 3 = 2 → a n = 2 ^ (2 * n - 1)) := by
  sorry

end OMA.S_oeis_a254460
