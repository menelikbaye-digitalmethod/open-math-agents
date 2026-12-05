import Mathlib

/-!
# A381888: Triangle read by rows: T(n, k) = (n + 1) * Sum_{j=k..n} binomial(n, j) * Eulerian1(j, j - k).

Source: https://oeis.org/A381888
Credit: @timlantin (AI-assisted: drafted with Claude Code)

## Problem statement

The OEIS entry A381888 (Peter Luschny, Mar 11 2025; offset 0) defines, for `0 ≤ k ≤ n`,
`T(n, k) = (n + 1) * Sum_{j=k..n} binomial(n, j) * Eulerian1(j, j - k)`,
where `Eulerian1` are the Eulerian numbers of A173018 (`Eulerian1(j, m)` is the number of
permutations of `{1, …, j}` with exactly `m` descents; `Eulerian1(0, 0) = 1`).

Its comment reads:

> Consider A381706, the number of permutations of k chosen numbers in [n] with i-1 descents,
> as a sequence of squares of size 1x1, 2x2, 3x3, ..., as displayed in the example section of
> A381706. Conjecture: T(n, k) is the sum of column k+1 of the (n+1)th square; in other words:
> T(n, k) = Sum_{j=0..n} b(n+1, j+1, k+1).

A381706 (Timothy Y. Chow, Mar 04 2025; `n ≥ 1`, `1 ≤ k ≤ n`, `1 ≤ i ≤ n`) defines `b(n, k, i)`
as the number of permutations `w = (w_1, …, w_k)` of `k` chosen numbers in `{1, …, n}` with
`i - 1` descents, where (quoting the entry) "the number of descents is defined to be the number
of descents in the permutation of the chosen numbers, plus the number of non-chosen numbers
greater than the first chosen number". This is also what the Maple and SageMath programs in
A381706 compute.

## Conventions

* The ground set `{1, …, n}` is modelled by `Fin n` (i.e. `{0, …, n - 1}`), which is
  order-isomorphic to it; only the order matters for every notion involved.
* A permutation of `k` chosen numbers is a duplicate-free list of length `k` over `Fin n`.
* A permutation `σ` of `Fin j` is read in one-line notation `List.ofFn σ = [σ 0, …, σ (j-1)]`.
* The statement is the conjecture for exactly the range of the triangle, `0 ≤ k ≤ n`.
-/

namespace OMA.S_oeis_a381888

/-- The number of descents of a word `w_1 w_2 … w_k`: the number of positions `t` with
`w_t > w_{t+1}`. -/
def wordDes {m : ℕ} : List (Fin m) → ℕ
  | a :: b :: l => (if b < a then 1 else 0) + wordDes (b :: l)
  | _ => 0

/-- The A381706 "number of descents" of a permutation `w` of chosen numbers in `Fin m`:
the number of descents of the word `w`, plus the number of non-chosen numbers that are greater
than the first chosen number. (The value on the empty word is irrelevant: `k ≥ 1` in A381706.) -/
def chowDes {m : ℕ} (w : List (Fin m)) : ℕ :=
  match w with
  | [] => 0
  | a :: _ => wordDes w + (Finset.univ.filter (fun x : Fin m => x ∉ w ∧ a < x)).card

/-- A381706: `b(n, k, i)` is the number of permutations of `k` chosen numbers in `{1, …, n}`
with `i - 1` descents (in the sense of `chowDes`). -/
noncomputable def b (n k i : ℕ) : ℕ :=
  Nat.card {w : List (Fin n) // w.Nodup ∧ w.length = k ∧ chowDes w + 1 = i}

/-- A173018: `Eulerian1(j, m)` is the number of permutations of `{1, …, j}` with exactly `m`
descents. -/
noncomputable def eulerian1 (j m : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin j) // wordDes (List.ofFn σ) = m}

/-- A381888: `T(n, k) = (n + 1) * Sum_{j=k..n} binomial(n, j) * Eulerian1(j, j - k)`. -/
noncomputable def T (n k : ℕ) : ℕ :=
  (n + 1) * ∑ j ∈ Finset.Icc k n, n.choose j * eulerian1 j (j - k)

/-- Conjecture in A381888: `T(n, k) = Sum_{j=0..n} b(n+1, j+1, k+1)` for `0 ≤ k ≤ n`. -/
theorem main : ∀ n k : ℕ, k ≤ n →
    T n k = ∑ j ∈ Finset.range (n + 1), b (n + 1) (j + 1) (k + 1) := by
  sorry

end OMA.S_oeis_a381888
