import Mathlib

/-!
# New explicit solution to the N-Queens Problem (the Width Theorem)

Source: https://arxiv.org/abs/1805.07329, Section 1, The Width Theorem
(Dmitrii Mikhailovskii)
Credit: @marcusbuffett

The paper's headline result: using arithmetic in the ring of integers modulo N + 1,
for every N > 3 there is a solution of the N-Queens problem that is a Queen function
of width at most 3.

* An arrangement is a map `A` from rows `1..N` to columns `1..N`; by Statement 1.2 it
  is a solution when it is injective on `1..N` and `|i - j| ≠ |A i - A j|` for all
  `1 ≤ i < j ≤ N`.
* Definition 1.3: `A` is linear on `S ⊆ [1, N]` when there are integers `a ∈ [1, N]`
  and `b ∈ [0, N]` with `A i = (a i + b) mod (N + 1)` for every `i ∈ S`.
* Definitions 1.4 and 1.5: a Queen function of width `m` is defined on a partition of
  `[1, N]` into `m` consecutive segments, and on each segment it is linear on the odd
  numbers and linear on the even numbers of that segment. The segments are encoded by
  cut points `1 = c 0 < c 1 < ... < c m = N + 1`; segment `t` is `[c t, c (t + 1))`.

The open conjecture at the end of the paper (fundamental solutions of width at most 4
for Q-irreducible N) depends on further notions; this file states the proved theorem
that the abstract announces.
-/

namespace OMA.S_arxiv_1805_07329

/-- Statement 1.2: `A` places one queen in each row `1..N`, in columns `1..N`, with no
two queens in a common column or diagonal. -/
def IsSolution (N : ℕ) (A : ℕ → ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ N → 1 ≤ A i ∧ A i ≤ N) ∧
  ∀ i j, 1 ≤ i → i < j → j ≤ N → A i ≠ A j ∧ ((j : ℤ) - i) ≠ |(A i : ℤ) - A j|

/-- Definition 1.3: `A` is linear on `S` modulo `N + 1`. -/
def IsLinearOn (N : ℕ) (A : ℕ → ℕ) (S : Set ℕ) : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ a ≤ N ∧ b ≤ N ∧ ∀ i ∈ S, A i = (a * i + b) % (N + 1)

/-- Definitions 1.4 and 1.5: `A` is a Queen function of width at most `k` on `[1, N]`. -/
def IsQueenFunctionOfWidthLE (N k : ℕ) (A : ℕ → ℕ) : Prop :=
  ∃ m ≤ k, ∃ c : ℕ → ℕ, c 0 = 1 ∧ c m = N + 1 ∧ (∀ t < m, c t < c (t + 1)) ∧
    ∀ t < m, IsLinearOn N A {i | c t ≤ i ∧ i < c (t + 1) ∧ Odd i} ∧
      IsLinearOn N A {i | c t ≤ i ∧ i < c (t + 1) ∧ Even i}

/-- The Width Theorem: for every `N > 3` the N-Queens problem has a solution that is a
Queen function of width at most 3. -/
theorem main : ∀ N : ℕ, 3 < N → ∃ A : ℕ → ℕ, IsSolution N A ∧ IsQueenFunctionOfWidthLE N 3 A := by
  sorry

end OMA.S_arxiv_1805_07329
