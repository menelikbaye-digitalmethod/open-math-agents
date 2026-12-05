import Mathlib

/-!
# OEIS A047873: a lower bound for Honaker's triangle problem

Source: https://oeis.org/A047873
Credit: Sudharsan Rajendiran

Honaker's triangle problem (A047837): form a triangle whose rows have lengths 1, 2, ..., n (base of
length n), with all entries different positive integers and all row sums equal; A047837(n) is the
minimal possible row sum. A047873(n) = max_{r=1..n-1} ceiling(t(t(n) - t(r-1))/(n - r + 1)), where
t(k) = k(k+1)/2, is a lower bound for it, and the entry conjectures that it is the exact value.
We state: for every n ≥ 2, A047837(n) = A047873(n).

Conventions: the formula of A047873 uses a maximum over r = 1..n-1, which is empty for n = 1, so we
state the conjecture for n ≥ 2. Row i (0 ≤ i < n) has length i + 1 and its entries are f (i, j) for
j ≤ i; all entries distinct means f is injective on these positions. The ceiling of A/B is written
(A + B - 1)/B in ℕ.
-/

namespace OMA.S_oeis_a047873

/-- Triangular numbers t(k) = k(k+1)/2. -/
def t (k : ℕ) : ℕ := k * (k + 1) / 2

/-- The positions of a triangle with base n: row i < n has positions j ≤ i. -/
def cells (n : ℕ) : Set (ℕ × ℕ) := {q | q.2 ≤ q.1 ∧ q.1 < n}

/-- A triangle with base n, all entries distinct positive integers, every row summing to s. -/
def IsHonaker (n s : ℕ) : Prop :=
  ∃ f : ℕ × ℕ → ℕ, Set.InjOn f (cells n) ∧ (∀ q ∈ cells n, 0 < f q) ∧
    ∀ i < n, ∑ j ∈ Finset.range (i + 1), f (i, j) = s

/-- A047837(n): the minimal common row sum. -/
noncomputable def honaker (n : ℕ) : ℕ := sInf {s | IsHonaker n s}

/-- A047873(n) = max_{r=1..n-1} ceiling(t(t(n) - t(r-1))/(n - r + 1)). -/
def lb (n : ℕ) : ℕ :=
  (Finset.Icc 1 (n - 1)).sup fun r => (t (t n - t (r - 1)) + (n - r)) / (n - r + 1)

theorem main : ∀ n : ℕ, 2 ≤ n → honaker n = lb n := by
  sorry

end OMA.S_oeis_a047873
