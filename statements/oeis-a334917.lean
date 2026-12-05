import Mathlib

/-!
# OEIS A334917: Indices in A334916 where records occur

Source: https://oeis.org/A334917
Credit: Sudharsan Rajendiran

A334916(n) is the smallest number k > 1 whose base-n digits d_1, ..., d_m (most significant
first) satisfy k = (...((d_1) d_1 + d_2) d_2 + ... + d_m) d_m, i.e. folding s -> (s + d) * d
over the digits starting from s = 0 gives back k; or 0 if no such number exists.
A334917 lists the indices n where A334916 sets a record: 4, 5, 6, 7, 8, 10, 18, 24, 32, 43, 73.

The entry states (2020): if the conjecture that A334916(n) > 0 for all n > 3 is true, then the
next term is a(12) = 107. We state exactly this implication.

Conventions: offset 1, so a(n) = Nat.nth isRecord (n - 1). Index n is a record when
A334916(n) > 0 and A334916(m) < A334916(n) for all m < n (OEIS starts the records at the first
nonzero value, a(1) = 4). Base 1 is excluded by definition (A334916(1) = 0 in OEIS; with the
Mathlib convention Nat.digits 1 k = k ones every k would qualify), and A334916(0) = 0.
-/

namespace OMA.S_oeis_a334917

/-- Fold s -> (s + d) * d over the base-b digits of k, most significant digit first. -/
def digitEval (b k : ℕ) : ℕ :=
  (Nat.digits b k).reverse.foldl (fun s d => (s + d) * d) 0

open Classical in
/-- A334916(n): the smallest k > 1 with digitEval n k = k, or 0 if none exists (and 0 for n < 2). -/
noncomputable def A334916 (n : ℕ) : ℕ :=
  if h : 2 ≤ n ∧ ∃ k, 1 < k ∧ digitEval n k = k then Nat.find h.2 else 0

/-- n is a record index of A334916. -/
def IsRecord (n : ℕ) : Prop :=
  0 < A334916 n ∧ ∀ m < n, A334916 m < A334916 n

/-- A334917(n), offset 1: the n-th record index of A334916. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth IsRecord (n - 1)

theorem main : (∀ n : ℕ, 3 < n → 0 < A334916 n) → a 12 = 107 := by
  sorry

end OMA.S_oeis_a334917
