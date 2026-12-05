import Mathlib

/-!
# A130145: Number of nonisomorphic orthogonal arrays OA(8n+4,4,2,2)

Source: https://oeis.org/A130145
-- Credit: @julianibarz

Statement:
A130145(n) is the number of nonisomorphic orthogonal arrays OA(8*n+4,4,2,2)
(offset 1). Conjecture (Sean A. Irvine, Jul 14 2022): A130145 is the sequence of
partial sums of A115266, i.e. A130145(n) = A115266(0) + ... + A115266(n-1) for n >= 1.

Conventions:
- An OA(N,4,2,2) is an N x 4 array with entries in a 2-element symbol set (here Fin 2)
  of strength 2: for every two distinct columns i, j and every pair of symbols (a, b),
  the number of rows r with entry a in column i and entry b in column j is N/4
  (stated without division as 4 * count = N).
- Two arrays are isomorphic when one is obtained from the other by a permutation of
  the rows, a permutation of the columns, and a permutation of the symbols within each
  column (the standard notion, as in Stufken and Tang, arXiv:0708.1908).
  The number of nonisomorphic arrays is counted as the number of distinct isomorphism
  classes of such arrays.
- A115266 (offset 0) is, by its OEIS name, the row sums of the correlation triangle
  A115265 of b(n) = floor((n+3)/3), where that triangle is
  T(n,k) = sum_{j=0..n} [j <= k] [j <= n-k] b(k-j) b(n-k-j), 0 <= k <= n.
  Values: 1, 2, 4, 8, 13, 20, 31, 44, 61, 84, ...
- Partial sums are taken from index 0, matching the data:
  A130145(1) = 1 = A115266(0), A130145(2) = 3 = 1 + 2, and so on.
-/

namespace OMA.S_oeis_a130145

/-- An N x 4 two-level array is an orthogonal array of strength 2. -/
def IsOA (N : ℕ) (A : Fin N → Fin 4 → Fin 2) : Prop :=
  ∀ i j : Fin 4, i ≠ j → ∀ a b : Fin 2,
    4 * (Finset.univ.filter (fun r : Fin N => A r i = a ∧ A r j = b)).card = N

/-- B is obtained from A by permuting rows, columns, and symbols within each column. -/
def OAIso (N : ℕ) (A B : Fin N → Fin 4 → Fin 2) : Prop :=
  ∃ (π : Equiv.Perm (Fin N)) (σ : Equiv.Perm (Fin 4)) (τ : Fin 4 → Equiv.Perm (Fin 2)),
    ∀ r i, B r i = τ i (A (π r) (σ i))

/-- A130145(n): the number of isomorphism classes of OA(8n+4,4,2,2). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {S : Set (Fin (8 * n + 4) → Fin 4 → Fin 2) //
    ∃ A, IsOA (8 * n + 4) A ∧ S = {B | OAIso (8 * n + 4) A B}}

/-- b(n) = floor((n+3)/3). -/
def b (n : ℕ) : ℕ := (n + 3) / 3

/-- The correlation triangle A115265 of b. -/
def T (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), if j ≤ k ∧ j ≤ n - k then b (k - j) * b (n - k - j) else 0

/-- A115266(n): row sums of the correlation triangle of b. -/
def A115266 (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), T n k

theorem main : ∀ n : ℕ, 1 ≤ n → a n = ∑ k ∈ Finset.range n, A115266 k := by
  sorry

end OMA.S_oeis_a130145
