import Mathlib

/-!
# A283798: Triangle T(n,k) read by rows: the number of symmetric q-circulant n X n {0,1}-matrices where each column sum, each row sum and the trace equal k.

Source: https://oeis.org/A283798 (R. J. Mathar, Mar 16 2017; OEIS Foundation, CC BY-SA 4.0).
Credit: @timlantin

Formula line of the entry: "Conjecture: T(n,k) = binomial(n,k) for odd n."

Reading. An n X n matrix is q-circulant when every row is the preceding row
shifted q columns to the right, cyclically (and the first row is the last row
shifted in the same way). Equivalently M[i][j] = r[(j - q*i) mod n] where r is
the first row. T(n,k) counts the distinct {0,1}-matrices that are q-circulant
for at least one q, are symmetric, and have every row sum, every column sum and
the trace equal to k. This reading reproduces the data of the entry (rows
n = 1..12 checked by exhaustive search, even rows such as 1,0,4,0,1 included).
The triangle has columns 0 <= k <= n.
-/

namespace OMA.S_oeis_a283798

/-- A {0,1}-matrix of order n. -/
abbrev Mat (n : ℕ) := Fin n → Fin n → Bool

/-- Row i+1 is row i shifted q columns to the right, indices taken mod n. -/
def IsQCirculant (n q : ℕ) (M : Mat n) : Prop :=
  ∀ i j i' j' : Fin n, i'.val = (i.val + 1) % n → j'.val = (j.val + q) % n →
    M i' j' = M i j

/-- Symmetric q-circulant matrices (for some q) whose row sums, column sums
and trace all equal k. -/
def good (n k : ℕ) : Set (Mat n) :=
  {M | (∃ q : ℕ, IsQCirculant n q M) ∧
    (∀ i j, M i j = M j i) ∧
    (∀ i, (Finset.univ.filter fun j => M i j = true).card = k) ∧
    (∀ j, (Finset.univ.filter fun i => M i j = true).card = k) ∧
    (Finset.univ.filter fun i => M i i = true).card = k}

/-- T(n,k) of A283798. -/
noncomputable def T (n k : ℕ) : ℕ := (good n k).ncard

theorem main : ∀ n k : ℕ, Odd n → k ≤ n → T n k = Nat.choose n k := by
  sorry

end OMA.S_oeis_a283798
