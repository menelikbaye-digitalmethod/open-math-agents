import Mathlib

/-!
# OEIS A365474: longest totient-nondecreasing subsequence of 1..10^n

Source: https://oeis.org/A365474
Credit: Sudharsan Rajendiran

A365474(n) (offset 0) is `A365339(10^n)`, where A365339(m) is the length of the longest
subsequence of `1, ..., m` on which the Euler totient function is nondecreasing.
Data: 1, 7, 34, 193, 1276, 9656, 78562, 664643, 5761519, 50847598.
Pollack, Pomerance and Treviño conjecture that `A365339(m) = π(m) + 64` for `m ≥ 31957`, which
implies the conjecture recorded in this entry (Chai Wah Wu, Sep 2023):
`A365474(n) = π(10^n) + 64` for `n ≥ 5`, with `π` the prime counting function (A006880).

Formalization conventions: a subsequence of `1, ..., m` is a subset `S` of `Finset.Icc 1 m` (its
elements taken in increasing order), and `φ` is nondecreasing on it when
`MonotoneOn Nat.totient S`; `L m` is the largest cardinality of such a subset (the set of
cardinalities is finite and contains `0`, so `sSup` is its maximum).
-/

namespace OMA.S_oeis_a365474

/-- A365339(m): the length of the longest subsequence of `1, ..., m` on which `φ` is
nondecreasing. -/
noncomputable def L (m : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 m ∧ MonotoneOn Nat.totient (S : Set ℕ) ∧
    S.card = c}

/-- A365474(n) = A365339(10^n). -/
noncomputable def a (n : ℕ) : ℕ := L (10 ^ n)

theorem main : ∀ n : ℕ, 5 ≤ n → a n = Nat.primeCounting (10 ^ n) + 64 := by
  sorry

end OMA.S_oeis_a365474
