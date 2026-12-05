import Mathlib

/-!
# OEIS A186752: word length of the reversal in S_n with generators (1,2), left and right rotations

Source: https://oeis.org/A186752
Credit: Sudharsan Rajendiran

A186752(n) is the length of a minimum representation of the reversal permutation `[n, n-1, ..., 1]`
as a product of the transposition `(1,2)` and the left and right rotations of `(1,2,...,n)`.
A186783(n) is the diameter of `S_n` for the same generators (the largest such minimum length over
all permutations). Dmitry Kamenetsky (June 2025) conjectures that `a(n) = A186783(n) - 2` for
`n ≥ 4` (verified for `n ≤ 13`).

Conventions: we write `n = m + 2` and work in `Equiv.Perm (Fin (m + 2))`; the generators are
`Equiv.swap 0 1`, `finRotate (m + 2)` and its inverse. Since the generating set is closed under
inverses and the reversal `Fin.revPerm` is an involution, the word length does not depend on
whether words act on positions or on values, or on the order of composition. The word length of
`g` is the least `k` such that `g` is the product of a list of `k` generators (`sInf`; every
permutation is such a product). The conjecture for `n ≥ 4` is stated for `m ≥ 2` in the form
`a + 2 = diameter`.
-/

namespace OMA.S_oeis_a186752

/-- The generators: the transposition of the first two points and the two rotations. -/
def gens (m : ℕ) : List (Equiv.Perm (Fin (m + 2))) :=
  [Equiv.swap 0 1, finRotate (m + 2), (finRotate (m + 2))⁻¹]

/-- Word length of `g` with respect to `gens m`. -/
noncomputable def len (m : ℕ) (g : Equiv.Perm (Fin (m + 2))) : ℕ :=
  sInf {k | ∃ w : List (Equiv.Perm (Fin (m + 2))), w.length = k ∧ (∀ x ∈ w, x ∈ gens m) ∧
    w.prod = g}

/-- A186752(m + 2): the word length of the reversal permutation. -/
noncomputable def a (m : ℕ) : ℕ := len m Fin.revPerm

/-- A186783(m + 2): the diameter of the Cayley graph, the largest word length. -/
noncomputable def diam (m : ℕ) : ℕ := Finset.univ.sup (len m)

theorem main : ∀ m : ℕ, 2 ≤ m → a m + 2 = diam m := by
  sorry

end OMA.S_oeis_a186752
