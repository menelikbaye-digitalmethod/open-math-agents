import Mathlib

/-!
# Signatures of latin squares: what about the extremal cases?

A cut of a latin square of order `n` is a choice of `n` cells, no two in the same row or column; its rank is the
number of distinct symbols in those cells, and the signature of the square counts the cuts of each rank
`1, …, n`. The question asks how much the signature tells about a latin square, and quotes computed
signatures. Formalized here: the signatures it gives for the addition tables of `ℤ/4`, the Klein four-group
and `ℤ/5`, namely `(4, 4, 16, 0)`, `(4, 12, 0, 8)` and `(5, 0, 100, 0, 15)`.

Source: https://mathoverflow.net/questions/194963
-/

namespace OMA.S_mo_194963

/-- In the addition table of the finite additive group `G` (a latin square with rows and columns indexed by
`G`), the number of cuts of rank `k`: permutations `σ` choosing the cells `(i, σ i)` whose symbols `i + σ i`
take exactly `k` distinct values. -/
def cuts (G : Type) [AddGroup G] [Fintype G] [DecidableEq G] (k : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm G => (Finset.univ.image fun i => i + σ i).card = k).card

theorem main :
    [cuts (ZMod 4) 1, cuts (ZMod 4) 2, cuts (ZMod 4) 3, cuts (ZMod 4) 4] = [4, 4, 16, 0] ∧
    [cuts (ZMod 2 × ZMod 2) 1, cuts (ZMod 2 × ZMod 2) 2, cuts (ZMod 2 × ZMod 2) 3,
      cuts (ZMod 2 × ZMod 2) 4] = [4, 12, 0, 8] ∧
    [cuts (ZMod 5) 1, cuts (ZMod 5) 2, cuts (ZMod 5) 3, cuts (ZMod 5) 4, cuts (ZMod 5) 5] =
      [5, 0, 100, 0, 15] := by
  sorry

end OMA.S_mo_194963
