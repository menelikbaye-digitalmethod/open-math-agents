import Mathlib

/-!
# OEIS A078698: shoe lacings with a cross connection at every eyelet number (n-1)!^2 A051286(n)

Source: https://oeis.org/A078698
`a(n)` is the number of ways to lace a shoe that has `n` pairs of eyelets such that each eyelet has
at least one direct connection to the opposite side. As for all lacings (A078602), the lace passes
through each eyelet exactly once; it begins and ends at the extreme pair of eyelets and is
directed. Offset 1, terms 1, 2, 20, 396, 14976, 907200, 79315200, ... A051286 (offset 0, terms
1, 1, 2, 5, 11, 26, 63, ...) is the Whitney number of level `n` of the lattice of the ideals of the
fence of order `2n`.
Conjecture (Vladeta Jovovic, Sep 14 2005): `a(n) = (n-1)!^2 * A051286(n)`. The entry marks it as
correct (Joerg Arndt, May 26 2015), citing A. Khrabrov and K. Kokhas, Points on a line, shoelace
and dominoes, arXiv:1505.06309.

Conventions. Eyelet `(s, r)` is on side `s` (`0` left, `1` right) in row `r`, row `0` being the
front pair, taken as the extreme pair where the lace begins and ends (by symmetry the back pair
gives the same count). A lacing is the order in which the lace visits the eyelets: a bijection `σ`
from the positions `0, ..., 2n-1` to the `2n` eyelets with `σ 0` the front left eyelet and
`σ (2n-1)` the front right one, and each such `σ` counts once. Reading a lacing backwards and
swapping the two sides gives a lacing again (the entry's example calls it the mirror image); since
the lace is directed, a lacing and its mirror image both count when they differ. The two ends of
the lace are joined to each other across the front (they are tied there), so they always have a
connection to the other side; the condition is imposed at the other `2n - 2` positions, where one
of the two lace neighbours must lie on the other side. This is the reading of the entry's example
for `n = 3` (left eyelets 1, 2, 3 from front to back, right eyelets 4, 5, 6 from back to front):
its 20 lacings include 124356, in which the lace joins eyelet 1 only to eyelet 2, on the same
side. The definition gives exactly those 20 lacings, and it reproduces `a(1), ..., a(9)` (dynamic
programming over subsets, brute force for `n ≤ 5`, and the Lean definition evaluated for
`n ≤ 4`).
The fence of order `2n` is the zigzag order on the positions `0, ..., 2n-1` in which each odd
position lies above its neighbours (`0 < 1 > 2 < 3 > ... < 2n-1`); reversing the positions gives
the other zigzag, so the choice does not matter. An ideal is a down-set: with an odd position it
contains both of its neighbours. The Whitney number of level `n` is the number of ideals with `n`
elements. This count reproduces the listed terms of A051286 for `n ≤ 11` (the Lean definition
evaluated for `n ≤ 6`), and those terms agree with the formula `Sum_{k=0..n} binomial(n-k, k)^2`
of A051286 (Paul D. Hanna), which the Mathematica program of A078698 uses.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a078698

/-- `σ` is a lacing of a shoe with `n` pairs of eyelets: `σ i` is the `i`-th eyelet on the lace,
eyelet `(s, r)` being on side `s` in row `r` (row `0` at the front). The lace starts at the front
left eyelet, ends at the front right eyelet, and every position strictly between the two ends has
a neighbouring position whose eyelet is on the other side. -/
def IsLacing (n : ℕ) (σ : Fin (2 * n) ≃ Fin 2 × Fin n) : Prop :=
  ∀ i : Fin (2 * n),
    ((i : ℕ) = 0 → (σ i).1 = 0 ∧ ((σ i).2 : ℕ) = 0) ∧
    ((i : ℕ) = 2 * n - 1 → (σ i).1 = 1 ∧ ((σ i).2 : ℕ) = 0) ∧
    (0 < (i : ℕ) → (i : ℕ) < 2 * n - 1 →
      ∃ j : Fin (2 * n), ((j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j) ∧ (σ j).1 ≠ (σ i).1)

/-- A078698: the number of lacings of a shoe with `n` pairs of eyelets. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {σ : Fin (2 * n) ≃ Fin 2 × Fin n // IsLacing n σ}

/-- `S` is an ideal (down-set) of the fence of order `2n` on `Fin (2 * n)`, the zigzag order in
which each odd position lies above its neighbours: with an odd position, `S` contains both of its
neighbours. -/
def IsFenceIdeal (n : ℕ) (S : Finset (Fin (2 * n))) : Prop :=
  ∀ i ∈ S, (i : ℕ) % 2 = 1 → ∀ j : Fin (2 * n), ((j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j) → j ∈ S

/-- A051286: the number of ideals with `n` elements of the fence of order `2n`. -/
noncomputable def a051286 (n : ℕ) : ℕ :=
  Nat.card {S : Finset (Fin (2 * n)) // IsFenceIdeal n S ∧ S.card = n}

theorem main : ∀ n : ℕ, 1 ≤ n → a n = (n - 1).factorial ^ 2 * a051286 n := by
  sorry

end OMA.S_oeis_a078698
