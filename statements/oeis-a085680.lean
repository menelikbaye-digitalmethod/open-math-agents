import Mathlib

/-!
# OEIS A085680: constant-weight-2 codes correcting a single adjacent transposition

Source: https://oeis.org/A085680
Credit: Sudharsan Rajendiran

A085680(n) (offset 2) is the size of the largest code of length `n` and constant weight 2 that can
correct a single adjacent transposition. Equivalently (comments of N. J. A. Sloane and Luis Manuel
Rivera, Mar 2017), form the graph on the binary vectors of length `n` with exactly two 1's, joining
`u` and `v` when `v` is obtained from `u` by transposing a pair of adjacent coordinates; `a(n)` is the
maximal size of a set of vertices with pairwise distance at least 3 (a 2-packing).

Conjectures stated in the entry:
1. Luis Manuel Rivera (Mar 2017): for `n ≥ 10`, `a(n) = (n^2 - n + 20)/10` if `n ≡ 0, 1 (mod 5)`,
   `a(n) = (n^2 - n + 18)/10` if `n ≡ 2, 4 (mod 5)`, and `a(n) = (n^2 - n + 14)/10` if `n ≡ 3 (mod 5)`
   (these are proved lower bounds, conjectured to be the exact values).
2. Rob Pratt (Mar 2017): the second differences eventually have period 5, which would imply the
   g.f. `(1 - x + x^2 - x^10 + x^11)/((1 - x)^2 (1 - x^5))`. We state the g.f. form, for the series
   `Sum_{n ≥ 0} a(n+2) x^n` (the g.f. starts at the offset 2), with the denominator multiplied across.
We state both as a conjunction.

Conventions: a vertex is a 2-element `Finset (Fin n)` (the positions of the 1's); two vertices are
adjacent iff their symmetric difference is `{i, i+1}` for some `i`, which is exactly an adjacent
transposition. Distance at least 3 between distinct `u, v` means that they are not adjacent and
have no common neighbour. The divisions by 10 are exact in each case.
-/

namespace OMA.S_oeis_a085680

/-- Adjacency: `v` arises from `u` by an adjacent transposition. -/
def Adj {n : ℕ} (u v : Finset (Fin n)) : Prop :=
  ∃ i j : Fin n, (i : ℕ) + 1 = j ∧ symmDiff u v = {i, j}

/-- `S` is a set of weight-2 vectors with pairwise distance at least 3. -/
def IsPacking {n : ℕ} (S : Finset (Finset (Fin n))) : Prop :=
  (∀ u ∈ S, u.card = 2) ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ¬ Adj u v ∧ ∀ w : Finset (Fin n), w.card = 2 → ¬ (Adj u w ∧ Adj w v)

/-- A085680(n): the maximum size of such a packing. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (Finset (Fin n)), IsPacking S ∧ S.card = k}

open PowerSeries in
/-- Rivera's exact formulas for `n ≥ 10` and Pratt's conjectured g.f. -/
theorem main :
    (∀ n : ℕ, 10 ≤ n →
      ((n % 5 = 0 ∨ n % 5 = 1) → a n = (n ^ 2 - n + 20) / 10) ∧
      ((n % 5 = 2 ∨ n % 5 = 4) → a n = (n ^ 2 - n + 18) / 10) ∧
      (n % 5 = 3 → a n = (n ^ 2 - n + 14) / 10)) ∧
    (PowerSeries.mk fun n => (a (n + 2) : ℚ)) * ((1 - X) ^ 2 * (1 - X ^ 5)) =
      1 - X + X ^ 2 - X ^ 10 + X ^ 11 := by
  sorry

end OMA.S_oeis_a085680
