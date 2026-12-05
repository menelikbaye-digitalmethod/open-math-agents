import Mathlib

/-!
# A262395: trees with an even versus an odd number of leaves

Source: https://oeis.org/A262395
Credit: @jarrettbranch

A262395 is the difference between the numbers of trees on `n` vertices with an even number and an
odd number of leaves: `1, 1, 0, 1, 0, 1, 1, 3, ...` (offset 2). The entry records:
*it is conjectured that for all n>=2, we have a(n)>=0 (cf. MathOverflow link).*

Conventions:
* Trees are unlabeled: isomorphism classes of trees (`SimpleGraph.IsTree`) on the vertex set
  `Fin n`. A leaf is a vertex of degree 1, i.e. with exactly one neighbor. Isomorphisms preserve
  the number of leaves.
* `count n e` is the number of isomorphism classes of trees on `n` vertices whose number of leaves
  has parity `e` (`true` for even). `main` states `count n false ≤ count n true` for `n ≥ 2`.
-/

namespace OMA.S_oeis_a262395

/-- The number of leaves (vertices with exactly one neighbor) of `G`. -/
noncomputable def leaves {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := {v | (G.neighborSet v).ncard = 1}.ncard

/-- Trees on `Fin n` whose number of leaves is even (`e = true`) or odd (`e = false`). -/
def Trees (n : ℕ) (e : Bool) : Type :=
  {G : SimpleGraph (Fin n) // G.IsTree ∧ (Even (leaves G) ↔ e = true)}

/-- The number of isomorphism classes of such trees. -/
noncomputable def count (n : ℕ) (e : Bool) : ℕ :=
  Nat.card (Quot (fun G H : Trees n e => Nonempty (G.1 ≃g H.1)))

/-- OEIS A262395 conjecture: for `n ≥ 2` there are at least as many trees on `n` vertices with an
even number of leaves as with an odd number. -/
theorem main : ∀ n : ℕ, 2 ≤ n → count n false ≤ count n true := by
  sorry

end OMA.S_oeis_a262395
