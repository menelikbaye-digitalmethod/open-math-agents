import Mathlib

/-!
# Smallest maximal biclique with given side sizes and common right degree

Source: https://mathoverflow.net/questions/278339

The right side has size `r`, the left side size `l`, and every right vertex
has degree `k`, with `0 < r < k < l`. Both sides of a biclique are nonempty.
For each `1 ≤ t ≤ r`, the minimum size with exactly `t` right vertices is
`t * max 1 (l - t * (l - k))`; the answer without fixing `t` is the minimum
of these quantities. In particular the minimum is 2 if `r ≥ 2` and
`l ≥ 2*k-1`, but need not be 2 for arbitrary prescribed side sizes.
-/
namespace OMA.S_mo_278339

/-- The complementary neighborhoods `D i` list the missing left neighbors. -/
def Regular (r l k : ℕ) (D : ℕ → Finset ℕ) : Prop :=
  ∀ i ∈ Finset.range r, D i ⊆ Finset.range l ∧ (D i).card = l-k

def Maximal (r l : ℕ) (D : ℕ → Finset ℕ) (U V : Finset ℕ) : Prop :=
  U ⊆ Finset.range r ∧ U.Nonempty ∧ V.Nonempty ∧
  V = Finset.range l \ U.biUnion D ∧
  (∀ i ∈ Finset.range r, Disjoint (D i) V → i ∈ U)

def bound (l k t : ℕ) : ℕ := t * max 1 (l - t*(l-k))

theorem main : ∀ r l k t : ℕ, 0 < r → r < k → k < l →
    0 < t → t ≤ r →
    (∀ D U V, Regular r l k D → Maximal r l D U V → U.card = t →
      bound l k t ≤ U.card * V.card) ∧
    (∃ D U V, Regular r l k D ∧ Maximal r l D U V ∧
      U.card = t ∧ U.card * V.card = bound l k t) := by
  sorry

end OMA.S_mo_278339
