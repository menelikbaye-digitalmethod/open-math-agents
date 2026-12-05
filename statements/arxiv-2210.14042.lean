import Mathlib

/-!
# An Erdős–Szekeres theorem for ordered matchings

Source: https://arxiv.org/abs/2210.14042, Theorem 1 of
*Ordered unavoidable sub-structures in matchings and random matchings*,
by Andrzej Dudek, Jarosław Grytczuk, and Andrzej Ruciński.

A matching with `ℓ * s * w + 1` edges contains a line of size `ℓ + 1`, a stack
of size `s + 1`, or a wave of size `w + 1`. The edges are indexed in increasing
order of their left endpoints. In a line every pair is aligned, in a stack every
pair is nested, and in a wave every pair crosses.
-/

namespace OMA.S_arxiv_2210_14042

/-- At least `k` edges, with every pair in increasing index order satisfying `r`. -/
def HasPattern {n : ℕ} (k : ℕ) (r : Fin n → Fin n → Prop) : Prop :=
  ∃ t : Finset (Fin n), k ≤ t.card ∧ ∀ i ∈ t, ∀ j ∈ t, i < j → r i j

theorem main : ∀ ℓ s w : ℕ, 0 < ℓ → 0 < s → 0 < w →
    ∀ left right : Fin (ℓ * s * w + 1) → Fin (2 * (ℓ * s * w + 1)),
      StrictMono left → Function.Injective right →
      (∀ i, left i < right i) → (∀ i j, left i ≠ right j) →
      HasPattern (ℓ + 1) (fun i j => right i < left j) ∨
      HasPattern (s + 1) (fun i j => right j < right i) ∨
      HasPattern (w + 1) (fun i j => left j < right i ∧ right i < right j) := by
  sorry

end OMA.S_arxiv_2210_14042
