import Mathlib.Combinatorics.SetFamily.AhlswedeZhang
import Mathlib.Tactic

/-!
# A joint bound for facets and elementary free faces

Sooner, “Number of free faces given n 0-simplexes”, MathOverflow 318863,
https://mathoverflow.net/questions/318863 (2018; CC BY-SA). In the comments the
author specifies codimension one. This answers the separate question relating
the numbers of facets and free faces, not the exact extremal construction.
Martin Tancer's answer gives the separate Sperner bound on free faces. Here
we apply the Ahlswede–Zhang identity (1990, doi:10.1016/0001-8708(90)90023-G)
to count both sorts of faces in the same inequality. Formalization: AndrewG179.

Represent a finite simplicial complex on an n-element ground set by the
complements `A` of its facets, which form an antichain. An omitted set `s`
encodes the face `sᶜ`. The empty face is not counted as free. Every facet of
size k has weight 1/binom(n,k); every free face of size k−1 has weight
(n−k)/((n−k+1) binom(n,k−1)). In particular all such free faces contribute
positive weight unless their unique cofacet is the whole ground set. The
statement also permits the empty family, unused vertices, and n=0.
-/
namespace OMA.S_mo_318863

open Finset

/-- The nonempty face represented by `s` is a codimension-one face of its
unique containing facet. Both the face and the facets are encoded by complements. -/
def Free {n : ℕ} (A : Finset (Finset (Fin n))) (s : Finset (Fin n)) : Prop :=
  sᶜ.Nonempty ∧ ∃ t ∈ A, t ⊆ s ∧ t.card + 1 = s.card ∧
    ∀ u ∈ A, u ⊆ s → u = t

noncomputable def weight {n : ℕ} (A : Finset (Finset (Fin n))) (s : Finset (Fin n)) : ℚ := by
  classical
  exact if s ∈ A then (n.choose s.card : ℚ)⁻¹ else if Free A s then
    (s.card - 1 : ℕ) / ((s.card : ℚ) * n.choose s.card) else 0

theorem main : ∀ (n : ℕ) (A : Finset (Finset (Fin n))),
    IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) →
    ∑ s : Finset (Fin n), weight A s ≤ 1 := by sorry

end OMA.S_mo_318863
