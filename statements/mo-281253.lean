import Mathlib

/-!
# MathOverflow 281253: the size of a down-set?

Source: https://mathoverflow.net/questions/281253
Credit: @YevhenDiachenko0

The question asks why the following lemma (stated without proof in the article being read, as an
easy consequence of the Kruskal-Katona theorem) holds: if `F` is a down-set, then
`||F|| ≤ ||I(|F|)||`, where `I(m)` is the initial segment of length `m` of the family of all
finite subsets of the natural numbers in the colex order.

Conventions. `||F||` is the total size `∑_{A ∈ F} |A|`, as in the article the lemma comes from
(Balla, Bollobás, Eccles, Union-closed families of sets). `F` is a finite family of finite sets
of natural numbers (`|F|` has to be a number) and a down-set means: closed under taking subsets
(`IsLowerSet` for `⊆`). The colex order is Mathlib's `Colex (Finset ℕ)`: `A < B` iff
`max (A ∆ B) ∈ B`. The initial segment of length `|F|` is given as a family `I` with `|I| = |F|`
that contains every finite set which is colex-smaller than one of its members. The ground set is
`ℕ = {0, 1, 2, ...}`; relabelling by `n ↦ n + 1` gives the same statement for positive integers.
-/

namespace OMA.S_mo_281253

open Finset

theorem main : ∀ F I : Finset (Finset ℕ),
    IsLowerSet (F : Set (Finset ℕ)) →
    (∀ s ∈ I, ∀ t : Finset ℕ, toColex t < toColex s → t ∈ I) →
    I.card = F.card →
    ∑ A ∈ F, A.card ≤ ∑ A ∈ I, A.card := by
  sorry

end OMA.S_mo_281253
