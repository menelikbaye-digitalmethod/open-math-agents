import OMAStatements.S_oeis_a286297

-- Reduction oeis-a286297.R1 of A286297: Irregular triangle read by rows: successive rows have lengths 1,3,5,7,..., and are filled in across rows with the smallest nonnega
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a286297: injectivity from the greedy rule, and the surjectivity core

Each `Set.BijOn f S univ` of the target is `MapsTo` (automatic, the codomain is `univ`), `InjOn` and `SurjOn`.
The target splits along these two halves.

* `H1` (no repeats): on every column, and every diagonal of slope `+-1`, the entries are pairwise distinct. This is
  a real lemma about the construction. Two cells of one column or diagonal conflict, the later one has the larger
  flattened index `r^2 + r + c`, and `next` picks a value outside the values of the earlier conflicting cells.
  That value exists because the set it minimizes over is cofinite.
* `H2` (the open core): every nonnegative number occurs in every column and every diagonal. This is Sloane's
  conjecture. The proof for the one-sided sibling A274650 (non-attacking queens) does not transfer, because here
  the rows grow on both sides.

`main` assembles the three `BijOn` statements.
-/

namespace OMA.R_oeis_a286297_R1

open OMA.S_oeis_a286297

/-- No value repeats in a column or in a diagonal of slope `+-1`. -/
def H1 : Prop :=
  (∀ c : ℤ, Set.InjOn (fun r : ℕ => V r c) {r : ℕ | |c| ≤ r}) ∧
  (∀ d : ℤ, d ≤ 0 → Set.InjOn (fun r : ℕ => V r (r + d)) {r : ℕ | |(r : ℤ) + d| ≤ r}) ∧
  (∀ s : ℤ, 0 ≤ s → Set.InjOn (fun r : ℕ => V r (s - r)) {r : ℕ | |s - r| ≤ r})

/-- Every nonnegative number occurs in every column and in every diagonal of slope `+-1`. -/
def H2 : Prop :=
  (∀ c : ℤ, Set.SurjOn (fun r : ℕ => V r c) {r : ℕ | |c| ≤ r} Set.univ) ∧
  (∀ d : ℤ, d ≤ 0 → Set.SurjOn (fun r : ℕ => V r (r + d)) {r : ℕ | |(r : ℤ) + d| ≤ r} Set.univ) ∧
  (∀ s : ℤ, 0 ≤ s → Set.SurjOn (fun r : ℕ => V r (s - r)) {r : ℕ | |s - r| ≤ r} Set.univ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a286297.main := by
  rintro ⟨i1, i2, i3⟩ ⟨s1, s2, s3⟩
  exact ⟨fun c => ⟨Set.mapsTo_univ _ _, i1 c, s1 c⟩,
    fun d hd => ⟨Set.mapsTo_univ _ _, i2 d hd, s2 d hd⟩,
    fun s hs => ⟨Set.mapsTo_univ _ _, i3 s hs, s3 s hs⟩⟩

end OMA.R_oeis_a286297_R1
