import Mathlib

/-!
# Is it true that the ultrapower of a transitive model of ZFC is set-like?

Source: https://mathoverflow.net/questions/471474
Credit: @pankajarm

What is stated: yes. Let `M` be a transitive class of sets (a predicate on `ZFSet.{u}` closed
under taking elements; it may be a proper class, for instance all of `ZFSet`), `I` an index set
and `U` an ultrafilter on `I`. For every element `x` of the ultrapower `M^I / U`, the collection
of all `y` in the ultrapower with `y ∈^U x` is a set, that is, it is `Small.{u}`: in bijection
with a type of the universe `u` in which the elements of `ZFSet.{u}` and the index set `I` live.
Reading choices: the ultrapower is the quotient `Filter.Germ U M` of the functions `I → M` by
equality on a set of `U` (the question represents the same classes by Scott's trick), and `∈^U` is
`Filter.Germ.LiftRel` of membership, so `[g] ∈^U [f]` iff `g i ∈ f i` for `U`-many `i`, as in the
question. A class is a `Set ZFSet.{u}`; set-like means every class of predecessors is small.
Only transitivity of `M` is assumed: the claim holds for every transitive class, in particular
for every transitive model of ZFC, so the ZFC hypothesis is dropped as unused.
Asks left out: whether the asker's rank argument via Scott's trick is valid as written.
How it is settled: proved in the proof file; every predecessor of `[f]` is the class of a
function `g` with `g i ∈ f i` or `g i = f i` for all `i`, and those functions form a set.
-/

namespace OMA.S_mo_471474

universe u

theorem main : ∀ (M : Set ZFSet.{u}), (∀ x ∈ M, ∀ y ∈ x, y ∈ M) →
    ∀ (I : Type u) (U : Ultrafilter I) (x : (U : Filter I).Germ M),
      Small.{u} {y : (U : Filter I).Germ M |
        Filter.Germ.LiftRel (fun a b : M => (a : ZFSet.{u}) ∈ (b : ZFSet.{u})) y x} := by sorry

end OMA.S_mo_471474
