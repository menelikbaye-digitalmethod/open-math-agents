import Mathlib

/-!
# An open manifold with finite homology and infinitely generated fundamental group

Source: https://mathoverflow.net/questions/406199
Credit: @romechenko

Take a one-ended infinite connected sum of integral homology
three-spheres with nontrivial fundamental group. Its positive-degree
integral homology vanishes, while van Kampen gives the infinite free
product of the fundamental groups of the summands. Compact manifolds,
including those with boundary, have finitely generated fundamental
group, so this gives the requested obstruction to homotopy equivalence.
-/

namespace OMA.S_mo_406199

open AlgebraicTopology CategoryTheory
open scoped Manifold

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable abbrev homology (M : Type) [TopologicalSpace M] (n : ℕ) :=
  ((singularHomologyFunctor (ModuleCat ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)

theorem main :
    ∃ (M : Type) (topology : TopologicalSpace M),
      letI := topology
      ∃ atlas : ChartedSpace E3 M,
        letI := atlas
        IsManifold (𝓘(ℝ, E3)) (↑(⊤ : ℕ∞)) M ∧ T2Space M ∧ SecondCountableTopology M ∧
        ConnectedSpace M ∧
        (∀ n : ℕ, Module.Finite ℤ (homology M n)) ∧
        (∀ n : ℕ, 0 < n → Subsingleton (homology M n)) ∧
        ∃ x : M, ¬ Group.FG (FundamentalGroup M x) := by
  sorry

end OMA.S_mo_406199
