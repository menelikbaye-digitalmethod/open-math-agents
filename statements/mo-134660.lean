import Mathlib

/-!
# Soft sheaves of countable dimension and skyscraper sheaves

Source: https://mathoverflow.net/questions/134660

The question asks whether every soft sheaf `ℱ` of `ℚ`-vector spaces on a finite-dimensional
compact metrizable space `X` (in particular `X = [0, 1]`) such that `ℱ(X)` has countable
dimension is necessarily a direct sum of skyscraper sheaves.

This file formalizes the negative answer on `X = [0, 1]`: there exists a soft sheaf `ℱ` of
`ℚ`-vector spaces on `[0, 1]` whose space of global sections has countable `ℚ`-dimension, yet
`ℱ` is not isomorphic to any coproduct of skyscraper sheaves.
-/

namespace OMA.S_mo_134660

open CategoryTheory TopologicalSpace Opposite Limits
open scoped Classical

/-- The closed unit interval `[0, 1]` as an object of `TopCat.{0}`. -/
abbrev unitIntervalTop : TopCat.{0} := TopCat.of (Set.Icc (0 : ℝ) 1)

/-- A sheaf `ℱ` of `ℚ`-vector spaces on `X` is soft if every section over an open neighborhood
of a closed set `Z` agrees with the restriction of a global section on some smaller open
neighborhood of `Z`. -/
def IsSoftSheaf {X : TopCat.{0}} (ℱ : TopCat.Sheaf (ModuleCat.{0} ℚ) X) : Prop :=
  ∀ (Z : Set X), IsClosed Z →
    ∀ (U : Opens X), Z ⊆ (U : Set X) →
      ∀ (s : ℱ.obj.obj (op U)),
        ∃ (g : ℱ.obj.obj (op ⊤)) (V : Opens X) (_ : Z ⊆ (V : Set X)) (hVU : V ≤ U),
          ℱ.obj.map (homOfLE le_top).op g =
            ℱ.obj.map (homOfLE hVU).op s

/-- There exists a soft sheaf `ℱ` of `ℚ`-vector spaces on `[0, 1]` such that `ℱ([0, 1])` has
countable `ℚ`-dimension, yet `ℱ` is not isomorphic to any coproduct of skyscraper sheaves. -/
theorem main :
    ∃ ℱ : TopCat.Sheaf (ModuleCat.{0} ℚ) unitIntervalTop,
      IsSoftSheaf ℱ ∧
        (∃ S : Set (ℱ.obj.obj (op ⊤)), S.Countable ∧ Submodule.span ℚ S = ⊤) ∧
        ¬ ∃ (ι : Type) (p : ι → unitIntervalTop) (V : ι → ModuleCat.{0} ℚ),
          Nonempty (ℱ ≅ ∐ fun i => skyscraperSheaf (p i) (V i)) := by
  sorry

end OMA.S_mo_134660
