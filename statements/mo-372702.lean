import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Topology.Sheaves.Functors

/-!
# MathOverflow 372702

Let `X` be a topological space, `X^δ` the same underlying set equipped with the discrete
topology, and `i : X^δ → X` the identity map, inducing the adjunction `i⁻¹ ⊣ i_*` between
sheaves of abelian groups on `X` and on `X^δ` with unit `η_F : F → i_* (i⁻¹ F)`.

1. If `η_F` admits a retraction, then `F` is flasque.
2. Conversely, `F` being flasque does not imply that `η_F` admits a retraction.
3. `η_F` admits a retraction if and only if `F` is a retract of `i_* G` for some sheaf `G`
   of abelian groups on `X^δ`.
-/

namespace OMA.S_mo_372702

open CategoryTheory TopologicalSpace Opposite

def IsFlasque {X : TopCat.{0}} (F : X.Sheaf AddCommGrpCat.{0}) : Prop :=
  ∀ U : Opens X, Function.Surjective (F.1.map (homOfLE (le_top : U ≤ ⊤)).op)

def discreteSpace (X : Type) : TopCat.{0} :=
  @TopCat.of X ⊥

def discreteIncl (X : Type) [t : TopologicalSpace X] :
    discreteSpace X ⟶ TopCat.of X :=
  @TopCat.ofHom X X ⊥ t (@ContinuousMap.mk X X ⊥ t id (@Continuous.mk X X ⊥ t id (fun _ _ => trivial)))

theorem main :
    (∀ (X : Type) [TopologicalSpace X] (F : (TopCat.of X).Sheaf AddCommGrpCat.{0}),
      (∃ ρ : (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (discreteIncl X)).obj
          ((TopCat.Sheaf.pullback AddCommGrpCat.{0} (discreteIncl X)).obj F) ⟶ F,
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
          (discreteIncl X)).unit.app F ≫ ρ = 𝟙 F) →
      IsFlasque F) ∧
    (∃ (X : Type) (t : TopologicalSpace X) (F : (@TopCat.of X t).Sheaf AddCommGrpCat.{0}),
      IsFlasque F ∧
      ¬ ∃ ρ : (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (@discreteIncl X t)).obj
          ((TopCat.Sheaf.pullback AddCommGrpCat.{0} (@discreteIncl X t)).obj F) ⟶ F,
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
          (@discreteIncl X t)).unit.app F ≫ ρ = 𝟙 F) ∧
    (∀ (X : Type) [TopologicalSpace X] (F : (TopCat.of X).Sheaf AddCommGrpCat.{0}),
      (∃ ρ : (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (discreteIncl X)).obj
          ((TopCat.Sheaf.pullback AddCommGrpCat.{0} (discreteIncl X)).obj F) ⟶ F,
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
          (discreteIncl X)).unit.app F ≫ ρ = 𝟙 F) ↔
      ∃ (G : (discreteSpace X).Sheaf AddCommGrpCat.{0})
        (s : F ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (discreteIncl X)).obj G)
        (r : (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (discreteIncl X)).obj G ⟶ F),
        s ≫ r = 𝟙 F) := by
  sorry

end OMA.S_mo_372702
