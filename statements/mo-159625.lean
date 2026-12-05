import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RepresentationTheory.Basic

/-!
# Groups such that all finite-dim representations are finitely presented

Source: https://mathoverflow.net/questions/159625

For an infinite group `G`, finite generation of `G` is equivalent to every
finite-dimensional rational linear representation being finitely presented over
the rational group algebra. `ρ.asModule` is the module obtained by extending
the group action linearly to the group algebra.
-/

namespace OMA.S_mo_159625

universe u v

theorem main :
    ∀ (G : Type u) [Group G] [Infinite G], Group.FG G ↔
      ∀ (V : Type v) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
        (ρ : Representation ℚ G V), Module.FinitePresentation (MonoidAlgebra ℚ G) ρ.asModule :=
  by sorry

end OMA.S_mo_159625
