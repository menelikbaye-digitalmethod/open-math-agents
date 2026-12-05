import Mathlib.Topology.Algebra.LinearTopology
import Mathlib.Topology.Algebra.Ring.Ideal
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Quotient of a complete linearly topologized commutative ring by a closed ideal

Source: https://mathoverflow.net/questions/146467

A commutative topological ring `R` is *linearly topologized* if `0` admits a neighborhood basis
consisting of ideals. The source asks whether there exists a complete (Hausdorff) linearly
topologized commutative ring `R` and a closed ideal `I ⊆ R` such that the quotient `R ⧸ I` is not
complete.

Conventions:
* Linearly topologized is expressed via Mathlib's `IsLinearTopology R R`.
* Completeness of a commutative topological ring (and of its quotient `R ⧸ I` with the quotient
  topological ring structure from `Mathlib.Topology.Algebra.Ring.Ideal`) is completeness with
  respect to the canonical additive uniform structure `IsTopologicalAddGroup.rightUniformSpace`.
* Hausdorffness (`T2Space R`) captures the source's requirement that every Cauchy net has a unique
  limit.
-/

namespace OMA.S_mo_146467

/-- Does there exist a complete Hausdorff linearly topologized commutative ring `R` and a closed
ideal `I` of `R` such that the quotient `R ⧸ I` is not complete? -/
theorem main :
    ∃ (R : Type) (_ : CommRing R) (_ : TopologicalSpace R)
      (_ : IsTopologicalRing R) (_ : IsLinearTopology R R) (_ : T2Space R)
      (I : Ideal R),
      @CompleteSpace R (IsTopologicalAddGroup.rightUniformSpace R) ∧
      IsClosed (I : Set R) ∧
      ¬ @CompleteSpace (R ⧸ I) (IsTopologicalAddGroup.rightUniformSpace (R ⧸ I)) := by
  sorry

end OMA.S_mo_146467
