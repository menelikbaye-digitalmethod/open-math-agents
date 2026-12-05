import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

namespace OMA.S_arxiv_2303_06462

variable {H : Type*} [AddCommGroup H]

/-- A boundary generator acts by contraction for E and by wedging for F. -/
abbrev BoundaryGenerator (H : Type*) [AddCommGroup H] := Module.Dual ℤ H ⊕ H

def outgoing : BoundaryGenerator H → ExteriorAlgebra ℤ H → ExteriorAlgebra ℤ H
  | .inl e => CliffordAlgebra.contractLeft e
  | .inr c => fun x => ExteriorAlgebra.ι ℤ c * x

def incoming : BoundaryGenerator H → ExteriorAlgebra ℤ H → ExteriorAlgebra ℤ H
  | .inl e => fun x => CliffordAlgebra.contractRight x e
  | .inr c => fun x => x * ExteriorAlgebra.ι ℤ c

/-- The relative boundary of a closed circle class vanishes at every marked point. -/
def Compatible : BoundaryGenerator H → BoundaryGenerator H → Prop
  | .inl e, .inr c => e c = 0
  | .inr c, .inl e => e c = 0
  | _, _ => True

/-- Manion, Proposition 2.5, in the exterior algebra of relative homology.
The outgoing actions use the even parity convention. In odd parity, both
outgoing generators acquire a minus sign, preserving the same relations. -/
theorem main : ∀ {H : Type*} [AddCommGroup H] (a b : BoundaryGenerator H),
    (∀ x, outgoing a (outgoing a x) = 0 ∧ incoming a (incoming a x) = 0) ∧
    (Compatible a b → ∀ x,
      outgoing a (outgoing b x) = -outgoing b (outgoing a x) ∧
      incoming a (incoming b x) = -incoming b (incoming a x) ∧
      outgoing a (incoming b x) = incoming b (outgoing a x)) := by
  sorry

end OMA.S_arxiv_2303_06462
