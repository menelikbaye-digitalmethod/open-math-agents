import Mathlib

/-!
# The two Gelfand ring conditions

Source: https://mathoverflow.net/questions/392986

The two conditions are independent, even for Hausdorff commutative topological
rings. The examples are the discrete integers and the product of countably
many copies of the real field, with its product topology.
-/

namespace OMA.S_mo_392986

def topologicalGelfand (R : Type) [Ring R] [TopologicalSpace R] : Prop :=
  IsOpen {x : R | IsUnit x} ∧
    Continuous (fun x : {x : R // IsUnit x} => ((x.property.unit⁻¹ : Rˣ) : R))

def algebraicGelfand (R : Type) [CommRing R] : Prop :=
  ∀ P : Ideal R, P.IsPrime → ∃! M : Ideal R, M.IsMaximal ∧ P ≤ M

theorem main :
    (topologicalGelfand ℤ ∧ ¬ algebraicGelfand ℤ) ∧
    (algebraicGelfand (ℕ → ℝ) ∧ ¬ topologicalGelfand (ℕ → ℝ)) := by
  sorry

end OMA.S_mo_392986
