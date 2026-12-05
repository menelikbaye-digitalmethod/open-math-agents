import Mathlib
/-! # When exactly does Čech cohomology coincide with singular cohomology?
https://mathoverflow.net/questions/427873

A uniform counterexample for homotopy-invariant properties holding on a point.
The local path obstruction says that arbitrarily near a fixed point there are
points whose reduced H₀ difference survives in a fixed open neighborhood.
-/
namespace OMA.S_mo_427873
open Topology
 theorem main : ∀ (P : TopCat.{0} → Prop),
 P (TopCat.of Unit) →
 (∀ X Y : TopCat.{0}, ContinuousMap.HomotopyEquiv X Y → P X → P Y) →
 ∃ X : TopCat.{0}, T2Space X ∧ ParacompactSpace X ∧ ContractibleSpace X ∧ P X ∧
 ∃ (x : X) (U : Set X), IsOpen U ∧ x ∈ U ∧ ∀ V ∈ 𝓝 x, ∃ y ∈ V, ¬ JoinedIn U x y := by sorry
end OMA.S_mo_427873
