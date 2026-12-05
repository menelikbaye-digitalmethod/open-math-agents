import Mathlib

/-!
Source: https://mathoverflow.net/questions/393914

For a locally compact Hausdorff space `X`, `C_K(X)` is the space of continuous complex functions
with (closed) support in the compact set `K`, with the sup-norm topology. The limit topology on
`C_c(X)` is read as the locally convex inductive limit of the `C_K(X)`: the finest locally convex
complex vector-space topology making every inclusion `C_K(X) → C_c(X)` continuous (built exactly
as Mathlib builds the topology of test functions). It is compared with the topology induced by
`C(X)` with the compact-open topology. The follow-up about `L²(μ)` is not part of this statement.
-/

open Topology TopologicalSpace

namespace OMA.S_mo_393914

/-- `C_c(X)`: compactly supported continuous complex functions on `X`. -/
abbrev Cc (X : Type) [TopologicalSpace X] : Type := CompactlySupportedContinuousMap X ℂ

/-- `C_K(X)`: compactly supported continuous functions whose support lies in `K`. -/
def CK (X : Type) [TopologicalSpace X] (K : Set X) : Type :=
  {f : Cc X // tsupport f ⊆ K}

/-- The sup-norm topology on `C_K(X)`. -/
noncomputable instance (X : Type) [TopologicalSpace X] (K : Set X) :
    TopologicalSpace (CK X K) :=
  induced (fun f : CK X K => f.1.toBoundedContinuousFunction) inferInstance

/-- The final topology of the inclusions `C_K(X) → C_c(X)`, `K` compact. -/
noncomputable def finalTop (X : Type) [TopologicalSpace X] : TopologicalSpace (Cc X) :=
  ⨆ K : {K : Set X // IsCompact K}, coinduced (fun f : CK X K.1 => f.1) inferInstance

/-- The inductive limit topology: the finest locally convex complex vector-space topology on
`C_c(X)` for which every inclusion `C_K(X) → C_c(X)` is continuous. -/
noncomputable def limTop (X : Type) [TopologicalSpace X] : TopologicalSpace (Cc X) :=
  sInf {t : TopologicalSpace (Cc X) | finalTop X ≤ t ∧
    @IsTopologicalAddGroup (Cc X) t _ ∧
    @ContinuousSMul ℂ (Cc X) _ _ t ∧
    @LocallyConvexSpace ℝ (Cc X) _ _ _ _ t}

/-- The subspace topology of `C_c(X)` inside `C(X)` with the compact-open topology. -/
noncomputable def coTop (X : Type) [TopologicalSpace X] : TopologicalSpace (Cc X) :=
  induced (fun f : Cc X => (f : C(X, ℂ))) ContinuousMap.compactOpen

theorem main : ∀ (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X],
    limTop X = coTop X := by sorry

end OMA.S_mo_393914
