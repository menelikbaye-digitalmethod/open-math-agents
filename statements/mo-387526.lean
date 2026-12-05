import Mathlib

namespace OMA.S_mo_387526

/-- MO 387526. Collapse each path component of the compact T₀ space X to a point,
giving the resulting set its quotient topology. The connected components of X are
path-connected exactly when this quotient is totally disconnected. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T0Space X],
      (∀ x : X, IsPathConnected (connectedComponent x)) ↔
        TotallyDisconnectedSpace (ZerothHomotopy X) := by sorry

end OMA.S_mo_387526
