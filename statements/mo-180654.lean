import Mathlib

/-!
# A topology on all closed subsets with continuous union and intersection
Source: https://mathoverflow.net/questions/180654

Use the topology of pointwise convergence of membership indicators, including the
empty closed set. Set complement can be included as an operation on the same
collection exactly when every closed set is open, which for a T₁ space means
the underlying space is discrete.
-/

namespace OMA.S_mo_180654

noncomputable def membership {X : Type*} [TopologicalSpace X]
    (s : TopologicalSpace.Closeds X) (x : X) : Bool := by
  classical
  exact decide (x ∈ (s : Set X))

theorem main :
    ∀ (X : Type*) [TopologicalSpace X],
      let τ := TopologicalSpace.induced (membership (X := X)) inferInstance
      letI : TopologicalSpace (TopologicalSpace.Closeds X) := τ
      T2Space (TopologicalSpace.Closeds X) ∧
      Continuous (fun st : TopologicalSpace.Closeds X × TopologicalSpace.Closeds X =>
        st.1 ⊓ st.2) ∧
      Continuous (fun st : TopologicalSpace.Closeds X × TopologicalSpace.Closeds X =>
        st.1 ⊔ st.2) ∧
      (T1Space X → ((∀ s : TopologicalSpace.Closeds X, IsClosed (s : Set X)ᶜ)
        ↔ DiscreteTopology X)) := by
  sorry

end OMA.S_mo_180654
