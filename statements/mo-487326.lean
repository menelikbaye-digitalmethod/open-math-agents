import Mathlib

/-! # Definition of locally simply connected space
Source: https://mathoverflow.net/questions/487326
-/

namespace OMA.S_mo_487326

open Set Filter

def conditions (X : Type) [TopologicalSpace X] (x : X) : Fin 8 → Prop :=
  let sc := fun U : Set X => SimplyConnectedSpace U
  let loops := fun U : Set X => ∀ hx : x ∈ U, ∀ p : Path (⟨x, hx⟩ : U) ⟨x, hx⟩,
    (p.map continuous_subtype_val).Homotopic (Path.refl x)
  ![
    ∀ N ∈ nhds x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ sc U,
    ∀ N ∈ nhds x, ∃ U ∈ nhds x, U ⊆ N ∧ sc U,
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ sc U,
    ∃ U ∈ nhds x, sc U,
    ∀ N ∈ nhds x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ loops U,
    ∀ N ∈ nhds x, ∃ U ∈ nhds x, U ⊆ N ∧ loops U,
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ loops U,
    ∃ U ∈ nhds x, loops U]

theorem main : ∀ (X : Type) [TopologicalSpace X] (x : X) (i j : Fin 8),
    conditions X x i ↔ conditions X x j := by sorry

end OMA.S_mo_487326
