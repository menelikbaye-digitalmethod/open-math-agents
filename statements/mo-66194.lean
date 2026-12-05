import Mathlib
/-! # Idelic closures of units of number fields
https://mathoverflow.net/questions/66194
We use the profinite presentation of the integral finite idele units: the inverse limit of the unit groups modulo nonzero integral ideals, with the subspace topology from the product of discrete groups.
-/
namespace OMA.S_mo_66194
open NumberField
variable (K : Type*) [Field K] [NumberField K]
abbrev Idx := {I : Ideal (RingOfIntegers K) // I ≠ ⊥}
abbrev Res (i : Idx K) := ((RingOfIntegers K) ⧸ i.val)ˣ
local instance (i : Idx K) : TopologicalSpace (Res K i) := ⊥
def Hat := {x : (i : Idx K) → Res K i // ∀ (i j : Idx K) (h : i.val ≤ j.val), Ideal.Quotient.factor h (x i).val = (x j).val}
instance : TopologicalSpace (Hat K) := instTopologicalSpaceSubtype
def red (u : (RingOfIntegers K)ˣ) (i : Idx K) : Res K i := Units.map (Ideal.Quotient.mk i.val).toMonoidHom u
def diag (u : (RingOfIntegers K)ˣ) : Hat K := ⟨red K u, fun _ _ h => Ideal.Quotient.factor_mk h _⟩
def positive (u : (RingOfIntegers K)ˣ) := ∀ σ : K →+* ℝ, 0 < σ ((u.val : RingOfIntegers K) : K)
theorem main : ∀ x : Hat K,
  (x ∈ closure (Set.range (diag K)) ↔ ∀ i, ∃ u, red K u i = x.val i) ∧
  (x ∈ closure (diag K '' {u | positive K u}) ↔ ∀ i, ∃ u, positive K u ∧ red K u i = x.val i) := by sorry
end OMA.S_mo_66194
