import Mathlib

/-!
# Closed subspaces of the disk algebra invariant under differentiation

Source: https://mathoverflow.net/questions/328521
Credit: @saphitv

The author specifies closed subspaces with the inherited supremum norm.
We realize them inside continuous functions on the closed unit disk.
An invariant space consists of holomorphic functions on the open disk.
The models below are coordinate functions of finite constant-coefficient
systems. In Jordan coordinates these are spans of exponential polynomials.
-/

namespace OMA.S_mo_328521

abbrev Disk := Metric.closedBall (0 : ℂ) 1
abbrev DiskFn := C(Disk, ℂ)
abbrev Vec (n : ℕ) := Fin n → ℂ

/-- Only values in the open disk enter the derivative condition. -/
noncomputable def value (f : DiskFn) (z : ℂ) : ℂ :=
  by classical exact if h : z ∈ Metric.closedBall (0 : ℂ) 1 then f ⟨z,h⟩ else 0

def IsDerivative (f g : DiskFn) : Prop :=
  ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (value f) (value g z) z

def Invariant (V : Submodule ℂ DiskFn) : Prop :=
  ∀ f ∈ V, ∃ g ∈ V, IsDerivative f g

/-- The coordinates of the solution of u' = A u with initial vector v. -/
noncomputable def coordinate {n : ℕ} (A : Vec n →L[ℂ] Vec n) (v : Vec n)
    (i : Fin n) : DiskFn where
  toFun z := (NormedSpace.exp ((z : ℂ) • A) v) i
  continuous_toFun := by
    have he : Continuous (fun z : ℂ => NormedSpace.exp (z • A)) :=
      continuous_iff_continuousAt.mpr fun z => (hasDerivAt_exp_smul_const A z).continuousAt
    exact (continuous_apply i).comp (((ContinuousLinearMap.apply ℂ (Vec n) v).continuous.comp he).comp
      continuous_subtype_val)

theorem main :
    ∀ (V : Submodule ℂ DiskFn), IsClosed (V : Set DiskFn) →
      (Invariant V ↔ ∃ (n : ℕ) (A : Vec n →L[ℂ] Vec n) (v : Vec n),
        V = Submodule.span ℂ (Set.range (coordinate A v))) ∧
      (Invariant V → ∃ D : V →L[ℂ] V, ∀ f : V, IsDerivative f (D f)) ∧
      (Invariant V → (∀ f ∈ V, ∀ g ∈ V, f*g ∈ V) →
        ∀ f ∈ V, ∃ c : ℂ, ∀ z : Disk, f z = c) := by
  sorry

end OMA.S_mo_328521
