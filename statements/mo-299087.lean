import Mathlib

/-! # Lagrangian foliation for a holomorphic symplectic manifold
Source: https://mathoverflow.net/questions/299087

In the single product chart of the bidisk the polarization is given by the
fibers of the first projection. The last clause distinguishes this surface
from a holomorphic cotangent bundle of a curve: inclusion of any cotangent
fiber would give a nonconstant entire curve.
-/
namespace OMA.S_mo_299087
abbrev V := ℂ × ℂ
def disk : Set ℂ := Metric.ball 0 1
def X : Set V := disk ×ˢ disk

theorem main : IsOpen X ∧ X.Nonempty ∧
    ∃ ω : V → V [⋀^Fin 2]→L[ℂ] ℂ,
      (∀ p v w, ω p ![v,w] = v.1*w.2 - v.2*w.1) ∧ Differentiable ℂ ω ∧
      (∀ p, extDeriv ω p = 0) ∧
      (∀ p v, (∀ w, ω p ![v,w] = 0) → v = 0) ∧
      (∀ a ∈ disk, {p ∈ X | p.1 = a} = (fun z : ℂ => (a,z)) '' disk) ∧
      (∀ a z : ℂ, HasFDerivAt (fun t : ℂ => (a,t)) (ContinuousLinearMap.inr ℂ ℂ ℂ) z) ∧
      (∀ p : V, HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℂ ℂ ℂ) p) ∧
      (∀ p ∈ X, ∀ v : V, (∀ w : V, w.1 = 0 → ω p ![v,w] = 0) ↔ v.1 = 0) ∧
      (∀ f : ℂ → V, Differentiable ℂ f → Set.range f ⊆ X → ∀ z, f z = f 0) := by sorry
end OMA.S_mo_299087
