import Mathlib
/-! # Geodesics on a minimal surface are Torsionless?
Source: https://mathoverflow.net/questions/271255

We test the universal claim on global conformal harmonic immersions (minimal
surface parametrizations) and affinely parametrized geodesics `u ↦ X u 0`.
The vanishing of the scalar triple product of the first three derivatives
is the numerator criterion for vanishing Frenet torsion; a nonzero numerator
also guarantees that the Frenet torsion is defined. This subclass suffices to
refute the universal claim. -/
namespace OMA.S_mo_271255
abbrev V := Fin 3 → ℝ
noncomputable def du (X : ℝ → ℝ → V) (u v : ℝ) : V := fun i => deriv (fun s => X s v i) u
noncomputable def dv (X : ℝ → ℝ → V) (u v : ℝ) : V := fun i => deriv (fun s => X u s i) v
def dot (a b : V) := a 0*b 0+a 1*b 1+a 2*b 2
def triple (a b c : V) := a 0*(b 1*c 2-b 2*c 1)+a 1*(b 2*c 0-b 0*c 2)+a 2*(b 0*c 1-b 1*c 0)
theorem main : ∀ X : ℝ → ℝ → V, (∀ i, ContDiff ℝ ⊤ (fun p : ℝ × ℝ => X p.1 p.2 i)) →
 (∀ u v, dot (du X u v) (dv X u v) = 0 ∧ dot (du X u v) (du X u v) = dot (dv X u v) (dv X u v) ∧ 0 < dot (du X u v) (du X u v) ∧ ∀ i, du (du X) u v i + dv (dv X) u v i = 0) →
 (∀ u, dot (du (du X) u 0) (du X u 0) = 0 ∧ dot (du (du X) u 0) (dv X u 0) = 0) → ∀ u, triple (du X u 0) (du (du X) u 0) (du (du (du X)) u 0) = 0 := by sorry
end OMA.S_mo_271255
