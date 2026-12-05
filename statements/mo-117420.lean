import Mathlib

/-!
# Orbit loops of Hamiltonian circle actions

Source: https://mathoverflow.net/questions/117420 (MathOverflow question 117420, CC BY-SA).

The question: let (M, ω) be a symplectic manifold and G a compact Lie group acting on M in a
Hamiltonian way with moment map μ, assumed proper when M is noncompact. For any loop γ in G and
any point x of M, is the loop t ↦ γ(t) x contractible in M? (The asker shows this for compact M
by a gradient-flow argument and guesses it also holds for noncompact M.)

This file states the claim in the special case where G is the circle group, γ is its standard
loop, and M is an open subset U of ℂ = ℝ² with a symplectic form ω = f dx ∧ dy, f > 0 smooth.
This special case is implied by the claim of the question, so a counterexample to `main` is a
counterexample to the claim.

Reading choices:
- A smooth circle action on U is a map `ρ : ℝ → ℂ → ℂ` with `ρ 0 z = z`,
  `ρ (s + t) z = ρ s (ρ t z)`, `ρ (2π) z = z` for `z ∈ U`, mapping U into U, and smooth (C^∞)
  in `(t, z)` on `ℝ × U`; the angle `t` stands for the point `exp (i t)` of the circle.
- Its fundamental vector field is `X z = d/dt ρ t z` at `t = 0`. The action is Hamiltonian with
  moment map `μ : ℂ → ℝ` (smooth on U) if `dμ_z (v) = ω_z (X z, v)` for `z ∈ U`, where
  `ω_z (a, b) = f z * (a.re * b.im - a.im * b.re)`. (With the other sign convention one replaces
  μ by -μ, which changes nothing below.) The moment map is proper on U: for every compact
  `K ⊆ ℝ` the set `{z ∈ U | μ z ∈ K}` is compact.
- The loop `t ↦ γ(t) x` for the standard loop γ of the circle is `s ↦ ρ (2π s) x`, `s ∈ [0, 1]`.
  It is contractible in U if there is a continuous `H : [0,1] × [0,1] → U` with
  `H (0, s) = ρ (2π s) x`, `H (1, s) = x` and `H (t, 0) = H (t, 1) = x` (a loop is freely
  null-homotopic iff it is null-homotopic relative to its base point, so either reading gives
  the same notion).

Status: the answer (score 2) says no: the rotation action of the circle on the cylinder
S¹ × ℝ with ω = ds ∧ dt is Hamiltonian with the proper moment map t, and its orbits are not
contractible. We use the same example in the model U = ℂ \ {0} (which is the cylinder via polar
coordinates): `ρ t z = exp (i t) * z`, `f z = 1 / |z|^2`, `μ z = -(1/2) log |z|^2`; the orbit
of 1 is the unit circle, which is not contractible in ℂ \ {0}. The April 2024 Stack Exchange data
dump was used; later answers were not seen.

Not stated: other compact groups, other loops and higher-dimensional or non-planar symplectic
manifolds (the counterexample above refutes the general claim already), and the request for
extra conditions guaranteeing contractibility.
-/

open Set

namespace OMA.S_mo_117420

/-- `ρ` is a smooth action of the circle (angles `t`, period `2π`) on the open set `U`. -/
def IsCircleAction (U : Set ℂ) (ρ : ℝ → ℂ → ℂ) : Prop :=
  (∀ z ∈ U, ρ 0 z = z) ∧ (∀ s t : ℝ, ∀ z ∈ U, ρ (s + t) z = ρ s (ρ t z)) ∧
    (∀ z ∈ U, ρ (2 * Real.pi) z = z) ∧ (∀ t : ℝ, ∀ z ∈ U, ρ t z ∈ U) ∧
    ContDiffOn ℝ ⊤ (fun q : ℝ × ℂ => ρ q.1 q.2) (univ ×ˢ U)

/-- The action `ρ` is Hamiltonian for the symplectic form `f dx ∧ dy` on `U`, with moment map
`μ`, and `μ` is proper on `U`. -/
def IsHamiltonianProper (U : Set ℂ) (f : ℂ → ℝ) (ρ : ℝ → ℂ → ℂ) (μ : ℂ → ℝ) : Prop :=
  ContDiffOn ℝ ⊤ μ U ∧
    (∀ z ∈ U, ∀ v : ℂ, fderiv ℝ μ z v =
      f z * ((deriv (fun t : ℝ => ρ t z) 0).re * v.im - (deriv (fun t : ℝ => ρ t z) 0).im * v.re)) ∧
    ∀ K : Set ℝ, IsCompact K → IsCompact {z | z ∈ U ∧ μ z ∈ K}

/-- The loop `s ↦ ρ (2π s) x`, `s ∈ [0,1]`, is contractible in `U` (based at `x`). -/
def LoopContractible (U : Set ℂ) (ρ : ℝ → ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ H : ℝ × ℝ → ℂ, ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧ MapsTo H (Icc 0 1 ×ˢ Icc 0 1) U ∧
    (∀ s ∈ Icc (0 : ℝ) 1, H (0, s) = ρ (2 * Real.pi * s) x) ∧ (∀ s ∈ Icc (0 : ℝ) 1, H (1, s) = x) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, H (t, 0) = x ∧ H (t, 1) = x

/-- For every Hamiltonian circle action with proper moment map on an open subset `U` of `ℂ`
with a symplectic form `f dx ∧ dy` (`f > 0` smooth), every orbit loop is contractible in `U`. -/
theorem main : ∀ U : Set ℂ, IsOpen U → ∀ f : ℂ → ℝ, ContDiffOn ℝ ⊤ f U → (∀ z ∈ U, 0 < f z) →
    ∀ ρ : ℝ → ℂ → ℂ, IsCircleAction U ρ → ∀ μ : ℂ → ℝ, IsHamiltonianProper U f ρ μ →
      ∀ x ∈ U, LoopContractible U ρ x := by
  sorry

end OMA.S_mo_117420
