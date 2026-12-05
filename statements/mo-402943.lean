import Mathlib

/-! # A problem involving a highly non linear system of PDE
https://mathoverflow.net/questions/402943

We read the occurrences of `∂u₁` in the denominators in (a) and (b) as
`∂x₁`, as in (c). We make the time variable of (a) explicit: at each time
`u` is a map from three-space to three-space. The point condition is a
prescribed value `v` at `p = x₀`; we require it even at every time.
-/

namespace OMA.S_mo_402943

abbrev V := Fin 3 → ℝ
abbrev Field := ℝ × V → V

noncomputable def D (i : Fin 3) (f : ℝ × V → ℝ) (z : ℝ × V) : ℝ :=
  deriv (fun h : ℝ => f (z.1, z.2 + Pi.single i h)) 0

def Sol (μ : ℝ) (p v : V) (u : Field) : Prop :=
  ContDiff ℝ ⊤ u ∧ (∀ t : ℝ, u (t, p) = v) ∧ ∀ z : ℝ × V,
  (deriv (fun t => ∑ i, (u (t, z.2) i)^2) z.1 =
    μ * ∑ i, u z i * D i (D i (fun y => u y i)) z) ∧
  (0 = ∑ i, D i (fun y => u y i) z) ∧
  (0 = u z 0 * (u z 1 * D 2 (fun y => u y 2) z - u z 2 * D 1 (fun y => u y 1) z) +
       u z 1 * (u z 0 * D 2 (fun y => u y 2) z - u z 2 * D 0 (fun y => u y 0) z) +
       u z 2 * (u z 0 * D 1 (fun y => u y 1) z - u z 1 * D 0 (fun y => u y 0) z))

/-- For any coefficient and any prescribed point value, there are distinct solutions. -/
theorem main : ∀ (μ : ℝ) (p v : V), ∃ u w : Field, Sol μ p v u ∧ Sol μ p v w ∧ u ≠ w := by
  sorry

end OMA.S_mo_402943
