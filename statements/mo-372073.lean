import Mathlib
/-! # Branch divisor of this map
https://mathoverflow.net/questions/372073

We use the four standard affine charts of the target ruled surface. Normalize either direction coordinate to 1, and write `a` for the other. In the fibre use either `t₀` or the plane coordinate corresponding to the normalized direction as denominator, and write `t` for the ratio. On each inverse-image chart the corresponding ratios on Y are `z` (other x-coordinate), `w` (last x-coordinate), and `s` (fibre ratio): the chart equation is `w^n=1+z^n` by proportionality, and the map is `(z^n,s^n)`. The reduced branch locus is the image of the points with nonzero tangent kernel (smooth complex surfaces). In coordinates its tangent-kernel equations are the linearized chart equation and the two zero output derivatives. The same chart computation applies with either choice of each denominator. `a=0` gives l₁ or l₂, `1+a=0` gives l₃, and `t=0` gives E or l₄ according to the fibre chart. -/
namespace OMA.S_mo_372073

def D (n : ℕ) (x u : ℂ) : ℂ := (n : ℂ) * x^(n-1) * u

def BranchOnChart (n : ℕ) (a t : ℂ) : Prop :=
  ∃ z w s : ℂ, w^n = 1 + z^n ∧ z^n = a ∧ s^n = t ∧
    ∃ u v h : ℂ, (u ≠ 0 ∨ v ≠ 0 ∨ h ≠ 0) ∧ D n w v = D n z u ∧ D n z u = 0 ∧ D n s h = 0

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ a t : ℂ,
  BranchOnChart n a t ↔ a = 0 ∨ 1 + a = 0 ∨ t = 0 := by sorry
end OMA.S_mo_372073
