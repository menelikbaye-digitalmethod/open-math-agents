import Mathlib

/-!
# MathOverflow 365164: Proving the exponential decay of Green's function for the lattice $-\Delta+p$

Source: https://mathoverflow.net/questions/365164
Credit: @YevhenDiachenko0

The post defines, for `p > 0`, the Green function of the discrete Klein-Gordon operator on `ℤ^d`
by (1): `G(x-y) = ∫_{[-π,π]^d} d^dk/(2π)^d e^{ik·(x-y)} / (γ(k)+p)`, `γ(k) = 2 ∑_j (1 - cos k_j)`,
and asks whether the exponential decay estimate (2) holds, with positive constants `K`, `α`
and the sup norm `‖x-y‖_∞` (here the norm of `Fin d → ℤ`, which is the sup norm).
The displayed formula (2) reads `G(x-y) ≤ K e^{α‖x-y‖_∞}` (a sign slip: as written it is not a
decay statement), so `main` states both readings at once: the decay bound with `e^{-α‖x-y‖}`
and the literal bound with `e^{+α‖x-y‖}`, for the same constants. `G` is defined as a complex
integral (set integral over the box with Lebesgue measure); `main` also states that it is real
(imaginary part zero) and bounds its absolute value, which is stronger than the one-sided
bound `G ≤ ...`. Every `d : ℕ` is allowed (for `d = 0` the lattice is a point).
-/

namespace OMA.S_mo_365164

/-- `γ(k) = 2 ∑_j (1 - cos k_j)`. -/
noncomputable def gam {d : ℕ} (k : Fin d → ℝ) : ℝ := 2 * ∑ j, (1 - Real.cos (k j))

/-- The Green function (1) of `-Δ + p` on `ℤ^d`, as a complex number:
`G(z) = ∫_{[-π,π]^d} e^{i k·z} / (γ(k) + p) d^d k / (2π)^d`. -/
noncomputable def G (d : ℕ) (p : ℝ) (z : Fin d → ℤ) : ℂ :=
  ∫ k in Set.pi Set.univ (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi),
    Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) / ((gam k + p : ℝ) : ℂ)
      / (((2 * Real.pi) ^ d : ℝ) : ℂ)

theorem main : ∀ (d : ℕ) (p : ℝ), 0 < p → ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
    ∀ x y : Fin d → ℤ,
      (G d p (x - y)).im = 0 ∧
      ‖G d p (x - y)‖ ≤ K * Real.exp (-α * ‖x - y‖) ∧
      ‖G d p (x - y)‖ ≤ K * Real.exp (α * ‖x - y‖) := by
  sorry

end OMA.S_mo_365164
