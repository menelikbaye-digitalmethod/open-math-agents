import Mathlib

/-!
# Vanishing of the antisymmetric coefficient for a quadratic spray term

Zuhuan Jia and Benling Li,
*Pontrjagin Classes of Locally Spherically Symmetric Projectively Affine Sprays*,
equation (3.24) and its vanishing in the proof of Proposition 3.4.
https://arxiv.org/abs/2610.36841

The coefficient in equation (3.24) is written using the partial derivatives
of B in the radial variable r and the angular variable s. It vanishes when
B(r, s) = f(r)s² + h(r), the form established by Lemma 3.3 for the projectively
affine case.
-/

namespace OMA.S_arxiv_2610_36841

noncomputable def antisymmetricCoeff
    (B : ℝ → ℝ → ℝ) (n : ℕ) (r s ρ xk xl yk yl : ℝ) : ℝ :=
  let Bs := fun r => deriv (B r)
  let Bss := fun r => deriv (Bs r)
  let Bsss := deriv (Bss r) s
  let Brs := deriv (fun u => Bs u s) r
  let Brss := deriv (fun u => Bss u s) r
  let prefactor := -(r - s ^ 2) * (xl * yk - xk * yl) / (((n : ℝ) + 1) * ρ)
  prefactor *
    ((2 * r * B r s - 2 * s ^ 2 * B r s - 1) * Bsss -
      2 * s * Brss - 6 * s * B r s * Bss r s + 2 * Brs + 6 * B r s * Bs r s)

theorem main : ∀ (f h : ℝ → ℝ) (n : ℕ) (r s ρ xk xl yk yl : ℝ),
    2 ≤ n → 0 < ρ → DifferentiableAt ℝ f r → DifferentiableAt ℝ h r →
    antisymmetricCoeff (fun u v => f u * v ^ 2 + h u) n r s ρ xk xl yk yl = 0 := by
  sorry

end OMA.S_arxiv_2610_36841
