import Mathlib

/-! # Lefschetz hyperplane section theorem for connections
https://mathoverflow.net/questions/129814 -/

namespace OMA.S_mo_129814

/-- Global horizontal sections for the logarithmic connection on `O(1)` on
projective space given in the chart `x_k ≠ 0`, with frame `x_k`, by
`d - (1/2) dlog (Q / x_k²)`. The local formulas glue by the change of frame for
`O(1)` and are flat since the logarithmic one-form is closed. These are regular
singular connections, with logarithmic poles along the support of the quadratic
divisor. In particular `dlog (u²) = 2 dlog u` is logarithmic along `u = 0`.
The sections of `O(1)` are homogeneous linear forms, with coefficients `s`.
In chart `k` the horizontal equation is `2 (Q/x_k²) d(s/x_k) -
(s/x_k) d(Q/x_k²) = 0`. Clearing denominators on the cone gives the equations
below: the homogeneous one-form `2 Q ds - s dQ` pulls back to zero on the
charts precisely when it is zero, since its contraction with the Euler field
is zero by homogeneity. These horizontal sections compute degree-zero
hypercohomology of the logarithmic de Rham complex, which starts in degree zero. -/
def horizontal {n : ℕ} (Q : MvPolynomial (Fin n) ℂ)
    (s : Fin n → ℂ) : Prop :=
  ∀ i, 2 * Q * MvPolynomial.C (s i) =
    (∑ k, MvPolynomial.C (s k) * MvPolynomial.X k) * MvPolynomial.pderiv i Q

/-- A necessary special case of the proposed isomorphism, stated as surjectivity
in degree `0 = dim ℙ² - 2`, for a smooth conic and the coordinate line `Z = 0`.
The Jacobian condition gives a smooth (hence normal crossings) divisor in `ℙ²`.
The nonzero restricted equation is exactly the proper-intersection condition
for this single-component divisor; tangency is not excluded. On the line the
pulled-back formula uses the restricted quadratic `q`, including its
multiplicity; logarithmic forms are taken along the reduced support. Restriction
of the bundle sections is substitution `Z = 0`, i.e. keeping the first two
coefficients. Failure of this special case disproves the original assertion. -/
theorem main :
    ∀ (Q : MvPolynomial (Fin 3) ℂ), Q.IsHomogeneous 2 →
      (∀ v : Fin 3 → ℂ, v ≠ 0 → MvPolynomial.eval v Q = 0 →
        ∃ i, MvPolynomial.eval v (MvPolynomial.pderiv i Q) ≠ 0) →
      let q : MvPolynomial (Fin 2) ℂ := MvPolynomial.eval₂Hom MvPolynomial.C
        ![MvPolynomial.X 0, MvPolynomial.X 1, 0] Q
      q ≠ 0 →
      ∀ t : Fin 2 → ℂ, horizontal q t →
        ∃ s : Fin 3 → ℂ, horizontal Q s ∧ s 0 = t 0 ∧ s 1 = t 1 := by
  sorry

end OMA.S_mo_129814
