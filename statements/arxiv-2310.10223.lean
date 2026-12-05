import Mathlib

/-!
# Two polynomial identities on the affine cone over the Cayley plane

Source: https://arxiv.org/abs/2310.10223 (Oliver Daisey, Tom Ducat, A Laurent Phenomenon for the
Cayley Plane, Section 5: the equations of Section 5.1, the computation of y₂y₃ in Section 5.2
(Finding the exchange polynomials) and the footnote to Theorem 5.4)

The Cayley plane `𝒱₆ ⊂ ℙ²⁶` has spinor coordinates `a_i, x_i` (`i ∈ ℤ/12ℤ`) and `z_k` (`k ∈ ℤ/3ℤ`),
and the paper gives one representative of each of the three orbits of its equations:

> x_1x_6=a_6x_3 + a_1z_2 +a_8x_4+a_3a_{11}, (a)
> x_1x_5= x_3z_3 - a_3x_2 - a_{10}x_4 +a_1a_{12}, (b)
> z_1z_2= x_3x_9 + x_6x_{12} + a_2a_8 + a_5a_{11}. (c)

It then sets `y_i := x_iz_i-a_ix_{i-1}-a_{i+7}x_{i+1}` for `i ∈ ℤ/12ℤ` and states:

> by manipulations with the equations of types (a), (b), (c), we can write the product $y_2y_3$ as a
> positive sum of monomials in terms of the frozen coefficients and $x_1$, $x_2$, $x_3$, $x_4$.
> Indeed we get
> y_2y_3 = (x_2z_2 - a_2x_1 - a_9x_3)(x_3z_3 - a_3x_2 - a_{10}x_4)
>  = x_1x_4(a_5 x_2 + a_7x_3 + a_2a_{10}) + a_{12}x_3(a_4x_1 + a_1a_9)
>    + a_{12}x_2(a_6x_3 + a_8x_4 + a_3a_{11}).

and, in Theorem 5.4, defines the cluster variable `u_1` by
`x_1x_5x_9 = u_1 + a_4a_5x_1 + a_8a_9x_5 + a_{12}a_1x_9 + a_1a_5a_9 + a_4a_8a_{12}`, with the footnote:

> It is clear from the equation that $u_1$ is invariant under the shift $i\mapsto i+4$ for
> $i\in \ZZ/12\ZZ$, but in fact, as a consequence of the other relations, it turns out that it is
> invariant under $i\mapsto i+2$ too.

What is stated: for every point `(a, x, z) ∈ ℂ²⁷` satisfying all rotations `i ↦ i + k` of the
equations (a), (b), (c) (i.e. every point of the affine cone over `𝒱₆`; the rotations already give
12, 12 and 3 distinct equations, which are the three orbits of 27 equations listed in the paper),
(1) the displayed identity for `y₂y₃` holds, and (2) the expression defining `u₁` takes the same
value after shifting every index by 2.

Conventions: the coordinates are functions `a x : ℤ → ℂ` that are 12-periodic and `z : ℤ → ℂ` that
is 3-periodic (`Function.Periodic`), so `a i`, `x i` depend only on `i mod 12` and `z i` only on
`i mod 3` (as in the paper, where `z_i` for `i ∈ ℤ/12ℤ` means `z_{i mod 3}`); `a 12 = a 0` is `a₁₂`.
The equations are imposed with all their indices shifted by an arbitrary `i : ℤ`.
`y a x z i` is `y_i`; `u a x k` is the right hand side `x_1x_5x_9 − a_4a_5x_1 − … − a_4a_8a_{12}`
with every index shifted by `k`, so `u a x 0 = u₁` and `u a x 2` is its shift by `i ↦ i + 2`.
-/

namespace OMA.S_arxiv_2310_10223

/-- `y_i = x_i z_i − a_i x_{i−1} − a_{i+7} x_{i+1}`. -/
def y (a x z : ℤ → ℂ) (i : ℤ) : ℂ := x i * z i - a i * x (i - 1) - a (i + 7) * x (i + 1)

/-- `x_1x_5x_9 − a_4a_5x_1 − a_8a_9x_5 − a_{12}a_1x_9 − a_1a_5a_9 − a_4a_8a_{12}` with every index
shifted by `k` (so `k = 0` gives `u₁`). -/
def u (a x : ℤ → ℂ) (k : ℤ) : ℂ :=
  x (k + 1) * x (k + 5) * x (k + 9) - a (k + 4) * a (k + 5) * x (k + 1)
    - a (k + 8) * a (k + 9) * x (k + 5) - a (k + 12) * a (k + 1) * x (k + 9)
    - a (k + 1) * a (k + 5) * a (k + 9) - a (k + 4) * a (k + 8) * a (k + 12)

theorem main : ∀ (a x z : ℤ → ℂ), Function.Periodic a 12 → Function.Periodic x 12 →
    Function.Periodic z 3 →
    (∀ i, x (i + 1) * x (i + 6) =
      a (i + 6) * x (i + 3) + a (i + 1) * z (i + 2) + a (i + 8) * x (i + 4) + a (i + 3) * a (i + 11)) →
    (∀ i, x (i + 1) * x (i + 5) =
      x (i + 3) * z (i + 3) - a (i + 3) * x (i + 2) - a (i + 10) * x (i + 4) + a (i + 1) * a (i + 12)) →
    (∀ i, z (i + 1) * z (i + 2) =
      x (i + 3) * x (i + 9) + x (i + 6) * x (i + 12) + a (i + 2) * a (i + 8) + a (i + 5) * a (i + 11)) →
    y a x z 2 * y a x z 3 = x 1 * x 4 * (a 5 * x 2 + a 7 * x 3 + a 2 * a 10)
        + a 12 * x 3 * (a 4 * x 1 + a 1 * a 9) + a 12 * x 2 * (a 6 * x 3 + a 8 * x 4 + a 3 * a 11) ∧
      u a x 2 = u a x 0 := by
  sorry

end OMA.S_arxiv_2310_10223
