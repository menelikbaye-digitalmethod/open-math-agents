import Mathlib

/-!
# Multivariable Weighted shift and subnormality

Source: https://mathoverflow.net/questions/239804
Credit: @xor2k

The question (MathOverflow 239804) reads:
  Let B^m denote the Euclidean ball in C^m. Does there exist a Reinhardt measure mu supported on
  the boundary of B^m, the boundary of the ball, so that the Hilbert space H^2(mu), closure of
  all the polynomials in m variables in L^2(mu), becomes a Reproducing Kernel Hilbert space with
  kernel K having the following property K(0,0)=1 and
  d_{z_i} dbar_{z_j} (K(z,z))|_{z=0} = delta_{i,j}?
  I know the answer in the m=1 case. The usual Hardy space with Szego kernel
  S(z,w) = 1/(1 - z wbar) serves the purpose. [...] But in general, when m > 1, the kernel for
  the Hardy space is of the form K(z,w) = 1/(1 - <z,w>)^m. But here in this case, we have
  d_{z_i} dbar_{z_j} (K(z,z))|_{z=0} = m delta_{i,j}. But if we consider the Kernel function
  K(z,w) = 1/(1 - <z,w>), then the problem is that it doesn't arise from any measure supported
  on the boundary of B^m. At this point I am stuck.

What is stated: `main` is the existence statement for the open case m > 1 (there are m >= 2 and
such a measure). The answer is NO for every m >= 2, so `main` is false and the proof file is a
disproof; the negation of `main` says that for no m >= 2 such a measure exists. The case m = 1,
which the asker settles (Hardy space of the circle), and the side remark that for m = 1 this is
the only measure are not stated.

Why it fails (short form): by the invariance the monomials are orthogonal in L^2(mu), so
K(z,z) is the sum over alpha of |z^alpha|^2 / ||z^alpha||^2; K(0,0) = 1 gives mu(sphere) = 1,
the diagonal derivative conditions give that the integral of |z_i|^2 is 1 for each i, and the
|z_i|^2 add up to 1 on the sphere, so m = 1.

Reading choices (each hypothesis of `main` next to the words of the post):
* `E m` is C^m with the Euclidean norm; B^m is the open unit ball `Metric.ball 0 1` and its
  boundary is `Metric.sphere 0 1`.
* measure: a Borel measure on C^m that is finite (`IsFiniteMeasure`; the post speaks of the
  polynomials as elements of L^2(mu), which presupposes that the constant 1 is square
  integrable) and supported on the sphere in the sense that the complement of the sphere has
  measure zero.
* Reinhardt measure (`IsReinhardt`): invariant under every rotation of the coordinates
  z -> (theta_1 z_1, ..., theta_m z_m) with |theta_i| = 1, as a push-forward.
* H^2(mu) (`H2`): the closure, in the Hilbert space `Lp ℂ 2 μ`, of the set of classes that are
  almost everywhere equal to a polynomial function.
* becomes a Reproducing Kernel Hilbert space with kernel K (`IsKernel`): the points are the
  points of the ball B^m (the post evaluates K at 0, which is not on the sphere). For every
  point w of the open ball there is an element k w of H^2(mu) that reproduces the value at w
  of every polynomial, <p, k w> = p(w) (so evaluation at w is well defined and bounded on the
  polynomials), and K(z,w) = <k w, k z>, which is the value at z of the element k w. Mathlib's
  inner product is conjugate linear in its FIRST argument, so <p, k w> of the usual convention
  is `inner ℂ (k w) p`, and K(z,w) is `inner ℂ (k z) (k w)`. Since k w lies in the closure of
  the polynomials it is unique, so K is determined on the ball by mu. Nothing more is required
  (for instance not that an element of H^2(mu) is determined by its values on the ball); fewer
  requirements make the nonexistence stronger.
* the derivative condition: z -> K(z,z) is a function on C^m, and `dz i`, `dzbar j` are the
  operators d/dz_i = (d/dx_i - i d/dy_i)/2 and d/dzbar_j = (d/dx_j + i d/dy_j)/2 built from the
  partial derivatives, where d/dx_i and d/dy_i are the derivatives along the real lines in the
  directions e_i and i e_i (`lineDeriv ℝ`). Mathlib's derivative of a function that is not
  differentiable is 0; the disproof does not use this convention (it shows that K(z,z) is
  given by a convergent power series in |z_i|^2 on each coordinate disc and computes the true
  derivatives). The kernel conditions are stated as such; they are not replaced by their
  consequences for the moments of mu.
-/

namespace OMA.S_mo_239804

open MeasureTheory

/-- `ℂ^m` with the Euclidean norm. -/
abbrev E (m : ℕ) : Type := EuclideanSpace ℂ (Fin m)

/-- A polynomial in `m` variables as a function on `ℂ^m`. -/
noncomputable def polyFun {m : ℕ} (p : MvPolynomial (Fin m) ℂ) (z : E m) : ℂ :=
  MvPolynomial.eval (fun i => z i) p

/-- Reinhardt measure: invariant under all rotations `z ↦ (θ_1 z_1, ..., θ_m z_m)`, `|θ_i| = 1`. -/
def IsReinhardt {m : ℕ} (μ : Measure (E m)) : Prop :=
  ∀ θ : Fin m → ℂ, (∀ i, ‖θ i‖ = 1) →
    μ.map (fun z : E m => WithLp.toLp 2 (fun i => θ i * z i)) = μ

/-- `H²(μ)`: the closure in `L²(μ)` of the polynomials (of their classes). -/
def H2 {m : ℕ} (μ : Measure (E m)) : Set (Lp ℂ 2 μ) :=
  closure {f | ∃ p : MvPolynomial (Fin m) ℂ, ⇑f =ᵐ[μ] polyFun p}

/-- `H²(μ)` is a reproducing kernel Hilbert space on the open unit ball with kernel `K`: every
point `w` of the ball has an element `k w` of `H²(μ)` with `⟨p, k w⟩ = p(w)` for all polynomials
`p`, and `K(z,w) = ⟨k w, k z⟩` (Mathlib's `inner` is conjugate linear in the first argument). -/
def IsKernel {m : ℕ} (μ : Measure (E m)) (K : E m → E m → ℂ) : Prop :=
  ∃ k : E m → Lp ℂ 2 μ,
    (∀ w ∈ Metric.ball (0 : E m) 1, k w ∈ H2 μ ∧
      ∀ (p : MvPolynomial (Fin m) ℂ) (f : Lp ℂ 2 μ), ⇑f =ᵐ[μ] polyFun p →
        inner ℂ (k w) f = polyFun p w) ∧
    ∀ z ∈ Metric.ball (0 : E m) 1, ∀ w ∈ Metric.ball (0 : E m) 1, K z w = inner ℂ (k z) (k w)

/-- `∂/∂z_i = (∂/∂x_i - i ∂/∂y_i) / 2`, with `∂/∂x_i` and `∂/∂y_i` the derivatives along the
real lines in the directions `e_i` and `i e_i`. -/
noncomputable def dz {m : ℕ} (i : Fin m) (h : E m → ℂ) (z : E m) : ℂ :=
  (lineDeriv ℝ h z (EuclideanSpace.single i 1) -
    Complex.I * lineDeriv ℝ h z (EuclideanSpace.single i Complex.I)) / 2

/-- `∂/∂z̄_j = (∂/∂x_j + i ∂/∂y_j) / 2`. -/
noncomputable def dzbar {m : ℕ} (j : Fin m) (h : E m → ℂ) (z : E m) : ℂ :=
  (lineDeriv ℝ h z (EuclideanSpace.single j 1) +
    Complex.I * lineDeriv ℝ h z (EuclideanSpace.single j Complex.I)) / 2

/-- For some `m > 1` there is a Reinhardt measure `μ` supported on the unit sphere of `ℂ^m` such
that `H²(μ)` is a reproducing kernel Hilbert space with a kernel `K` with `K(0,0) = 1` and
`∂_{z_i} ∂̄_{z_j} K(z,z)|_{z=0} = δ_{ij}`. (This is false: the proof file is a disproof.) -/
theorem main : ∃ m : ℕ, 2 ≤ m ∧ ∃ μ : Measure (E m), IsFiniteMeasure μ ∧
    μ (Metric.sphere (0 : E m) 1)ᶜ = 0 ∧ IsReinhardt μ ∧
    ∃ K : E m → E m → ℂ, IsKernel μ K ∧ K 0 0 = 1 ∧
      ∀ i j : Fin m, dz i (dzbar j fun z => K z z) 0 = if i = j then 1 else 0 := by
  sorry

end OMA.S_mo_239804
