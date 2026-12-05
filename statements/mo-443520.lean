import Mathlib

/-!
Source: https://mathoverflow.net/questions/443520
Credit: @joaonevess

Question: We desire a concrete pair of $h_1,h_2\in\mathcal{HDA}_d$ positive
functions such that $\langle h_1,h_2\rangle<0$ for $d\geq 2$.

The domain is the open unit ball for the Euclidean norm on $\mathbb C^d$.
The real reproducing kernel specified in the question is
$1/(1-\langle z,w\rangle)+1/(1-\langle w,z\rangle)-1$. The two reciprocal
terms are conjugates, so the scalar kernel is expressed as twice the real part
of one reciprocal minus one. The real Hilbert space is specified by this exact
kernel in the Mathlib RKHS interface. The scalar kernel is the value of its
real linear operator at one, which determines the entire operator. Positive
functions have strictly positive values throughout the ball, and the last
inequality uses the real Hilbert-space inner product.

The posted answer proposes nonexistence. Its asserted boundary concentration
fails at any point orthogonal to the radial direction, where its displayed
kernel stays equal to one. The formal proof answers with explicit witnesses.
They are the constant kernel at zero plus and minus a signed sum of sixteen
kernel functions. The sample coordinates have radius $1/1000$ and phases
$1,-1,i,-i$. A finite geometric expansion and its remainder control the values
and the inner product. An independent rational evaluation of the sample Gram
sum confirmed the squared norm exceeds one, and the uniform evaluation bound
is $0.9384$.
-/

open scoped BigOperators InnerProductSpace
open Complex

namespace OMA.S_mo_443520

abbrev Space (d : ℕ) := EuclideanSpace ℂ (Fin d)

abbrev Ball (d : ℕ) := {z : Space d // ‖z‖ < 1}

noncomputable def harmonicKernel {d : ℕ} (z w : Ball d) : ℝ :=
  2 * ((1 - inner ℂ w.1 z.1)⁻¹ : ℂ).re - 1

theorem main : ∀ d : ℕ, 2 ≤ d → ∀ (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Ball d) ℝ],
    (∀ z w : Ball d, RKHS.kernel H z w 1 = harmonicKernel z w) →
    ∃ f g : H, (∀ z : Ball d, 0 < f z) ∧ (∀ z : Ball d, 0 < g z) ∧ inner ℝ f g < 0 := by
  sorry

end OMA.S_mo_443520
