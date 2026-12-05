import Mathlib

open Filter Topology

namespace OMA.S_arxiv_2601_08195

/-!
# Does the normalized McKay conjugator select a nontrivial representation?

Jiajun Yan, arXiv:2601.08195v1,
Conjecture 1.2 and the explicit cyclic-three flow from x₁ in Section 6.2.1.

Use the paper's regular cyclic shift and its Fourier lines to identify the
three characters. Set the flow parameters a = 1 and b = 2. Along the
displayed flow, exp(c(t)/2) continuously increases from zero to infinity.
We sample it at the positive integers r = n + 1.

Write ω = exp(2πi/3). Take the unit base point (ω²/2, √3/2). Its first
coordinate is in the open sector where the eigenvalue 1 of the shift has
strictly dominant exponential growth for P = exp(ω N). Since β = 0 along
this flow, the second coordinate contributes no term to the holonomy.

The weighted shift with edge weights √(r²+1), √(r²+5), r is conjugate
by diag(1, a'/g, a'b'/g²) to r g times the regular cyclic shift, where
a' = √(1+1/r²), b' = √(1+5/r²), and g = (a'b')^(1/3).
The definition below evaluates the exponential in the Fourier basis and
divides by its dominant exponential divided by three. This scalar can be
absorbed into the normalization. Every other conjugator for the same
holonomy differs by right multiplication by a diagonal matrix, since the
diagonal R(γ₁) in Section 6.2.1 has distinct eigenvalues. The column scales
in the statement allow that freedom and arbitrary scalar normalization.

If Conjecture 1.2 holds, a choice of normalized conjugators on this flow
converges to a projector onto one of the two nontrivial Fourier lines.
-/

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

noncomputable def ω : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩

noncomputable def firstWeight (n : ℕ) := Real.sqrt (1 + ((n : ℝ) + 1)⁻¹ ^ 2)
noncomputable def secondWeight (n : ℕ) := Real.sqrt (1 + 5 * ((n : ℝ) + 1)⁻¹ ^ 2)
noncomputable def geometricWeight (n : ℕ) :=
  (firstWeight n * secondWeight n) ^ (1 / 3 : ℝ)

noncomputable def diagonal (n : ℕ) : Fin 3 → ℝ :=
  ![1, firstWeight n / geometricWeight n,
    firstWeight n * secondWeight n / geometricWeight n ^ 2]

noncomputable def rate (n : ℕ) : ℝ := ((n : ℝ) + 1) * (geometricWeight n / 2)

noncomputable def normalizedConjugator (n : ℕ) : Mat :=
  fun i j => (diagonal n i / diagonal n j : ℝ) *
    (1 + Complex.exp ((ω - 1) * rate n) * ω ^ ((3 + j.val - i.val) % 3) +
      Complex.exp ((ω ^ 2 - 1) * rate n) * ω ^ (2 * ((3 + j.val - i.val) % 3)))

def SelectsNontrivialLine (A : Mat) : Prop :=
  A ≠ 0 ∧ A * A = A ∧ ∃ χ : ℂ, χ ^ 3 = 1 ∧ χ ≠ 1 ∧
    ∀ i j : Fin 3, A (i + 1) j = χ * A i j

def cyclicThreeProjection : Prop :=
  ∃ (columnScale : ℕ → Fin 3 → ℂ) (A : Mat),
    (∀ i j : Fin 3, Tendsto (fun n => normalizedConjugator n i j * columnScale n j)
      atTop (𝓝 (A i j))) ∧ SelectsNontrivialLine A

theorem main : cyclicThreeProjection := by sorry

end OMA.S_arxiv_2601_08195
