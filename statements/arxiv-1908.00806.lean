import Mathlib

/-!
# Gaussian conjugation for type A difference operators

Philippe Di Francesco and Rinat Kedem, *Macdonald operators and quantum Q-systems
for classical types*, Theorem 3.5, equation (3.6).
https://arxiv.org/abs/1908.00806

We use logarithmic coordinates h and z for q and x, so each q-shift adds h
to a coordinate. The Gaussian uses the squared logarithm from equation (2.8)
of the source cited by Theorem 3.5 (https://arxiv.org/abs/1704.00154);
the square is missing in equation (1.2) of this preprint.
The finite sum defining M is equation (3.4) on the logarithmic cover.
-/

namespace OMA.S_arxiv_1908_00806

open scoped BigOperators

noncomputable def shift {N : ℕ} (h : ℂ) (I : Finset (Fin N)) (z : Fin N → ℂ) :
    Fin N → ℂ :=
  fun i => z i + if i ∈ I then h else 0

noncomputable def gaussianExponent {N : ℕ} (h : ℂ) (z : Fin N → ℂ) : ℂ :=
  ∑ i, z i ^ 2 / (2 * h)

noncomputable def gaussian {N : ℕ} (h : ℂ) (z : Fin N → ℂ) : ℂ :=
  Complex.exp (gaussianExponent h z)

noncomputable def weight {N : ℕ} (z : Fin N → ℂ) (I : Finset (Fin N)) : ℂ :=
  ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, Complex.exp (z i) / (Complex.exp (z i) - Complex.exp (z j))

noncomputable def differenceOp {N : ℕ} (h : ℂ) (a : ℕ) (k : ℤ)
    (f : (Fin N → ℂ) → ℂ) (z : Fin N → ℂ) : ℂ :=
  ∑ I ∈ Finset.univ.powersetCard a,
    (∏ i ∈ I, Complex.exp (z i)) ^ k * weight z I * f (shift h I z)

theorem main : ∀ {N : ℕ} (h : ℂ) (_ : h ≠ 0) (a : ℕ) (_ : 1 ≤ a) (_ : a ≤ N)
    (k : ℤ) (f : (Fin N → ℂ) → ℂ) (z : Fin N → ℂ),
    differenceOp h a k f z =
      Complex.exp (-(a : ℂ) * (k : ℂ) * h / 2) * gaussian h z ^ (-k) *
        differenceOp h a 0 (fun y => gaussian h y ^ k * f y) z := by
  sorry

end OMA.S_arxiv_1908_00806
