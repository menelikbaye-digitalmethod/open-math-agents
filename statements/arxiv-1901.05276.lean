import Mathlib

/-!
# A lower bound for the real part of λ z exp(e^(-z)/z) in a right half-plane

Source: https://arxiv.org/abs/1901.05276, Lemma 5.2 (Vasiliki Evdoridou, David Martí-Pete and
David J. Sixsmith, "Spiders' webs in the punctured plane")

For a real parameter λ, let f_λ be the transcendental self-map of the punctured plane given by
f_λ(z) = λ z exp(e^(-z) / z). The lemma says that if λ ≥ 2, then
Re f_λ(z) ≥ 0.7 λ Re z for every complex z with Re z ≥ 2.

Modelling notes: f_λ is written with `Complex.exp` on all of ℂ; the hypothesis Re z ≥ 2 keeps z
away from 0, so the junk value of division by zero plays no role. Only the inequality of
Lemma 5.2 is stated; its consequence about a Baker domain, and the open questions of the paper,
are not what is formalized here.
-/

namespace OMA.S_arxiv_1901_05276

/-- The map f_λ(z) = λ z exp(e^(-z) / z) of the paper (Theorem 1.5 and Section 5). -/
noncomputable def f (lam : ℝ) (z : ℂ) : ℂ :=
  (lam : ℂ) * z * Complex.exp (Complex.exp (-z) / z)

theorem main : ∀ (lam : ℝ) (z : ℂ), 2 ≤ lam → 2 ≤ z.re →
    0.7 * lam * z.re ≤ (f lam z).re := by
  sorry

end OMA.S_arxiv_1901_05276
