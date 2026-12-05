import Mathlib

/-!
# Two preliminaries for L²-equicontinuity of the derivative NLS flow

Source: https://arxiv.org/abs/2101.12274, Lemma 3.3 and Lemma 3.2 (Rowan Killip, Maria Ntekoume
and Monica Vişan, "On the well-posedness problem for the derivative nonlinear Schrödinger
equation")

Lemma 3.3. Given C > 0 and 0 < ε < π, let R be the set of complex z with |Re z| ≤ C and
0 < Im z < 2π - ε. Then for all z, w in R,
  |Im (z - w)| ≤ (π e^C / sin(ε/2)) |e^w - e^z|.
This is the first conjunct of `main`, stated exactly as in the paper.

Lemma 3.2 says that a trace class operator A satisfies
  |det(1 + A) - exp(tr A)| ≤ (1/2) ‖A‖₂² exp(‖A‖₁),
with the Hilbert-Schmidt and trace norms on the right. Mathlib has neither Fredholm determinants
nor Schatten norms, so the second conjunct of `main` is NOT the literal lemma: it is the
eigenvalue inequality to which the paper's proof reduces it (after Weyl's inequalities), stated for
a finite family l of complex numbers playing the role of the non-zero eigenvalues of A:
  |∏ (1 + l i) - exp(∑ l i)| ≤ (1/2) (∑ |l i|²) exp(∑ |l i|).

Modelling notes: both results are auxiliary lemmas proved in Section 3 of the paper and used in
the proof of its Theorem 1.3. The paper's main theorems (equicontinuity and well-posedness for the
derivative nonlinear Schrödinger equation) and its equicontinuity conjecture for mass at least 4π
are not what is stated here.
-/

namespace OMA.S_arxiv_2101_12274

/-- The region R of (3.5): complex numbers z with |Re z| ≤ C and 0 < Im z < 2π - ε. -/
def region (C ε : ℝ) : Set ℂ :=
  {z : ℂ | |z.re| ≤ C ∧ 0 < z.im ∧ z.im < 2 * Real.pi - ε}

theorem main :
    (∀ C ε : ℝ, 0 < C → 0 < ε → ε < Real.pi → ∀ z ∈ region C ε, ∀ w ∈ region C ε,
      |(z - w).im| ≤
        Real.pi * Real.exp C / Real.sin (ε / 2) * ‖Complex.exp w - Complex.exp z‖) ∧
    (∀ (n : ℕ) (l : Fin n → ℂ),
      ‖∏ i, (1 + l i) - Complex.exp (∑ i, l i)‖ ≤
        1 / 2 * (∑ i, ‖l i‖ ^ 2) * Real.exp (∑ i, ‖l i‖)) := by
  sorry

end OMA.S_arxiv_2101_12274
