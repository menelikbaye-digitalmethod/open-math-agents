import Mathlib

namespace OMA.S_arxiv_2306_11875

open Filter
open scoped Asymptotics

private def gaussianI : GaussianInt := ⟨0, 1⟩

private noncomputable def gaussiansInBox (lo hi : ℤ) : Finset GaussianInt :=
  ((Finset.Icc lo hi) ×ˢ (Finset.Icc lo hi)).image
    (fun p => (⟨p.1, p.2⟩ : GaussianInt))

/-- Each coordinate can first be reduced modulo N(c), since N(c) = c * conj(c).
Taking Gaussian remainders and removing repetitions gives one representative
of every residue class modulo c. -/
private noncomputable def residues (c : GaussianInt) : Finset GaussianInt :=
  (gaussiansInBox 0 (c.norm - 1)).image (fun d => d % c)

/-- Euler's criterion for the quartic residue symbol at an odd Gaussian prime.
For d divisible by c no fourth root of unity passes the congruence test. -/
private noncomputable def quarticSymbol (d c : GaussianInt) : ℂ := by
  classical
  exact ∑ u ∈ ({1, -1, gaussianI, -gaussianI} : Finset GaussianInt),
    if c ∣ d ^ ((c.norm.natAbs - 1) / 4) - u then (u : ℂ) else 0

private noncomputable def normalizedGaussSum (c : GaussianInt) : ℂ :=
  (∑ d ∈ residues c, quarticSymbol d c *
    Complex.exp (4 * (Real.pi : ℂ) * Complex.I * (((d : ℂ) / (c : ℂ)).re : ℂ))) /
    (Real.sqrt (c.norm : ℝ) : ℂ)

/-- The sum can be restricted to primes by Remark 1.3. The von Mangoldt
weight at a prime c is log N(c), and the Gauss sum at higher prime powers
vanishes. -/
private noncomputable def twistedSum (beta : GaussianInt) (ell : ℤ) (X : ℝ) : ℂ := by
  classical
  exact ∑ c ∈ (gaussiansInBox (-Int.floor X) (Int.floor X)).filter
      (fun c => Prime c ∧ (c.norm : ℝ) ≤ X ∧ (4 : GaussianInt) ∣ c - beta),
    normalizedGaussSum c * (star (c : ℂ) / (‖(c : ℂ)‖ : ℂ)) ^ ell *
      (Real.log (c.norm : ℝ) : ℂ)

private noncomputable def mainTerm (b : ℂ) (ell : ℤ) (X : ℝ) : ℂ :=
  (if ell = 0 then b else if ell = 1 then -star b else 0) *
    ((X ^ (3 / 4 : ℝ) : ℝ) : ℂ)

/-- Conjecture 1.2 of David, Dunn, Hamieh and Lin, arXiv:2306.11875.
For each of the two primary classes modulo 4, the angular types zero
and one have linked nonzero main terms, with error O(X^(1/2 + ε)).
All other angular types have only the error term. -/
theorem main :
    ∀ beta : GaussianInt, (beta = 1 ∨ beta = 1 + (1 + gaussianI) ^ 3) →
      ∃ b : ℂ, b ≠ 0 ∧ ∀ (ε : ℝ), 0 < ε → ∀ (ell : ℤ),
        (fun X : ℝ => twistedSum beta ell X - mainTerm b ell X)
          =O[atTop] (fun X : ℝ => X ^ (1 / 2 + ε)) := by
  sorry

end OMA.S_arxiv_2306_11875
