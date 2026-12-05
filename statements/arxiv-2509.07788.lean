import Mathlib

/-!
# Integer moments of the zeta derivative at its nontrivial zeros

The positive integer case of Conjecture 1 in
https://arxiv.org/abs/2509.07788 requires no choice of logarithm for the
powers of the evaluated derivatives. The paper explicitly discusses
these integer moments in the remarks following the conjecture.
-/

namespace OMA.S_arxiv_2509_07788

def criticalZeros (T : ℝ) : Set ℂ :=
  {z | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ T}

noncomputable def multiplicity (z : ℂ) : ℕ :=
  (analyticOrderAt riemannZeta z).toNat

noncomputable def totalMultiplicity (T : ℝ) : ℕ := by
  classical
  exact ∑ᶠ z ∈ criticalZeros T, multiplicity z

noncomputable def moment (T : ℝ) (k : ℕ) : ℂ := by
  classical
  exact (∑ᶠ z ∈ criticalZeros T, (multiplicity z : ℂ) * (deriv riemannZeta z) ^ k) /
    (totalMultiplicity T : ℂ)

noncomputable def predicted (T : ℝ) (k : ℕ) : ℂ :=
  (↑(Real.log (T / (2 * Real.pi))) : ℂ) ^ k / ((k + 1).factorial : ℂ)

theorem main :
    RiemannHypothesis →
      ∀ k : ℕ, 0 < k →
        Filter.Tendsto (fun T : ℝ => moment T k / predicted T k)
          Filter.atTop (nhds (1 : ℂ)) := by
  sorry

end OMA.S_arxiv_2509_07788
