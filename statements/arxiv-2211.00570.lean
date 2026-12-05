import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace OMA.S_arxiv_2211_00570

noncomputable def phase : ℂ := (Real.pi : ℂ) * Complex.I

noncomputable def meridian (n : ℂ) (f : ℂ → ℂ → ℂ) (p q : ℂ) : ℂ :=
  Complex.exp (-phase * q) * f (p + 1 / n) q

noncomputable def longitude (n : ℂ) (f : ℂ → ℂ → ℂ) (p q : ℂ) : ℂ :=
  Complex.exp (phase * p) * f p (q + 1 / n)

noncomputable def thetaSection (n τ : ℂ) (p q : ℂ) : ℂ :=
  Complex.exp (n * phase * q * (p + τ * q))

-- Lemma 3.7 in the trivialization of equations 3.2 and 3.3.
-- The complex coordinates also give the identities on the real coordinate plane.
theorem main : ∀ r : ℕ, 3 ≤ r →
    let n : ℂ := (2 * r + 1 : ℕ)
    (∀ τ, meridian n (thetaSection n τ) = thetaSection n τ) ∧
      (∀ (f : ℂ → ℂ → ℂ) p q,
        meridian n (longitude n f) p q =
          Complex.exp (2 * phase / n) * longitude n (meridian n f) p q) := by
  sorry

end OMA.S_arxiv_2211_00570
