import Mathlib

/-!
# The identity Psi*(b(s)) + Psi(s) = s b(s) for a monotone b

Source: https://mathoverflow.net/questions/171442
Credit: @zarnab222-dev

The source takes b continuous and increasing with b(0) = 0, defines Psi(t) = integral from 0 to t of b and
the Legendre transform Psi*(s) = sup over real r of (s r - Psi(r)), and notes on the way:
(Note Psi*(b(s)) + Psi(s) = s b(s)).
This states that note for every real s, with increasing read as monotone (nondecreasing), which only
weakens the hypothesis. The supremum is the real iSup over all r; the proof shows it is attained at r = s,
so the conventional value of an unbounded real iSup never enters.
-/

namespace OMA.S_mo_171442

/-- Psi(t) = integral of b from 0 to t. -/
noncomputable def Psi (b : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, b u

/-- The Legendre transform Psi*(s) = sup over r of (s r - Psi(r)). -/
noncomputable def PsiStar (b : ℝ → ℝ) (s : ℝ) : ℝ := ⨆ r : ℝ, (s * r - Psi b r)

theorem main : ∀ b : ℝ → ℝ, Continuous b → Monotone b → b 0 = 0 →
    ∀ s : ℝ, PsiStar b (b s) + Psi b s = s * b s := by
  sorry

end OMA.S_mo_171442
