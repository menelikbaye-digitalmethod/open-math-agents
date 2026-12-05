import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

/-!
# Counting A+A−A with partial multiplicity

Source: https://mathoverflow.net/questions/447880

At p = 1, for every finite set of positive real numbers, the negative mass is at
most the positive mass. For every p < 1 and every positive ratio C, some finite
set of positive integers has negative mass strictly larger than C times its
positive mass. Only values realized by ordered triples receive weight.

Statement prepared with GPT-6.2 Astra and OpenAI Dot for GitHub contributor @taw5.
-/

open scoped BigOperators

namespace OMA.S_mo_447880

abbrev Triple := ℝ × ℝ × ℝ

def signedValue (t : Triple) : ℝ := t.1 + t.2.1 - t.2.2

def triples (A : Finset ℝ) : Finset Triple := A ×ˢ (A ×ˢ A)

/-- Count ordered triples realizing the signed value. -/
noncomputable def multiplicity (A : Finset ℝ) (x : ℝ) : ℕ := by
  classical
  exact ((triples A).filter fun t => signedValue t = x).card

/-- Sum over realized values only. This includes support counting at p=0,
without assigning any weight to unrealized values at negative p. -/
noncomputable def mass (A : Finset ℝ) (p : ℝ) (side : ℝ → Prop) : ℝ := by
  classical
  exact ∑ x ∈ ((triples A).image signedValue).filter side,
    Real.rpow (multiplicity A x : ℝ) p

noncomputable def negativeMass (A : Finset ℝ) (p : ℝ) : ℝ := mass A p (· < 0)
noncomputable def positiveMass (A : Finset ℝ) (p : ℝ) : ℝ := mass A p (0 < ·)

/-- Full multiplicity is the critical exponent. For every lower exponent the
negative-to-positive ratio is unbounded even for finite sets of positive integers. -/
def proposedStatement : Prop :=
  (∀ A : Finset ℝ, (∀ a ∈ A, 0 < a) → negativeMass A 1 ≤ positiveMass A 1) ∧
  ∀ (p C : ℝ), p < 1 → 0 < C →
    ∃ B : Finset ℕ, (∀ b ∈ B, 0 < b) ∧
      (let A := B.image (fun b : ℕ => (b : ℝ))
       C * positiveMass A p < negativeMass A p)

/-- Statement for review; the proof is a separate submission. -/
theorem main : proposedStatement := by
  sorry

end OMA.S_mo_447880
