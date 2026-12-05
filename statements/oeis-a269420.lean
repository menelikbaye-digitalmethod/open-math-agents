import Mathlib

/-!
# OEIS A269420: A bound on almost all record prime gaps for 3 modulo 8

Source: https://oeis.org/A269420
Upper endpoints: https://oeis.org/A269422
Reference: https://arxiv.org/abs/1610.03340, generalized Cramér conjecture B

Order the consecutive gaps in this residue class by upper endpoint.
Keep strict records, then take density one within that record sequence.
The factor four is the totient of eight.
-/

namespace OMA.S_oeis_a269420

def InClass (p : ℕ) : Prop :=
  p.Prime ∧ p % 8 = 3

def Adjacent (p q : ℕ) : Prop :=
  InClass p ∧ InClass q ∧ p < q ∧
    ∀ r : ℕ, p < r → r < q → ¬ InClass r

def RecordEnding (q : ℕ) : Prop :=
  ∃ p, Adjacent p q ∧
    ∀ u v : ℕ, v < q → Adjacent u v → v - u < q - p

noncomputable def endpoint (k : ℕ) : ℕ :=
  Nat.nth RecordEnding k

def BoundedGap (q : ℕ) : Prop :=
  ∃ p, Adjacent p q ∧ ((q - p : ℕ) : ℝ) < 4 * Real.log q ^ 2

noncomputable def goodCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter fun k => BoundedGap (endpoint k)).card

theorem main :
    {q : ℕ | RecordEnding q}.Infinite ∧
      Filter.Tendsto (fun N : ℕ => (goodCount N : ℝ) / N) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a269420

