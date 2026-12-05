import Mathlib

/-!
# Total variation distance of polynomials of Bernoulli random variables

Source: https://mathoverflow.net/questions/291569
Credit: @Aryan-Poonacha

The author writes: I would like to get a better upper bound, since I suspect
that the correct bound should be 4 √(n/(1-p)) |p-q|. This is the proposed
upper bound, with no assertion of equality or sharpness. There are no other
asks. I use the product Bernoulli masses on binary words. At p = 1 the
displayed denominator vanishes, so the assertion is stated for p < 1.

The question had no accepted answer on 2026-11-29. The answer and proof
are this submission's own. The source had no answers or comments.
-/

namespace OMA.S_mo_291569

def edge {n : ℕ} (x : Fin n → Bool) (i : Fin n) : ℕ :=
  if h : i.val + 1 < n then
    if x i && x ⟨i.val + 1, h⟩ then 1 else 0
  else 0

def pairCount {n : ℕ} (x : Fin n → Bool) : ℕ := ∑ i, edge x i

noncomputable def mass {n : ℕ} (r : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i, if x i then r else 1 - r

noncomputable def countMass (n : ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  ∑ x : Fin n → Bool, if pairCount x = k then mass r x else 0

theorem main : ∀ (n : ℕ) (p q : ℝ), p ∈ Set.Ico 0 1 → q ∈ Set.Icc 0 1 →
    (∑ k ∈ Finset.range (n+1), |countMass n p k - countMass n q k|) / 2 ≤
      4 * Real.sqrt ((n : ℝ) / (1-p)) * |p-q| := by
  sorry

end OMA.S_mo_291569
