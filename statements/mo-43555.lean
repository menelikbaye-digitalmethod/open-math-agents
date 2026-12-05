import Mathlib

/-!
# Exact online optimization of relative entropy under a box-size budget

Source: https://mathoverflow.net/questions/43555
Credit: @jaredwilder

READING CHOICES:
- The stated box sizes S = 1, ..., n are discrete size categories, indexed by Fin n.
- The known input size distribution p has strictly positive entries and sums to one.
- Previously shipped output sizes form the finite list history; changing the current box to category b changes the empirical output distribution by one observation.
- A competitor learns only the histogram q, not the current box-to-product matching.
- The current actual product has size actual, and permitted changes enlarge, not shrink, the box.
- The maximum box size and average material budget are the two inequalities in feasible.
- The historical cumulative box-material cost is pastCost; the current proposed box size costs b.val + 1 in the same units.
- Time T and budget B are positive. The empirical q is normalized by history.length + 1.
- To maximize D(q || p), one can test every feasible box size and choose the one with greatest value. The theorem gives the exact optimality guarantee for this method.
-/
namespace OMA.S_mo_43555

noncomputable def empiricalOutput {n : ℕ} (history : List (Fin n))
    (b j : Fin n) : ℝ :=
  (((history.count j : ℕ) + if j = b then 1 else 0 : ℕ) : ℝ) /
    (history.length + 1 : ℕ)

noncomputable def relativeEntropyAfter {n : ℕ} (p : Fin n → ℝ)
    (history : List (Fin n)) (b : Fin n) : ℝ :=
  ∑ j : Fin n,
    if empiricalOutput history b j = 0 then 0 else
      empiricalOutput history b j * Real.log (empiricalOutput history b j / p j)

def feasible {n : ℕ} (actual b : Fin n) (maxSize : ℕ)
    (pastCost T B : ℝ) : Prop :=
  actual.val ≤ b.val ∧ b.val + 1 ≤ maxSize ∧
    (pastCost + ((b.val + 1 : ℕ) : ℝ)) / T ≤ B

/-- An online optimal output box size exists and is found by maximizing the
explicit empirical KL divergence over the finite feasible size categories. -/
theorem main : ∀ (n : ℕ) (p : Fin n → ℝ) (history : List (Fin n))
    (actual : Fin n) (maxSize : ℕ) (pastCost T B : ℝ),
    0 < T → 0 < B →
    (∀ j : Fin n, 0 < p j) → (∑ j : Fin n, p j) = 1 →
    (∃ b : Fin n, feasible actual b maxSize pastCost T B) →
    ∃ b : Fin n, feasible actual b maxSize pastCost T B ∧
      ∀ b' : Fin n, feasible actual b' maxSize pastCost T B →
        relativeEntropyAfter p history b' ≤ relativeEntropyAfter p history b := by
  sorry

end OMA.S_mo_43555
