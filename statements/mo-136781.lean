import Mathlib

/-!
# A ratio-sorted optimizer for power-denominator objective functions

Source: https://mathoverflow.net/questions/136781
Credit: @jaredwilder

READING CHOICES:
- The source asks for a general family of functions allowing optimal subset selection by sorting each pair by its numerator-to-denominator ratio and scanning prefixes. We prove the source answer family F(A)=A and G(B)=B^gamma for every real 0<gamma<1, not merely a fixed gamma such as one-half.
- There are finitely many strictly positive pairs (a_i,b_i), indexed by any nonempty finite type. All nonempty subsets are considered; the empty subset has undefined positive-denominator objective and is excluded, matching the source optimization question.
- The objective is the aggregate numerator divided by the aggregate denominator to the real power gamma.
- A selected set is a ratio-sorted prefix precisely when every selected element has a ratio at least that of every unselected element. This formulation does not require choosing an arbitrary tie-breaking order.
- The conclusion proves both existence of a global maximizing subset and the ratio-sorted-prefix property. No maximizing subset or ordering property is assumed as input.
-/

namespace OMA.S_mo_136781

/-- Objective for a finite subset of positive numerator-denominator pairs. -/
noncomputable def score {ι : Type*} (a b : ι → ℝ) (γ : ℝ) (S : Finset ι) : ℝ :=
  (∑ i ∈ S, a i) / (∑ i ∈ S, b i) ^ γ

/-- For every 0<gamma<1 and any finite family of positive pairs, there is
an optimal nonempty subset which is an initial segment after sorting by
nonincreasing numerator-to-denominator ratios. -/
theorem main :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (a b : ι → ℝ) (γ : ℝ),
      0 < γ → γ < 1 → (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      ∃ S : Finset ι,
        S.Nonempty ∧
        (∀ T : Finset ι, T.Nonempty → score a b γ T ≤ score a b γ S) ∧
        ∀ i ∈ S, ∀ j ∉ S, a j / b j ≤ a i / b i := by
  sorry

end OMA.S_mo_136781
