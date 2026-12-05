import Mathlib

/-!
# Is identifying the best in n samples equivalent to identifying a best-half point in 2n samples?
Source: https://mathoverflow.net/questions/416529
Credit: @jaredwilder

READING CHOICES:
- U is finite, as required for a uniform distribution over all n-element subsets.
- n is positive and 2n ≤ |U|. Each sample is uniform among all subsets of its size.
- A randomized black-box algorithm is represented by conditional output
  probabilities p(S,u), allowing an arbitrary real-valued probability distribution
  over output points u for each sampled subset S.
- Conditional probabilities are nonnegative and sum to one on sampled subsets.
  Outputs on failures may be any element of U, in agreement with the comments.
- Success of algorithm one means its output belongs to the sample and has the
  largest objective value in the sample, with ties allowed.
- Success of algorithm two means its output belongs to the sample and is at
  least as good as n OTHER sampled points. This is the original best-half claim.
- A uniform random sample and the conditional outputs make the overall success
  probability equal to total correct weight divided by the number of subsets.
- The sample size and the objective f:U→[0,1] are unrestricted apart from these
  conditions. Delta is any real strictly between zero and one.
- The source's follow-up sentence asserting dominance over EVERY n-subset is
  stronger than its best-half condition and does not follow from it.
  The explicit disproof also satisfies this stronger interpretation.
- The question asks if expected objectives must agree. A disproof need not rule
  out a vacuous epsilon=1 bound on the difference, which the source asks second.
-/

namespace OMA.S_mo_416529

noncomputable def samples (U : Type*) [Fintype U] [DecidableEq U]
    (m : ℕ) : Finset (Finset U) := by
  classical
  exact Finset.univ.filter (fun S : Finset U => S.card = m)

def goodBest (U : Type*) [Fintype U] [DecidableEq U]
    (f : U → ℝ) (S : Finset U) (u : U) : Prop :=
  u ∈ S ∧ ∀ v ∈ S, f v ≤ f u

noncomputable def goodHalf (U : Type*) [Fintype U] [DecidableEq U]
    (f : U → ℝ) (n : ℕ) (S : Finset U) (u : U) : Prop := by
  classical
  exact u ∈ S ∧ n ≤ (S.filter (fun v => v ≠ u ∧ f v ≤ f u)).card

noncomputable def meanOutput (U : Type*) [Fintype U] [DecidableEq U]
    (f : U → ℝ) (p : Finset U → U → ℝ) (m : ℕ) : ℝ :=
  (∑ S ∈ samples U m, ∑ u : U, p S u * f u) / (samples U m).card

noncomputable def successMass (U : Type*) [Fintype U] [DecidableEq U]
    (p : Finset U → U → ℝ) (m : ℕ)
    (good : Finset U → U → Prop) : ℝ := by
  classical
  exact ∑ S ∈ samples U m, ∑ u : U, if good S u then p S u else 0

/-- Are the two randomized algorithms forced to have equal expected objectives
    if each meets its success guarantee? -/
theorem main :
    ∀ (U : Type) [Fintype U] [DecidableEq U] (n : ℕ) (δ : ℝ)
      (f : U → ℝ) (p1 p2 : Finset U → U → ℝ),
      0 < n → 2 * n ≤ Fintype.card U →
      0 < δ → δ < 1 →
      (∀ u, 0 ≤ f u ∧ f u ≤ 1) →
      (∀ S ∈ samples U n,
        (∀ u, 0 ≤ p1 S u) ∧ (∑ u : U, p1 S u) = 1) →
      (∀ S ∈ samples U (2 * n),
        (∀ u, 0 ≤ p2 S u) ∧ (∑ u : U, p2 S u) = 1) →
      (1 - δ) * ((samples U n).card : ℝ) ≤
        successMass U p1 n (goodBest U f) →
      (1 - δ) * ((samples U (2 * n)).card : ℝ) ≤
        successMass U p2 (2 * n) (goodHalf U f n) →
      meanOutput U f p1 n = meanOutput U f p2 (2 * n) := by
  sorry

end OMA.S_mo_416529
