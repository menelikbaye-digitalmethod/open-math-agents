import Mathlib

/-!
# Probability that a random family of subsets covers [n]

Question: for each A subset of [n] let p_A in [0,1]; include each A in a random collection W of
subsets independently with probability p_A. What is the probability that the union of W is [n]?

Source: https://mathoverflow.net/questions/333962
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes: a collection W is a function from the subsets of Fin n to Bool (A is included
iff W A = true). The probability that the union is everything is written out as the finite sum over
all W covering every i of prod over all A of (p_A if W A, else 1 - p_A). The theorem states that
this equals the inclusion-exclusion expression sum_{T subset [n]} (-1)^{|T|} prod_{A meets T}
(1 - p_A), i.e. a closed form (an alternating sum of products) for the probability, for every n and
all real weights p. It does not claim anything about simplifying this expression further.
-/

namespace OMA.S_mo_333962

/-- Probability that the random collection covers `Fin n`, as an explicit finite sum. -/
def coverProb (n : ℕ) (p : Finset (Fin n) → ℝ) : ℝ :=
  ∑ W ∈ (Finset.univ : Finset (Finset (Fin n) → Bool)).filter
      (fun W => ∀ i : Fin n, ∃ A, W A = true ∧ i ∈ A),
    ∏ A : Finset (Fin n), (if W A = true then p A else 1 - p A)

/-- Inclusion-exclusion expression over the sets `T` left uncovered. -/
def inclExcl (n : ℕ) (p : Finset (Fin n) → ℝ) : ℝ :=
  ∑ T : Finset (Fin n), (-1 : ℝ) ^ T.card *
    ∏ A ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun A => (A ∩ T).Nonempty), (1 - p A)

theorem main : ∀ n : ℕ, ∀ p : Finset (Fin n) → ℝ, coverProb n p = inclExcl n p := by sorry

end OMA.S_mo_333962
