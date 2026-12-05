import Mathlib

/-!
# Erdős Problem 1208

Source: https://www.erdosproblems.com/1208
Original discussion: https://www.renyi.hu/~p_erdos/1980-03.pdf (p. 110)
Credit: @neoKMS0

For fixed dimension `d ≥ 2`, estimate the size of the largest subset with distinct
pairwise distances that every `n`-point set in Euclidean space contains.
The catalogue says *minimal*, but Erdős describes the largest guaranteed size.
Equivalently, this is the minimum, over ambient sets of size `n`, of the largest
admissible subset size in that set.

The question gives no proposed rate. We state the leading-power version of the estimate:
for each fixed `d`, determine the exponent in `F_d(n) = n^(α + o(1))`.
The exponent can depend on `d`, and the statement leaves it unspecified.
-/

namespace OMA.S_erdos_1208

open Filter

/-- Each unordered pair of distinct points contributes a different distance. -/
def HasDistinctDistances {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) : Prop := by
  classical
  exact (A.offDiag.image (fun p => dist p.1 p.2)).card = A.card.choose 2

/-- The greatest size of a distinct-distance subset guaranteed in every `n`-point set. -/
noncomputable def F (d n : ℕ) : ℕ :=
  sSup {k : ℕ | k ≤ n ∧ ∀ A : Finset (EuclideanSpace ℝ (Fin d)), A.card = n →
    ∃ B : Finset (EuclideanSpace ℝ (Fin d)), B ⊆ A ∧ B.card = k ∧ HasDistinctDistances B}

/-- The logarithmic growth exponent of `F d n` exists for each fixed dimension `d ≥ 2`. -/
theorem main : ∀ d : ℕ, 2 ≤ d → ∃ α : ℝ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (α - ε) ≤ (F d n : ℝ) ∧ (F d n : ℝ) ≤ (n : ℝ) ^ (α + ε) := by
  sorry

end OMA.S_erdos_1208
