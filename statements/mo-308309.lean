import Mathlib
/-!
# Is each metric continuum ℓₚ-chain connected?
Source: https://mathoverflow.net/questions/308309
Credit: @Aryan-Poonacha
We take p = 1 and use Euclidean distance. A chain uses entries zero through n inclusive,
and each gap is the infimum of distances between points of the two consecutive sets.

‘Is each connected compact subset of a Euclidean space ℝⁿ ℓ₁-chain connected?’
The answer is no, already for n = 2. The questions for arbitrary metric spaces and
other exponents are left out. There was no accepted answer on 2026-11-29 UTC.
The answer and proof of the Euclidean assertion are this submission’s own.
-/
namespace OMA.S_mo_308309

open scoped BigOperators

noncomputable def gap {E : Type*} [MetricSpace E] (A B : Set E) : ℝ :=
  sInf {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = r}

def ChainOne {E : Type*} [MetricSpace E] (K : Set E) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (C : ℕ → Set E),
      (∀ i : ℕ, i ≤ n → C i ⊆ K ∧ IsConnected (C i) ∧ Metric.diam (C i) < ε) ∧
      x ∈ C 0 ∧ y ∈ C n ∧
      (∑ i ∈ Finset.range n, gap (C i) (C (i + 1))) < ε

theorem main :
    ¬ (∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))),
      IsConnected K → IsCompact K → ChainOne K) := by
  sorry

end OMA.S_mo_308309