import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2602_19989

/-- The sum of the first j members in the ordering. -/
def initialSum {k m : ℕ} (a : Fin m → ZMod k) (j : ℕ) : ZMod k :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j), a i

/-- The positive-length partial sums are distinct, and only the last may be zero. -/
def IsSequencing {k : ℕ} (A : Finset (ZMod k)) : Prop :=
  ∃ a : Fin A.card ≃ {x : ZMod k // x ∈ A},
    let ordered : Fin A.card → ZMod k := fun i => (a i).val
    Function.Injective (fun i : Fin A.card => initialSum ordered (i.val + 1)) ∧
    ∀ i : Fin A.card, i.val + 1 < A.card → initialSum ordered (i.val + 1) ≠ 0

/-- Theorem 1.3 of https://arxiv.org/html/2602.19989. -/
theorem main :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k →
      ∀ A : Finset (ZMod k), 0 ∉ A →
        (A.card : ℝ) ≤ Real.exp (c * Real.rpow (Real.log (k.minFac : ℝ)) (1 / 3 : ℝ)) →
        IsSequencing A := by
  sorry

end OMA.S_arxiv_2602_19989
