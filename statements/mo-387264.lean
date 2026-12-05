import Mathlib

/-!
# Maximum size of an intersecting family of sets of size at most k

Source: https://mathoverflow.net/questions/387264 (user176539).

For positive k the maximum is attained by the family of subsets of size at most
k containing one fixed point. We use the literal pairwise condition on distinct
members. For k = 0 this permits the one-element family consisting of the empty set.
-/
namespace OMA.S_mo_387264

def feasible (n k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ F, A.card ≤ k) ∧
  (F : Set (Finset (Fin n))).Pairwise (fun A B => ¬ Disjoint A B)

def bound (n k : ℕ) : ℕ :=
  if k = 0 then 1 else ∑ r ∈ Finset.Icc 1 k, (n - 1).choose (r - 1)

theorem main : ∀ n k : ℕ, 2*k ≤ n →
    IsGreatest {s : ℕ | ∃ F : Finset (Finset (Fin n)), feasible n k F ∧ F.card = s}
      (bound n k) := by
  sorry

end OMA.S_mo_387264
