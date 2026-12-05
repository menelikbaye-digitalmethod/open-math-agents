import OMAStatements.S_oeis_a007618

-- Reduction oeis-a007618.R2 of A007618: a(n) = a(n-1) + sum of digits of a(n-1), a(1) = 5.
-- Credit: @hafidh561
-- This refines the hypotheses of the merged reduction R1: the merging hypothesis is only needed
-- between the orbit of 5 and one admissible ancestor, not between two arbitrary admissible paths.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a007618_R2

/-- At every fixed polynomial distance, some orbit reaches a power from farther back. -/
def H1 : Prop :=
  let f := fun n : ℕ => n + (Nat.digits 10 n).sum
  ∀ degree > 0, ∀ bound : ℕ, ∃ e > bound, ∃ start : ℕ,
    0 < start ∧ start % 3 ≠ 0 ∧ max 5 start + e^degree ≤ 10^e ∧
    ∃ k : ℕ, f^[k] start = 10^e

/-- For some polynomial distance, every admissible ancestor of a power that is at least that far
back has already met the orbit of 5 by the time it reaches the power. -/
def H2 : Prop :=
  let f := fun n : ℕ => n + (Nat.digits 10 n).sum
  ∃ degree > 0, ∃ cutoff : ℕ, ∀ e > cutoff, ∀ b : ℕ,
    0 < b → b % 3 ≠ 0 → max 5 b + e^degree ≤ 10^e →
    ∃ i j : ℕ, f^[i] 5 = f^[j] b ∧ f^[j] b ≤ 10^e

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007618.main := by
  intro surviving merging
  let f := fun n : ℕ => n + (Nat.digits 10 n).sum
  obtain ⟨degree, hdegree, cutoff, merge⟩ := merging
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨e, he, start, hp, hr, hgap, k, hk⟩ := surviving degree hdegree (max n cutoff)
  obtain ⟨i, j, hmeet, hbefore⟩ := merge e (by omega) start hp hr hgap
  change f^[i] 5 = f^[j] start at hmeet
  change f^[j] start ≤ 10^e at hbefore
  change f^[k] start = 10^e at hk
  refine ⟨e, ?_, by omega⟩
  by_cases hj : j ≤ k
  · refine ⟨(k-j)+i, ?_⟩
    change f^[(k-j)+i] 5 = _
    rw [Function.iterate_add_apply, hmeet, ← Function.iterate_add_apply, Nat.sub_add_cancel hj, hk]
  · have hmono : Monotone (fun t : ℕ => f^[t] start) := by
      apply monotone_nat_of_le_succ
      intro t
      rw [Function.iterate_succ_apply']
      exact Nat.le_add_right _ _
    have hkj : f^[k] start ≤ f^[j] start := hmono (by omega)
    refine ⟨i, ?_⟩
    change f^[i] 5 = _
    omega

end OMA.R_oeis_a007618_R2
