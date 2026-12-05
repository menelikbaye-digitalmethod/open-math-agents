import OMAStatements.S_wp_solving_the_happy_ending_problem_for_arbitrary_n

-- Reduction wp-solving-the-happy-ending-problem-for-arbitrary-n.R1 of Solving the happy ending problem for arbitrary $n$
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős–Szekeres: the 1961 construction, the known small cases, and the open upper bound

`f N` is the infimum of the sizes `M` such that every `M`-point set in general position contains
a convex `N`-gon. The value `1 + 2 ^ (N - 2)` splits into three statements about point sets, none
of which mentions the infimum.

* `H1` is the Erdős–Szekeres construction (1961): a set of `2 ^ (N - 2)` points in general
  position with no convex `N`-gon.
* `H2` is the upper bound for `3 ≤ N ≤ 6`: three points, Klein's five points, Makai's nine
  points, and the seventeen points of Szekeres and Peters (2006).
* `H3` is the open part: the upper bound for `N ≥ 7`.

The reduction proves the passage to the infimum. `H2` and `H3` put `1 + 2 ^ (N - 2)` in the set.
For the other inequality, a set of any smaller size `M` is cut out of the `H1` configuration:
general position passes to subsets, and a convex `N`-gon in the subset is one in the
configuration, so no `M ≤ 2 ^ (N - 2)` lies in the set.
-/

namespace OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1

open OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n

/-- The Erdős–Szekeres lower-bound construction. -/
def H1 : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
    S.card = 2 ^ (N - 2) ∧ GeneralPosition S ∧ ∀ T ⊆ S, T.card = N → ¬ ConvexPosition T

/-- The known upper bounds: `N = 3, 4, 5, 6`. -/
def H2 : Prop :=
  ∀ N : ℕ, 3 ≤ N → N ≤ 6 → ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    S.card = 1 + 2 ^ (N - 2) → GeneralPosition S → ∃ T ⊆ S, T.card = N ∧ ConvexPosition T

/-- The open upper bound: `N ≥ 7`. -/
def H3 : Prop :=
  ∀ N : ℕ, 7 ≤ N → ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    S.card = 1 + 2 ^ (N - 2) → GeneralPosition S → ∃ T ⊆ S, T.card = N ∧ ConvexPosition T

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n.main := by
  intro h1 h2 h3 N hN
  have hup : (1 + 2 ^ (N - 2)) ∈ {M : ℕ | ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
      S.card = M → GeneralPosition S → ∃ T ⊆ S, T.card = N ∧ ConvexPosition T} := by
    intro S hS hG
    rcases Nat.lt_or_ge N 7 with h | h
    · exact h2 N hN (by omega) S hS hG
    · exact h3 N h S hS hG
  unfold f
  apply le_antisymm (Nat.sInf_le hup)
  apply le_csInf ⟨_, hup⟩
  intro M hM
  by_contra hlt
  obtain ⟨S, hScard, hSG, hSno⟩ := h1 N hN
  have hMle : M ≤ S.card := by omega
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hMle
  have hG' : GeneralPosition S' := fun T hT hc => hSG T (hT.trans hS'sub) hc
  obtain ⟨T, hT, hTc, hTconv⟩ := hM S' hS'card hG'
  exact hSno T (hT.trans hS'sub) hTc hTconv

end OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1
