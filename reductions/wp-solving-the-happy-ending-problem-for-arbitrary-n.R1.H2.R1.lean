import OMAReductions.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1

-- Reduction wp-solving-the-happy-ending-problem-for-arbitrary-n.R1.H2.R1 of step wp-solving-the-happy-ending-problem-for-arbitrary-n.R1.H2
-- Credit: @alvar

/-!
# Splitting the known small cases of the Erdős–Szekeres conjecture

Discharges the trivial case `N = 3` (`S.card = 3`) of `OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1.H2`,
since any 3 points in general position are in convex position, and splits the remaining known cases
into:

* `H1`: `N = 4` (`S.card = 5`) and `N = 5` (`S.card = 9`).
* `H2`: `N = 6` (`S.card = 17`).
-/

namespace OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1_H2_R1

open OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n

private lemma convexPosition_of_card_three
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : S.card = 3) (hG : GeneralPosition S) :
    ConvexPosition S := by
  intro p hp hmem
  have hsub : convexHull ℝ ((S.erase p : Finset (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (affineSpan ℝ ((S.erase p : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) :=
    convexHull_min (subset_affineSpan ℝ _) (AffineSubspace.convex _)
  have hp_aff := hsub hmem
  have herase_card : (S.erase p).card = 2 := by
    rw [Finset.card_erase_of_mem hp, hcard]
  obtain ⟨q, r, hqr, herase⟩ := Finset.card_eq_two.mp herase_card
  have hcol_er : Collinear ℝ ((S.erase p : Finset (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [herase]
    push_cast
    exact collinear_pair ℝ q r
  have hcol_ins : Collinear ℝ (insert p ((S.erase p : Finset (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2)))) :=
    (collinear_insert_iff_of_mem_affineSpan hp_aff).mpr hcol_er
  have hS_eq : insert p ((S.erase p : Finset (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) = (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← Finset.coe_insert, Finset.insert_erase hp]
  rw [hS_eq] at hcol_ins
  exact hG S Finset.Subset.rfl hcard hcol_ins

/-- Known small upper bounds for `N = 4` and `N = 5`. -/
def H1 : Prop :=
  ∀ N : ℕ, (N = 4 ∨ N = 5) → ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    S.card = 1 + 2 ^ (N - 2) → GeneralPosition S → ∃ T ⊆ S, T.card = N ∧ ConvexPosition T

/-- The 17-point upper bound for `N = 6` (Szekeres–Peters 2006). -/
def H2 : Prop :=
  ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    S.card = 17 → GeneralPosition S → ∃ T ⊆ S, T.card = 6 ∧ ConvexPosition T

theorem main : H1 → H2 → OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1.H2 := by
  intro h1 h2 N hN3 hN6 S hScard hG
  have hcases : N = 3 ∨ (N = 4 ∨ N = 5) ∨ N = 6 := by omega
  rcases hcases with rfl | h45 | rfl
  · norm_num at hScard
    exact ⟨S, Finset.Subset.rfl, hScard, convexPosition_of_card_three hScard hG⟩
  · exact h1 N h45 S hScard hG
  · norm_num at hScard
    exact h2 S hScard hG

end OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1_H2_R1
