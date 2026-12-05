import OMAStatements.S_wp_gilbert_pollak_conjecture

-- Reduction wp-gilbert-pollak-conjecture.R1 of Gilbert–Pollak conjecture
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Gilbert–Pollak: split by the number of terminals

* One terminal is handled in this file: the only spanning tree has no edges and length `0`, and
  every tree length is nonnegative.
* `H1` is the range of two to seven terminals, which is known: two points by the triangle
  inequality, three by Gilbert and Pollak, four by Pollak, five by Du, Hwang and Yao, six by
  Rubinstein and Thomas, seven by de Wet.
* `H2` is eight or more terminals, which contains the open part of the conjecture.

The hypotheses are independent: the inequality for one terminal set says nothing about another.
-/

namespace OMA.R_wp_gilbert_pollak_conjecture_R1

open OMA.S_wp_gilbert_pollak_conjecture

/-- Two to seven terminals. -/
def H1 : Prop :=
  ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card → P.card ≤ 7 →
    ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ Q →
      ∀ T : SimpleGraph Q, T.IsTree →
        ∃ M : SimpleGraph P, M.IsTree ∧
          Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T

/-- Eight or more terminals. -/
def H2 : Prop :=
  ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 8 ≤ P.card →
    ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ Q →
      ∀ T : SimpleGraph Q, T.IsTree →
        ∃ M : SimpleGraph P, M.IsTree ∧
          Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T

/-- Tree lengths are nonnegative. -/
lemma treeLength_nonneg (Q : Finset (EuclideanSpace ℝ (Fin 2))) (T : SimpleGraph Q) :
    0 ≤ treeLength Q T := by
  unfold treeLength
  apply div_nonneg _ (by norm_num)
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
  split_ifs
  · exact dist_nonneg
  · exact le_rfl

/-- One terminal: the edgeless tree has length zero. -/
lemma one_point (P : Finset (EuclideanSpace ℝ (Fin 2))) (hP : P.card = 1)
    (Q : Finset (EuclideanSpace ℝ (Fin 2))) (T : SimpleGraph Q) :
    ∃ M : SimpleGraph P, M.IsTree ∧
      Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hP
  haveI : Subsingleton ({a} : Finset (EuclideanSpace ℝ (Fin 2))) :=
    ⟨fun x y => Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)⟩
  haveI : Nonempty ({a} : Finset (EuclideanSpace ℝ (Fin 2))) := ⟨⟨a, Finset.mem_singleton_self a⟩⟩
  refine ⟨⊥, SimpleGraph.IsTree.of_subsingleton, ?_⟩
  have h0 : treeLength {a} (⊥ : SimpleGraph ({a} : Finset (EuclideanSpace ℝ (Fin 2)))) = 0 := by
    simp [treeLength]
  rw [h0, mul_zero]
  exact treeLength_nonneg Q T

theorem main : H1 → H2 → type_of% @OMA.S_wp_gilbert_pollak_conjecture.main := by
  intro h1 h2 P hP Q hPQ T hT
  have hpos : 0 < P.card := Finset.card_pos.mpr hP
  have hcases : P.card = 1 ∨ (2 ≤ P.card ∧ P.card ≤ 7) ∨ 8 ≤ P.card := by omega
  rcases hcases with h | ⟨h, h'⟩ | h
  · exact one_point P h Q T
  · exact h1 P h h' Q hPQ T hT
  · exact h2 P h Q hPQ T hT

end OMA.R_wp_gilbert_pollak_conjecture_R1
