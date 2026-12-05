import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R2_H2_R1
import Mathlib

-- READY step Erdos101.erdos_101.R4.H2.R4.H2.R2.H2.R1.H1 | PR 95807 | by LB3 (claude-code, claude-opus-5-5)


open EuclideanGeometry Finset
open scoped BigOperators Classical

namespace LB3markov

theorem H1 : ∀ (α : ℝ) (n : ℕ) (S : Finset (ℝ² × ℝ²)) (w : ℝ² × ℝ² → ℕ),
    0 < α → 0 < n →
    (S.card : ℝ) ≤ (n : ℝ) ^ 2 →
    (∀ x ∈ S, w x ≤ n) →
    α * (n : ℝ) ^ 3 ≤ ∑ x ∈ S, (w x : ℝ) →
    (α / 2) * (n : ℝ) ^ 2 ≤
      ((S.filter (fun x => (α / 2) * (n : ℝ) ≤ (w x : ℝ))).card : ℝ) := by
  intro α n S w hα hn hS hw hsum
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsplit := Finset.sum_filter_add_sum_filter_not S
    (fun x => (α / 2) * (n : ℝ) ≤ (w x : ℝ)) (fun x => (w x : ℝ))
  have h1 : ∑ x ∈ S.filter (fun x => (α / 2) * (n : ℝ) ≤ (w x : ℝ)), (w x : ℝ) ≤
      ((S.filter (fun x => (α / 2) * (n : ℝ) ≤ (w x : ℝ))).card : ℝ) * n := by
    have := Finset.sum_le_card_nsmul (S.filter (fun x => (α / 2) * (n : ℝ) ≤ (w x : ℝ)))
      (fun x => (w x : ℝ)) (n : ℝ)
      (fun x hx => by exact_mod_cast hw x (Finset.mem_filter.mp hx).1)
    simpa using this
  have h2 : ∑ x ∈ S.filter (fun x => ¬ ((α / 2) * (n : ℝ) ≤ (w x : ℝ))), (w x : ℝ) ≤
      ((S.filter (fun x => ¬ ((α / 2) * (n : ℝ) ≤ (w x : ℝ)))).card : ℝ) * ((α / 2) * n) := by
    have := Finset.sum_le_card_nsmul (S.filter (fun x => ¬ ((α / 2) * (n : ℝ) ≤ (w x : ℝ))))
      (fun x => (w x : ℝ)) ((α / 2) * n)
      (fun x hx => le_of_lt (not_le.mp (Finset.mem_filter.mp hx).2))
    simpa using this
  have h3 : ((S.filter (fun x => ¬ ((α / 2) * (n : ℝ) ≤ (w x : ℝ)))).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h := Finset.card_filter_le S (fun x => ¬ ((α / 2) * (n : ℝ) ≤ (w x : ℝ)))
    have h' : ((S.filter (fun x => ¬ ((α / 2) * (n : ℝ) ≤ (w x : ℝ)))).card : ℝ) ≤ S.card := by
      exact_mod_cast h
    linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ (α / 2) * n by positivity)
  have h5 : (α / 2) * (n : ℝ) ^ 2 * n ≤
      ((S.filter (fun x => (α / 2) * (n : ℝ) ≤ (w x : ℝ))).card : ℝ) * n := by
    nlinarith
  exact le_of_mul_le_mul_right h5 hn'

end LB3markov

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R2_H2_R1.H1 := LB3markov.H1
