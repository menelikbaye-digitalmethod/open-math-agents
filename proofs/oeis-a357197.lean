import OMAStatements.S_oeis_a357197

open Finset OMA.S_oeis_a357197
namespace OMA.P_oeis_a357197

lemma alternating_iff (n : ℕ) (i j : Fin 6) (k l : Fin n) (h : k < l) :
    alternating (i,k) (i+1,k) (j,l) (j+1,l) ↔ i=j ∨ i=j+1 := by
  fin_cases i <;> fin_cases j <;>
    simp [alternating, between, before, h, not_lt_of_ge (le_of_lt h)]

lemma crossPairs_card (n : ℕ) : (crossPairs n).card = 12 * n.choose 2 := by
  have he : crossPairs n =
      ((univ : Finset (Fin 6 × Fin 6)).filter fun p => p.1=p.2 ∨ p.1=p.2+1) ×ˢ
      ((univ : Finset (Fin n)) ×ˢ univ).filter (fun p => p.1<p.2) := by
    ext c
    simp only [crossPairs, mem_filter, mem_univ, true_and, mem_product]
    by_cases h : c.2.1 < c.2.2
    · simp [h, alternating_iff n c.1.1 c.1.2 c.2.1 c.2.2 h, and_comm]
    · simp [h]
  rw [he, card_product, card_product_filter_lt]
  have hc : ((univ : Finset (Fin 6 × Fin 6)).filter fun p => p.1=p.2 ∨ p.1=p.2+1).card = 12 := by decide
  simp [hc]

lemma choose_two_rat (m : ℕ) : (m.choose 2 : ℚ) = (m:ℚ)*((m:ℚ)-1)/2 := by
  exact Nat.cast_choose_two ℚ m

lemma result (n : ℕ) (h : simple n) : a n = 6*n^2+6 := by
  have hi : ((crossPairs n).image (intersection n)).card = (crossPairs n).card :=
    card_image_iff.mpr h
  rw [a, hi, crossPairs_card]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hh := choose_two_rat n
  have hr : (6 + 6*n + 12*n.choose 2 : ℚ) = 6*(n:ℚ)^2+6 := by
    nlinarith
  exact_mod_cast hr

end OMA.P_oeis_a357197

theorem OMA.solution : type_of% @OMA.S_oeis_a357197.main := by
  intro n h
  exact OMA.P_oeis_a357197.result n h
