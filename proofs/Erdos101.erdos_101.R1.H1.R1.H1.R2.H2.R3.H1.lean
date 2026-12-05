import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3

open EuclideanGeometry
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3.H1 := by
  intro s n hs V hv G hd hG
  let deg (p : ℝ²) := (G.filter (fun L => p ∈ L)).card
  have hinc : 3 * G.card ≤ ∑ p ∈ V, deg p := by
    rw [show (∑ p ∈ V, deg p) = ∑ L ∈ G, (V.filter (fun p => p ∈ L)).card from
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p L => p ∈ L)]
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=G) (fun L h => hG L h)
  have cs := sq_sum_le_card_mul_sum_sq (s:=V) (f:=deg)
  have three : 3*n^2 ≤ s * ∑ p ∈ V, deg p := by
    calc _ ≤ 3*(s*G.card) := Nat.mul_le_mul_left 3 hd
         _ = s*(3*G.card) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ hinc
  by_cases hn : n = 0
  · simp [hn]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hn)
  calc 9*n^3*n = (3*n^2)^2 := by ring
       _ ≤ (s*∑ p ∈ V, deg p)^2 := Nat.pow_le_pow_left three 2
       _ = s^2*(∑ p ∈ V, deg p)^2 := mul_pow .. 
       _ ≤ s^2*(n*∑ p ∈ V, deg p^2) := Nat.mul_le_mul_left _ (cs.trans (Nat.mul_le_mul_right _ hv))
       _ = _ := by ring
