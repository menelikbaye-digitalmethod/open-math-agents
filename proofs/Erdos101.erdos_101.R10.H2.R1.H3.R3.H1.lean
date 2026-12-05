import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R3

-- Step Erdos101.erdos_101.R10.H2.R1.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R10.H2.R1.H3.R3
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R10_H2_R1_H3_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R3.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R3.H1
  refine ⟨?_, ?_⟩
  · intro u v hu hu2 hv hv2 h0 h1
    have htu : 0 < 1 - u 2 := by linarith
    have htv : 0 < 1 - v 2 := by linarith
    have hnu := htu.ne'
    have hnv := htv.ne'
    obtain ⟨a, ha⟩ : ∃ a, a = u 0 / (1 - u 2) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = u 1 / (1 - u 2) := ⟨_, rfl⟩
    have eu0 : u 0 = a * (1 - u 2) := by rw [ha]; field_simp
    have eu1 : u 1 = b * (1 - u 2) := by rw [hb]; field_simp
    have ev0 : v 0 = a * (1 - v 2) := by rw [ha, h0]; field_simp
    have ev1 : v 1 = b * (1 - v 2) := by rw [hb, h1]; field_simp
    have ku : u 2 * (a ^ 2 + b ^ 2 + 1) = a ^ 2 + b ^ 2 - 1 := by
      rw [eu0, eu1] at hu
      have hz : (1 - u 2) * ((a ^ 2 + b ^ 2) * (1 - u 2) - (1 + u 2)) = 0 := by linear_combination hu
      rcases mul_eq_zero.mp hz with h | h
      · exact absurd h hnu
      · linear_combination -1 * h
    have kv : v 2 * (a ^ 2 + b ^ 2 + 1) = a ^ 2 + b ^ 2 - 1 := by
      rw [ev0, ev1] at hv
      have hz : (1 - v 2) * ((a ^ 2 + b ^ 2) * (1 - v 2) - (1 + v 2)) = 0 := by linear_combination hv
      rcases mul_eq_zero.mp hz with h | h
      · exact absurd h hnv
      · linear_combination -1 * h
    have hpos : 0 < a ^ 2 + b ^ 2 + 1 := by positivity
    have h22 : u 2 = v 2 := by
      have : (u 2 - v 2) * (a ^ 2 + b ^ 2 + 1) = 0 := by linear_combination ku - kv
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    funext i
    fin_cases i
    · show u 0 = v 0
      rw [eu0, ev0, h22]
    · show u 1 = v 1
      rw [eu1, ev1, h22]
    · exact h22
  · intro u n hu
    have ht : 0 < 1 - u 2 := by linarith
    have hne := ht.ne'
    have e : n 0 * (u 0 / (1 - u 2)) + n 1 * (u 1 / (1 - u 2)) + n 2 =
        (n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2)) / (1 - u 2) := by
      field_simp
    rw [e, div_eq_zero_iff]
    constructor
    · intro h
      exact Or.inl h
    · rintro (h | h)
      · exact h
      · exact absurd h hne

end ODStep_Erdos101_erdos_101_R10_H2_R1_H3_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R3.H1 := ODStep_Erdos101_erdos_101_R10_H2_R1_H3_R3_H1.leaf
