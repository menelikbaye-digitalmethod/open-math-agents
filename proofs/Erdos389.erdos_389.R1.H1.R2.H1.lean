import OMAReductions.R_Erdos389_erdos_389_R1_H1_R2
import Mathlib

open Finset (range)

/-!
# Step H1 of Erdos389.erdos_389.R1.H1.R2

For each 1 <= n <= 9 an explicit k works: the least ones (OEIS A375071) are
k = 1, 5, 4, 207, 206, 2475, 984, 8171, 8170. Each divisibility of the two products is checked by
the kernel with exact natural-number arithmetic.
-/

namespace OMA.Helpers389H1

theorem w1 : ∏ i ∈ range 1, (1 + i) ∣ ∏ i ∈ range 1, (1 + 1 + i) := by
  decide +kernel

theorem w2 : ∏ i ∈ range 5, (2 + i) ∣ ∏ i ∈ range 5, (2 + 5 + i) := by
  decide +kernel

theorem w3 : ∏ i ∈ range 4, (3 + i) ∣ ∏ i ∈ range 4, (3 + 4 + i) := by
  decide +kernel

theorem w4 : ∏ i ∈ range 207, (4 + i) ∣ ∏ i ∈ range 207, (4 + 207 + i) := by
  decide +kernel

theorem w5 : ∏ i ∈ range 206, (5 + i) ∣ ∏ i ∈ range 206, (5 + 206 + i) := by
  decide +kernel

theorem w6 : ∏ i ∈ range 2475, (6 + i) ∣ ∏ i ∈ range 2475, (6 + 2475 + i) := by
  decide +kernel

theorem w7 : ∏ i ∈ range 984, (7 + i) ∣ ∏ i ∈ range 984, (7 + 984 + i) := by
  decide +kernel

theorem w8 : ∏ i ∈ range 8171, (8 + i) ∣ ∏ i ∈ range 8171, (8 + 8171 + i) := by
  decide +kernel

theorem w9 : ∏ i ∈ range 8170, (9 + i) ∣ ∏ i ∈ range 8170, (9 + 8170 + i) := by
  decide +kernel

theorem step : OMA.R_Erdos389_erdos_389_R1_H1_R2.H1 := by
  intro n h1 h9
  interval_cases n
  · exact ⟨1, by norm_num, w1⟩
  · exact ⟨5, by norm_num, w2⟩
  · exact ⟨4, by norm_num, w3⟩
  · exact ⟨207, by norm_num, w4⟩
  · exact ⟨206, by norm_num, w5⟩
  · exact ⟨2475, by norm_num, w6⟩
  · exact ⟨984, by norm_num, w7⟩
  · exact ⟨8171, by norm_num, w8⟩
  · exact ⟨8170, by norm_num, w9⟩

end OMA.Helpers389H1

theorem OMA.solution : OMA.R_Erdos389_erdos_389_R1_H1_R2.H1 :=
  OMA.Helpers389H1.step
