import OMAReductions.R_Erdos101_erdos_101_R6_H2_R1_H2_R1_H2_R1
namespace OMAProof84799H2
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R6_H2_R1_H2_R1_H2_R1.H2 := by
  intro K c hK hc
  have hc2 : 0 < c ^ 2 := by positivity
  refine ⟨⌈K / c ^ 2⌉₊ + 1, fun n hn => ?_⟩
  have h1 : K / c ^ 2 ≤ (⌈K / c ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : ((⌈K / c ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast at h2
  have hn0 : (0 : ℝ) < n := by grind
  have hlt : K / c ^ 2 < n := by linarith
  have hK' : K < c ^ 2 * n := by rwa [div_lt_iff₀ hc2, mul_comm] at hlt
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  nlinarith

end OMAProof84799H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R1_H2_R1_H2_R1.H2 := OMAProof84799H2.main
