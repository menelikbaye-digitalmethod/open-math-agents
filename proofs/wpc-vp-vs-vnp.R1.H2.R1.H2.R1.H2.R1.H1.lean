import OMAReductions.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0, Copyright OpenAI. -/
open scoped Classical
theorem OMA.solution : OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k R _ _ _ X I J _ _ _ T _ Y f l c g unit sim primed live
  have eqn : (∑ x, ∑ h : I → J, ∑ z : (i : I) → T x i (h i), f (∏ i, l (h i) * g x i (h i) (z i))) = f (∑ x, ∏ i, ∑ j, l j * (c x i j : R)) := by
    simp only [← map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [← Fintype.prod_sum (fun i z => l (h i) * g x i (h i) z)]
    simp_rw [← Finset.mul_sum, sim]
  have cast : f (Y : R) = (Y : k) := by
    calc
      f (Y : R) = f (Y • (1 : R)) := by rw [nsmul_one]
      _ = Y • (1 : k) := by rw [map_nsmul, unit]
      _ = (Y : k) := nsmul_one Y
  grind
