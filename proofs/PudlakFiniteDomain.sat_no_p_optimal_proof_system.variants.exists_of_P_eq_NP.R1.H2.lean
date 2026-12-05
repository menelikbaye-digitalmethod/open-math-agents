import OMAReductions.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_variants_exists_of_P_eq_NP_R1

/-! A retraction simulates every competing proof system by using its output as a proof. -/
-- Original reduction and proof by @steveDOTdigital.

theorem OMA.solution : OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_variants_exists_of_P_eq_NP_R1.H2 := by
  intro L r time sound fixed
  refine ⟨⟨time, fun y => ?_⟩, fun Q hQ => ⟨Q, hQ.1, fun w => fixed _ ((hQ.2 _).2 ⟨w,rfl⟩)⟩⟩
  aesop
