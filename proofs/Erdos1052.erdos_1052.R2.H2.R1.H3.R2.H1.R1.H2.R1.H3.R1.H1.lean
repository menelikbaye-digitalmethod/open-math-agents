import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1.H1 := by
  intro a c z K S T hS hT hTK bal
  rw [show 2*(2^a*c) = 2^(a+1)*c by rw [pow_succ]; ac_rfl] at bal
  by_contra hns
  have hne : (T \ S).Nonempty := by grind
  obtain ⟨t, htm, hmax⟩ : ∃ t ∈ T \ S, ∀ r ∈ T \ S, r ≤ t :=
    ⟨_, Finset.max'_mem _ hne, fun r hr => Finset.le_max' _ r hr⟩
  rw [Finset.mem_sdiff] at htm
  obtain ⟨htp, ht2, htc⟩ := hT t htm.1
  apply htm.2
  apply OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2.demanded_mem htp ht2 htc hS _ bal
  rcases (Nat.Prime.dvd_mul htp).mp (hTK t htm.1) with hK | hP
  · grind
  obtain ⟨r, hr, hdr⟩ := (htp.prime.dvd_finsetProd_iff _).mp hP
  by_cases hrS : r ∈ S
  · exact (hdr.trans (Finset.dvd_prod_of_mem (fun r => 1+r) hrS)).mul_left _
  exfalso
  have hrle : r ≤ t := hmax r (Finset.mem_sdiff.mpr ⟨hr, hrS⟩)
  obtain ⟨hrp, hr2, -⟩ := hT r hr
  have htle : t ≤ 1+r := Nat.le_of_dvd (by omega) hdr
  rcases (show t = r ∨ t = r+1 by omega) with h | h
  · aesop
  · rcases hrp.eq_two_or_odd with h' | h'
    · exact hr2 h'
    rcases htp.eq_two_or_odd with h'' | h''
    · exact ht2 h''
    · omega
