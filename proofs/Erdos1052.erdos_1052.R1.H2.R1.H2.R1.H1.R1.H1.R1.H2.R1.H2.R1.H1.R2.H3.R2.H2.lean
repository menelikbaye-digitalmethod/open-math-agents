import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2 (prime_65537)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R2.H2 := by
  refine ⟨0, ?_⟩
  intro n hn _hSquarefree S hSupport _hAdmissible _hMass _h3 _h5 _h7 _h19 _hResidues
    _h31 _h223 _h607 _h3967 _h80 _hThin hLarge _h8191 _h7933 _h19423
    _hGap _hExcluded _hCard _h32 hSeed hSimple
  have hMem : 65537 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime_65537, hSeed, hn.2.ne'⟩
  have hFactor : 3 ^ 2 ∣ 1 + 65537 ^ n.factorization 65537 := by
    rw [hSimple]
    norm_num
  have hProd :=
    hFactor.trans (Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p ^ n.factorization p) hMem)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hProd
  have hCoprime : (3 ^ 2 : ℕ).Coprime 2 := by decide
  have hThree : 3 ∈ S :=
    (hSupport 3).mpr ⟨Nat.prime_three, by decide, hCoprime.dvd_of_dvd_mul_left hProd⟩
  exact ((by decide : ¬ 25000 ≤ 3) (hLarge 3 hThree)).elim
