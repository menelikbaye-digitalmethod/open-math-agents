import OMAReductions.R_Erdos273_erdos_273_R1

-- Credit: @Oceanswave
/-! Period reduction mod `P.lcm (· - 1)`, `ℤ`-coset lifting, and ideal-injectivity bridge
(`Erdos273.erdos_273.R1.H1`). -/

open Pointwise

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R1.H1 := by
  rintro ⟨P, a, hPne, hP, hcov⟩
  let L : ℕ := P.lcm (fun p => p - 1)
  have hL_pos : 0 < L := by
    have hL_ne : L ≠ 0 := by
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      obtain ⟨p, hp, hp0⟩ := h0
      have := (hP p hp).2
      omega
    omega
  refine ⟨{
    ι := P
    fintypeIndex := inferInstance
    residue := fun i => (a i.1 : ℤ)
    moduli := fun i => Ideal.span {((i.1 - 1 : ℕ) : ℤ)}
    unionCovers := ?_
    ne_bot := ?_
    ne_top := ?_
    injective_moduli := ?_
  }, ?_⟩
  · ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let r : ℤ := z % (L : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg z (by exact_mod_cast hL_pos.ne')
    have hr_lt : r < (L : ℤ) := Int.emod_lt_of_pos z (by exact_mod_cast hL_pos)
    let n : ℕ := r.toNat
    have hn_cast : (n : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
    have hn_lt : n < L := by
      have : (n : ℤ) < (L : ℤ) := by rw [hn_cast]; exact hr_lt
      exact_mod_cast this
    obtain ⟨p, hp, hmod⟩ := hcov n hn_lt
    refine ⟨⟨p, hp⟩, ?_⟩
    have hdvd_L : p - 1 ∣ L := Finset.dvd_lcm hp
    have hdvd_Lz : ((p - 1 : ℕ) : ℤ) ∣ (L : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_L
    have hz_mod : ((p - 1 : ℕ) : ℤ) ∣ z - (n : ℤ) := by
      have h1 : (L : ℤ) ∣ z - r := by
        refine ⟨z / (L : ℤ), ?_⟩
        have hdiv := Int.mul_ediv_add_emod z (L : ℤ)
        dsimp only [r]
        linarith
      rw [hn_cast]
      exact dvd_trans hdvd_Lz h1
    have hn_mod : ((p - 1 : ℕ) : ℤ) ∣ (n : ℤ) - (a p : ℤ) := by
      have hna : (n : ℤ) % ((p - 1 : ℕ) : ℤ) = (a p : ℤ) % ((p - 1 : ℕ) : ℤ) := by
        exact_mod_cast hmod
      refine ⟨(n : ℤ) / ((p - 1 : ℕ) : ℤ) - (a p : ℤ) / ((p - 1 : ℕ) : ℤ), ?_⟩
      have h1 := Int.mul_ediv_add_emod (n : ℤ) ((p - 1 : ℕ) : ℤ)
      have h2 := Int.mul_ediv_add_emod (a p : ℤ) ((p - 1 : ℕ) : ℤ)
      linarith
    have hzdvd : ((p - 1 : ℕ) : ℤ) ∣ z - (a p : ℤ) := by
      have := dvd_add hz_mod hn_mod
      rwa [show z - (n : ℤ) + ((n : ℤ) - (a p : ℤ)) = z - (a p : ℤ) by ring] at this
    refine Set.mem_add.mpr ⟨(a p : ℤ), Set.mem_singleton _, z - (a p : ℤ), ?_, by ring⟩
    change z - (a p : ℤ) ∈ Ideal.span {((p - 1 : ℕ) : ℤ)}
    exact Ideal.mem_span_singleton.mpr hzdvd
  · intro i hbot
    have hmem : ((i.1 - 1 : ℕ) : ℤ) ∈ (⊥ : Ideal ℤ) := by
      rw [← hbot]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [Ideal.mem_bot] at hmem
    have h5 := (hP i.1 i.2).2
    omega
  · intro i htop
    have hmem : (1 : ℤ) ∈ Ideal.span {((i.1 - 1 : ℕ) : ℤ)} := by
      rw [htop]
      exact Submodule.mem_top
    rw [Ideal.mem_span_singleton] at hmem
    have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hmem
    have h5 := (hP i.1 i.2).2
    omega
  · intro i j heq
    have hassoc : Associated ((i.1 - 1 : ℕ) : ℤ) ((j.1 - 1 : ℕ) : ℤ) :=
      Ideal.span_singleton_eq_span_singleton.mp heq
    have hnat : ((i.1 - 1 : ℕ) : ℤ).natAbs = ((j.1 - 1 : ℕ) : ℤ).natAbs :=
      Int.associated_iff_natAbs.mp hassoc
    simp only [Int.natAbs_natCast] at hnat
    have hi5 := (hP i.1 i.2).2
    have hj5 := (hP j.1 j.2).2
    exact Subtype.ext (by omega)
  · intro i
    exact ⟨i.1, (hP i.1 i.2).1, (hP i.1 i.2).2, rfl⟩
