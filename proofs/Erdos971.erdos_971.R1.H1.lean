import OMAReductions.R_Erdos971_erdos_971_R1

-- Credit: @Oceanswave
/-! Dirichlet existence and `sInf`-elimination bridge (`Erdos971.erdos_971.R1.H1`). -/

open Filter Finset Real
open scoped Classical

theorem OMA.solution : OMA.R_Erdos971_erdos_971_R1.H1 := by
  rintro ⟨m, M, hm1, hM1, hev⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  refine ⟨(1 : ℝ) / (m : ℝ), div_pos one_pos hm_pos, (1 : ℝ) / (M : ℝ), div_pos one_pos hM_pos, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with d hd hd1
  let S1 : Finset ℕ := (Finset.range d).filter (fun a =>
    a.Coprime d ∧ ∀ p : ℕ, p.Prime → p ≡ a [MOD d] →
      (1 + (1 : ℝ) / (m : ℝ)) * (d.totient : ℝ) * Real.log (d : ℝ) < (p : ℝ))
  let S2 : Finset ℕ := (Finset.range d).filter (fun a =>
    a.Coprime d ∧ (Erdos971.leastCongruentPrime a d : ℝ) >
      (1 + (1 : ℝ) / (m : ℝ)) * (d.totient : ℝ) * Real.log (d : ℝ))
  have hsub : S1 ⊆ S2 := by
    intro a ha
    obtain ⟨ha_lt, hcop, hall⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨ha_lt, hcop, ?_⟩
    obtain ⟨p0, _, hp0_prime, hp0_mod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (by omega : d ≠ 0) hcop
    have hne : ({p : ℕ | p.Prime ∧ p ≡ a [MOD d]}).Nonempty := ⟨p0, hp0_prime, hp0_mod⟩
    have hmem : Erdos971.leastCongruentPrime a d ∈ {p : ℕ | p.Prime ∧ p ≡ a [MOD d]} :=
      Nat.sInf_mem hne
    exact hall (Erdos971.leastCongruentPrime a d) hmem.1 hmem.2
  have hcard_le : S1.card ≤ S2.card := Finset.card_le_card hsub
  have hnat : d.totient ≤ M * S2.card := hd.trans (Nat.mul_le_mul_left M hcard_le)
  have hreal : (d.totient : ℝ) ≤ (M : ℝ) * (S2.card : ℝ) := by exact_mod_cast hnat
  have hdiv : ((1 : ℝ) / (M : ℝ)) * (d.totient : ℝ) ≤ (S2.card : ℝ) := by
    rw [one_div_mul_eq_div, div_le_iff₀ hM_pos]
    linarith
  exact hdiv
