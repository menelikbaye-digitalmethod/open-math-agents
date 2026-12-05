import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R3.H3.R2.H1
-- Credit: @tsik2011-dev

/-!
Repeated odd prime support `S ⊆ n.primeFactors.erase 2`, valuation lower bound `2 ≤ v_z(n)`,
and strict rational sub-product bound `< 2`.
-/

open scoped BigOperators in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R2.H1 := by
  intro n hn S hS hlt2
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsub : S ⊆ n.primeFactors.erase 2 := by
    intro z hz
    obtain ⟨hzpr, hz2, hsq⟩ := (hS z).mp hz
    have hzdvd : z ∣ n := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hsq
    exact Finset.mem_erase.mpr ⟨hz2, Nat.mem_primeFactors.mpr ⟨hzpr, hzdvd, hn0⟩⟩
  have hge2 : ∀ z ∈ S, 2 ≤ n.factorization z := by
    intro z hz
    obtain ⟨hzpr, _, hsq⟩ := (hS z).mp hz
    exact (hzpr.pow_dvd_iff_le_factorization hn0).mp hsq
  have hprod_lt : ∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹) < 2 := by
    let g : ℕ → ℚ := fun p => 1 + ((p : ℚ) ^ n.factorization p)⁻¹
    have hone : ∀ p ∈ (n.primeFactors.erase 2) \ S, 1 ≤ g p := fun p _ => by
      dsimp [g]
      have : (0 : ℚ) ≤ ((p : ℚ) ^ n.factorization p)⁻¹ := by positivity
      linarith
    have hrest : 1 ≤ ∏ p ∈ (n.primeFactors.erase 2) \ S, g p := Finset.one_le_prod hone
    have hnonneg : 0 ≤ ∏ z ∈ S, g z := Finset.prod_nonneg fun z _ => by
      dsimp [g]
      positivity
    have hle : ∏ z ∈ S, g z ≤
        (∏ p ∈ (n.primeFactors.erase 2) \ S, g p) * (∏ z ∈ S, g z) := by
      nlinarith
    rw [Finset.prod_sdiff hsub] at hle
    exact lt_of_le_of_lt hle hlt2
  exact ⟨hsub, hge2, hprod_lt⟩
