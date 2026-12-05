import OMAReductions.R_Erdos951_erdos_951_R1_H2_R1

open Filter
open scoped Nat.Prime

theorem OMA.solution : OMA.R_Erdos951_erdos_951_R1_H2_R1.H1 := by
  intro h a ha
  have hev := (tendsto_nat_floor_atTop (α := ℝ)).eventually (h a ha)
  filter_upwards [hev] with x hx
  obtain ⟨f, hf, hinj⟩ := hx
  have hsub : {i : ℕ | a i ≤ x} ⊆ {i : ℕ | a i < ((⌊x⌋₊ : ℕ) : ℝ) + 1} :=
    fun i hi => lt_of_le_of_lt hi (Nat.lt_floor_add_one x)
  calc {i : ℕ | a i ≤ x}.ncard
      ≤ ((Nat.primesLE ⌊x⌋₊ : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard_of_injOn f
          (fun i hi => Finset.mem_coe.mpr (hf i (hsub hi)))
          (hinj.mono hsub) (Finset.finite_toSet _)
    _ = π ⌊x⌋₊ := by
        rw [Set.ncard_coe_finset, Nat.primesLE_card_eq_primeCounting]
