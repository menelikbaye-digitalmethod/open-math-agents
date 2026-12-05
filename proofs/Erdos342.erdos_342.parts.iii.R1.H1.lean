import OMAReductions.R_Erdos342_erdos_342_parts_iii_R1
import Mathlib

namespace OMA.Erdos342H1Proof

open Filter

theorem count_le (a : ℕ → ℕ) (M N0 b : ℕ) (hMpos : 0 < M) (hN0 : ∀ n ≥ N0, M * n ≤ a n) :
    ((Set.range a ∩ Set.univ) ∩ Set.Iio b).ncard ≤ N0 + b / M + 1 := by
  have hsub : (Set.range a ∩ Set.univ) ∩ Set.Iio b ⊆
      a '' ((Finset.range (N0 + b / M + 1) : Finset ℕ) : Set ℕ) := by
    rintro y ⟨⟨⟨n, rfl⟩, -⟩, hy⟩
    refine ⟨n, ?_, rfl⟩
    simp only [Finset.coe_range, Set.mem_Iio] at hy ⊢
    by_cases hn : n < N0
    · have := Nat.zero_le (b / M)
      linarith
    · have h1 := hN0 n (by omega)
      have h2 : n ≤ b / M := (Nat.le_div_iff_mul_le hMpos).mpr (by rw [mul_comm]; omega)
      omega
  calc _ ≤ (a '' ((Finset.range (N0 + b / M + 1) : Finset ℕ) : Set ℕ)).ncard :=
        Set.ncard_le_ncard hsub (Set.Finite.image _ (Finset.finite_toSet _))
    _ ≤ ((Finset.range (N0 + b / M + 1) : Finset ℕ) : Set ℕ).ncard := Set.ncard_image_le (Finset.finite_toSet _)
    _ = N0 + b / M + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]

theorem solution : OMA.R_Erdos342_erdos_342_parts_iii_R1.H1 := by
  intro a _ hM
  unfold Set.upperDensity
  apply Tendsto.limsup_eq
  rw [tendsto_order]
  constructor
  · intro x hx
    refine Eventually.of_forall fun b => lt_of_lt_of_le hx ?_
    unfold Set.partialDensity
    positivity
  · intro ε hε
    obtain ⟨M, hM1⟩ : ∃ M : ℕ, 2 / ε < M := exists_nat_gt _
    have hMpos' : (0 : ℝ) < M := lt_trans (by positivity) hM1
    have hMpos : 0 < M := by exact_mod_cast hMpos'
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hM M)
    obtain ⟨B, hB⟩ : ∃ B : ℕ, 2 * ((N0 : ℝ) + 1) / ε < B := exists_nat_gt _
    filter_upwards [eventually_ge_atTop (B + 1)] with b hb
    unfold Set.partialDensity
    have hcount := count_le a M N0 b hMpos hN0
    have hden : (Set.univ ∩ Set.Iio b).ncard = b := by
      rw [Set.univ_inter, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
    rw [hden]
    have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hbB : (B : ℝ) + 1 ≤ b := by exact_mod_cast hb
    have hdivle : ((b / M : ℕ) : ℝ) ≤ (b : ℝ) / M := Nat.cast_div_le
    have hc : ((((Set.range a ∩ Set.univ) ∩ Set.Iio b).ncard : ℕ) : ℝ) ≤ N0 + (b : ℝ) / M + 1 := by
      have : ((((Set.range a ∩ Set.univ) ∩ Set.Iio b).ncard : ℕ) : ℝ) ≤ ((N0 + b / M + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcount
      push_cast at this
      linarith
    rw [div_lt_iff₀ hbpos]
    have h1 : 2 * ((N0 : ℝ) + 1) < ε * b := by
      have := (div_lt_iff₀ hε).mp hB
      nlinarith
    have h2 : (b : ℝ) / M < ε * b / 2 := by
      rw [div_lt_iff₀ hMpos']
      have := (div_lt_iff₀ hε).mp hM1
      nlinarith
    linarith

end OMA.Erdos342H1Proof

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_iii_R1.H1 := OMA.Erdos342H1Proof.solution
