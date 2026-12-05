import OMAReductions.R_Erdos789_erdos_789_variants_sq_isBigO_R1

/-!
Proves `√n = O(subsetSumThreshold n)` from uniform quadratic-size extraction of disjoint-subset-sum-
separating subsets `B ⊆ A`: cancels `T ∩ S` to verify `IsSubsetSumSeparatingCard n (Nat.sqrt (n / K))`,
proves `BddAbove` for `subsetSumThreshold`, and converts `Nat.sqrt (n / K) ≤ subsetSumThreshold n`
into the explicit `IsBigO` bound with constant `2 * √K`.
-/

namespace OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1

private lemma bddAbove_separating (n : ℕ) :
    BddAbove { m : ℕ | Erdos789.IsSubsetSumSeparatingCard n m } := by
  refine ⟨n, fun m hm => ?_⟩
  let A₀ : Finset ℤ := (Finset.range n).image (fun k : ℕ => (k : ℤ))
  have hcard : A₀.card = n := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  obtain ⟨B, hBA, hmB, -⟩ := hm A₀ hcard
  exact hmB.trans ((Finset.card_le_card hBA).trans hcard.le)

end OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1

theorem OMA.solution : OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1.H1 := by
  rintro ⟨K, hKpos, hK⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * Real.sqrt (K : ℝ), Filter.eventually_atTop.mpr ⟨max 2 (4 * K), fun n hn => ?_⟩⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn4K : 4 * K ≤ n := le_trans (le_max_right _ _) hn
  set m : ℕ := Nat.sqrt (n / K) with hm_def
  have hsep_n : Erdos789.IsSubsetSumSeparatingCard n m := by
    intro A hA
    obtain ⟨B, hBA, hAB, hdisj⟩ := hK A (by omega)
    refine ⟨B, hBA, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have hsq : (B.card + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hmsq : m ^ 2 ≤ n / K := by simpa [sq] using Nat.sqrt_le (n / K)
      have h1 : K * (B.card + 1) ^ 2 ≤ n := by
        calc K * (B.card + 1) ^ 2
            ≤ K * (n / K) := Nat.mul_le_mul_left K (hsq.trans hmsq)
          _ ≤ n := Nat.mul_div_le n K
      have h2 : K * B.card ^ 2 < K * (B.card + 1) ^ 2 := by
        apply Nat.mul_lt_mul_of_pos_left _ hKpos
        nlinarith
      omega
    · intro T hTB S hSB _ _ hsum
      have hT'B : T \ S ⊆ B := Finset.sdiff_subset.trans hTB
      have hS'B : S \ T ⊆ B := Finset.sdiff_subset.trans hSB
      have hsumT : ∑ a ∈ T \ S, a + ∑ a ∈ T ∩ S, a = ∑ a ∈ T, a := by
        have hdisjT : Disjoint (T \ S) (T ∩ S) :=
          Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
        rw [← Finset.sum_union hdisjT, Finset.sdiff_union_inter]
      have hsumS : ∑ b ∈ S \ T, b + ∑ b ∈ S ∩ T, b = ∑ b ∈ S, b := by
        have hdisjS : Disjoint (S \ T) (S ∩ T) :=
          Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
        rw [← Finset.sum_union hdisjS, Finset.sdiff_union_inter]
      have hsum_diff : ∑ a ∈ T \ S, a = ∑ b ∈ S \ T, b := by
        rw [Finset.inter_comm] at hsumS
        linarith
      have hcard_diff : (T \ S).card = (S \ T).card :=
        hdisj (T \ S) hT'B (S \ T) hS'B disjoint_sdiff_sdiff hsum_diff
      have hcardT : (T \ S).card + (T ∩ S).card = T.card :=
        Finset.card_sdiff_add_card_inter T S
      have hcardS : (S \ T).card + (S ∩ T).card = S.card :=
        Finset.card_sdiff_add_card_inter S T
      rw [Finset.inter_comm] at hcardS
      omega
  have hm_le_h : m ≤ Erdos789.subsetSumThreshold n :=
    le_csSup (OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1.bddAbove_separating n) hsep_n
  have hq4 : 4 ≤ n / K := (Nat.le_div_iff_mul_le hKpos).mpr (by omega)
  have hm2 : 2 ≤ m := by
    rw [hm_def, Nat.le_sqrt]
    omega
  have hq_lt : n / K < (m + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt (n / K)
  have hn_le_nat : n ≤ 4 * K * Erdos789.subsetSumThreshold n ^ 2 := by
    have hdiv : n < K * (n / K + 1) := by
      have hmod := Nat.mod_lt n hKpos
      have hdm := Nat.div_add_mod n K
      nlinarith
    have hmsq : n / K + 1 ≤ 4 * m ^ 2 := by nlinarith
    have hmh : m ^ 2 ≤ Erdos789.subsetSumThreshold n ^ 2 := Nat.pow_le_pow_left hm_le_h 2
    nlinarith
  have hn_le_r : (n : ℝ) ≤ (2 * Real.sqrt (K : ℝ) * (Erdos789.subsetSumThreshold n : ℝ)) ^ 2 := by
    have hcast : (n : ℝ) ≤ 4 * (K : ℝ) * (Erdos789.subsetSumThreshold n : ℝ) ^ 2 := by
      exact_mod_cast hn_le_nat
    have hsqK : (Real.sqrt (K : ℝ)) ^ 2 = (K : ℝ) := Real.sq_sqrt (Nat.cast_nonneg K)
    nlinarith
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc Real.sqrt (n : ℝ)
      ≤ Real.sqrt ((2 * Real.sqrt (K : ℝ) * (Erdos789.subsetSumThreshold n : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt hn_le_r
    _ = 2 * Real.sqrt (K : ℝ) * (Erdos789.subsetSumThreshold n : ℝ) :=
        Real.sqrt_sq (by positivity)
