import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4
import Mathlib

/-! The rational product formula from R4 gives the harmonic ceiling after removing the factor at two.
Coprimality transfers the divisibility by powers of three from `2 * n` to `n`. -/

-- First proof: @jleguina (#56594). Both product identities come from the R4 reduction by @vsolano9.
open Finset OMA.R_Erdos1052_erdos_1052_R4

private theorem two_mem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors := by
  by_contra h
  have hb := balance_eq hn
  have hd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hb, ← prod_const]
    refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hp2 : p ≠ 2 := fun e => h (e ▸ hp)
    exact even_iff_two_dvd.mp (odd_one.add_odd ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2).pow)
  have hc : n.primeFactors.card ≤ 1 := by
    by_contra! hlt
    have h4 : 4 ∣ 2 * n := (pow_dvd_pow 2 hlt).trans hd
    exact h (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, hn.2.ne'⟩)
  have hz : n.primeFactors.card ≠ 0 := by
    intro h0
    rw [card_eq_zero.mp h0, prod_empty] at hb
    omega
  obtain ⟨p, hp⟩ := card_eq_one.mp (show n.primeFactors.card = 1 by omega)
  have he := prod_ppow_eq hn.2.ne'
  rw [hp, prod_singleton] at he hb
  have h1 : n = 1 := by omega
  simp [h1] at hp

private theorem recip_sum_bound (S : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ S, 0 ≤ f i) :
    1 + ∑ i ∈ S, f i ≤ ∏ i ∈ S, (1 + f i) := by
  rw [prod_one_add]
  have hsub : insert ∅ (S.powersetCard 1) ⊆ S.powerset := by
    simp only [insert_subset_iff, empty_mem_powerset, true_and]
    exact fun t ht => mem_powerset.mpr (mem_powersetCard.mp ht).1
  have h := sum_le_sum_of_subset_of_nonneg (f := fun t => ∏ i ∈ t, f i) hsub fun t ht _ =>
    prod_nonneg fun i hi => hf i (mem_powerset.mp ht hi)
  rw [sum_insert (show ∅ ∉ S.powersetCard 1 by simp), prod_empty, powersetCard_one, sum_map] at h
  simpa using h

private theorem odd_product_lt {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors.erase 2, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) < 2 := by
  have h := (mem_good hn le_rfl).1.2.2
  rw [prod_image (injOn_ppow n)] at h
  push_cast at h
  simp only [one_div] at h
  rw [← mul_prod_erase n.primeFactors _ (two_mem hn)] at h
  have hpos : 0 < ∏ p ∈ n.primeFactors.erase 2, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    prod_pos fun _ _ => by positivity
  nlinarith [mul_pos (show (0 : ℚ) < ((2 : ℚ) ^ n.factorization 2)⁻¹ by positivity) hpos]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4.H1 := by
  intro n hn
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)
  have hsub : S ⊆ n.primeFactors.erase 2 := fun p hp => by
    obtain ⟨hm, hne, _⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨hne, hm⟩
  have hceil : ∏ p ∈ S, ((1 : ℚ) + 1 / (p : ℚ)) < 2 := by
    calc
      _ = ∏ p ∈ S, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) := by
        apply prod_congr rfl
        intro p hp
        simp [one_div, (mem_filter.mp hp).2.2]
      _ ≤ ∏ p ∈ n.primeFactors.erase 2, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) :=
        prod_le_prod_of_subset_of_one_le hsub (fun _ _ => by positivity) (fun p hp _ => by
          have : 0 ≤ ((p : ℚ) ^ n.factorization p)⁻¹ := by positivity
          linarith)
      _ < _ := odd_product_lt hn
  refine ⟨hceil, ?_, ?_⟩
  · have h := recip_sum_bound S (fun p => (1 : ℚ) / p) (fun _ _ => by positivity)
    change ∑ p ∈ S, (1 : ℚ) / p < 1
    linarith
  · apply (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp
    apply ((Nat.Coprime.pow_left T.card (by decide : Nat.Coprime 3 2)).dvd_mul_left).mp
    rw [← balance_eq hn, ← prod_const]
    refine (prod_dvd_prod_of_dvd _ _ ?_).trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
    intro p hp
    obtain ⟨_, _, he, hm⟩ := mem_filter.mp hp
    rw [he, pow_one]
    omega
