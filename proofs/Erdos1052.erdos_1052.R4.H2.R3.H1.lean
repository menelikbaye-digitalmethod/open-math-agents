import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R3

/-! Use the balance and rational product identities already established in R4. -/

-- First proof: @futurum-dev (#66092). Previous shortening: @Oceanswave (#75429).
-- Both product identities come from the R4 reduction by @vsolano9.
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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R3.H1 := by
  intro n hn
  dsimp only
  have h2 := two_mem hn
  have ha : 1 ≤ n.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mp (Nat.dvd_of_mem_primeFactors h2)
  let S := n.primeFactors.erase 2
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)
  let f p : ℕ := 1 + p ^ n.factorization p
  have hsub : R ⊆ S := fun p hp => by
    obtain ⟨hm, hne, _⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨hne, hm⟩
  have hv : (f 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    dsimp [f]
    have := dvd_pow_self 2 (by omega : n.factorization 2 ≠ 0)
    omega
  have h := congrArg (fun m : ℕ => m.factorization 2) (balance_eq hn)
  change (∏ p ∈ n.primeFactors, f p).factorization 2 = (2 * n).factorization 2 at h
  rw [Nat.factorization_prod_apply (fun _ _ => by dsimp [f]; positivity),
    Nat.factorization_mul two_ne_zero hn.2.ne', Finsupp.add_apply, Nat.prime_two.factorization_self,
    ← add_sum_erase _ _ h2, hv, zero_add] at h
  have hb : n.factorization 2 + 1 = ∑ p ∈ S, (f p).factorization 2 := by
    simpa [S, add_comm] using h.symm
  refine ⟨ha, hb, ?_, ?_⟩
  · calc R.card ≤ S.card := card_le_card hsub
      _ = ∑ _p ∈ S, 1 := by simp
      _ ≤ ∑ p ∈ S, (f p).factorization 2 := by
        refine sum_le_sum fun p hp => (Nat.prime_two.dvd_iff_one_le_factorization (by dsimp [f]; positivity)).mp ?_
        obtain ⟨hne, hm⟩ := mem_erase.mp hp
        exact even_iff_two_dvd.mp
          (odd_one.add_odd ((Nat.prime_of_mem_primeFactors hm).odd_of_ne_two hne).pow)
      _ = _ := hb.symm
  · let g (p : ℕ) : ℚ := ((p : ℚ) ^ n.factorization p)⁻¹
    have hsum := sum_le_sum_of_subset_of_nonneg (f := g) hsub fun _ _ _ => by dsimp [g]; positivity
    have hbern := recip_sum_bound S g (fun _ _ => by dsimp [g]; positivity)
    have hprod := odd_product_lt hn
    change (∑ p ∈ R, g p) < 1
    change (∏ p ∈ S, (1 + g p)) < 2 at hprod
    linarith
