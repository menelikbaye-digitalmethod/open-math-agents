import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1
import Mathlib

/-!
# Residue Mod-4 Split and Tightened 2-Adic Budget (`R1`) for `Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R1.H2`

For a non-core odd prime `p in S` with `p % 4 = 3` and a Cunningham-chain supplier `r in S`
satisfying `p < r` and `p ∣ r + 1`:
1. Proves `2 <= (1 + p).factorization 2` and establishes the exact 2-adic balance
   `(sum_{q in c.primeFactors} (1 + q ^ c.factorization q).factorization 2) + sum_{s in S} (1 + s).factorization 2 = a + 1`.
2. Splits according to `r % 4`:
   - `H1` (`r % 4 = 1`): gives `2 * p ∣ r + 1` and budget `(sum_{q in c.primeFactors} (1 + q ^ c.factorization q).factorization 2) + (S.card - 1) + (1 + p).factorization 2 <= a + 1`.
   - `H2` (`r % 4 = 3`): gives `4 * p ∣ r + 1`, `4 * p <= r + 1`, and tightened budget `(sum_{q in c.primeFactors} (1 + q ^ c.factorization q).factorization 2) + S.card + (1 + p).factorization 2 <= a + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R1

/-- Cunningham-chain branch (`H1`) with `r % 4 = 1`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ V2a : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      ∀ p ∈ S, p % 4 = 3 →
        2 ≤ (1 + p).factorization 2 →
        (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
          (S.card - 1) + (1 + p).factorization 2 ≤ a + 1 →
        (∃ r ∈ S, p < r ∧ r % 4 = 1 ∧ 2 * p ∣ r + 1) →
        (1 + p).factorization 2 ≤ V2a

/-- Cunningham-chain branch (`H2`) with `r % 4 = 3`, carrying tightened 2-adic budget and `4 * p ∣ r + 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ V2b : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      ∀ p ∈ S, p % 4 = 3 →
        2 ≤ (1 + p).factorization 2 →
        (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
          S.card + (1 + p).factorization 2 ≤ a + 1 →
        (∃ r ∈ S, p < r ∧ r % 4 = 3 ∧ 4 * p ∣ r + 1 ∧ 4 * p ≤ r + 1) →
        (1 + p).factorization 2 ≤ V2b

/-- Combines the `r % 4 = 1` and `r % 4 = 3` Cunningham-chain bounds into parent `H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1.H2 := by
  intro h1 h2 c hc_odd hc_pow hc_card hc225
  obtain ⟨V2a, hV2a⟩ := h1 c hc_odd hc_pow hc_card hc225
  obtain ⟨V2b, hV2b⟩ := h2 c hc_odd hc_pow hc_card hc225
  refine ⟨max V2a V2b, fun a S => ?_⟩
  dsimp only
  intro ha5 hS4 hSsub hSprime heq hbal p hp hp43 ⟨r, hr, hpr, hp_dvd_r1⟩
  have hc_ne0 : c ≠ 0 := by
    rintro rfl
    simp at hc_odd
  have h2_ndvd_c : ¬ 2 ∣ c := fun h => by obtain ⟨k, hk⟩ := hc_odd; omega
  have hc_fac2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2_ndvd_c
  have h2a_ne0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero a (by decide)
  have hb_ne0 : 2 ^ a * c ≠ 0 := mul_ne_zero h2a_ne0 hc_ne0
  have hb_fac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2a_ne0 hc_ne0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, hc_fac2, add_zero]
  have h2_dvd_b : 2 ∣ 2 ^ a * c := by
    refine dvd_mul_of_dvd_left ?_ c
    rw [show a = (a - 1) + 1 by omega, pow_succ']
    exact dvd_mul_right 2 _
  have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1.u_eq_mul_sigmaStar hc_odd ha5
  dsimp only at hu
  have heq' := heq
  rw [hu] at heq'
  have h12a_ne0 : 1 + 2 ^ a ≠ 0 := by positivity
  have hsig_ne0 : (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have hS1_ne0 : (∏ s ∈ S, (1 + s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have hS_ne0 : (∏ s ∈ S, s) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun s hs => (hSprime s hs).1.ne_zero)
  have h2b_ne0 : 2 * (2 ^ a * c) ≠ 0 := mul_ne_zero (by decide) hb_ne0
  have h12a_fac2 : (1 + 2 ^ a).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdvd
    have h2_dvd_2a : 2 ∣ 2 ^ a := by
      rw [show a = (a - 1) + 1 by omega, pow_succ']
      exact dvd_mul_right 2 _
    have h2_dvd_1 : 2 ∣ 1 := (Nat.dvd_add_left h2_dvd_2a).mp hdvd
    omega
  have hlhs_fac2 : ((1 + 2 ^ a) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
      ∏ s ∈ S, (1 + s)).factorization 2 =
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
        ∑ s ∈ S, (1 + s).factorization 2 := by
    rw [Nat.factorization_mul (mul_ne_zero h12a_ne0 hsig_ne0) hS1_ne0, Finsupp.add_apply,
      Nat.factorization_mul h12a_ne0 hsig_ne0, Finsupp.add_apply, h12a_fac2, zero_add,
      OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3.factorization_prod_apply _ _ (fun _ _ => by positivity),
      OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3.factorization_prod_apply _ _ (fun _ _ => by positivity)]
  have hrhs_fac2 : ((2 * (2 ^ a * c)) * ∏ s ∈ S, s).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul h2b_ne0 hS_ne0, Finsupp.add_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hb_ne0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, hb_fac2,
      OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3.factorization_prod_apply _ _
        (fun s hs => (hSprime s hs).1.ne_zero)]
    have hsum0 : ∑ s ∈ S, s.factorization 2 = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      obtain ⟨hs_prime, hs_ndvd⟩ := hSprime s hs
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h2_dvd_s
      rcases (Nat.dvd_prime hs_prime).mp h2_dvd_s with h1s | h2s
      · omega
      · subst h2s
        exact hs_ndvd h2_dvd_b
    rw [hsum0]
    omega
  have hv2_eq : (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
      ∑ s ∈ S, (1 + s).factorization 2 = a + 1 := by
    rw [← hlhs_fac2, heq', hrhs_fac2]
  have hs_v2_ge1 : ∀ s ∈ S, 1 ≤ (1 + s).factorization 2 := by
    intro s hs
    obtain ⟨hs_prime, hs_ndvd⟩ := hSprime s hs
    have hs_ne2 : s ≠ 2 := fun h => hs_ndvd (h ▸ h2_dvd_b)
    have hs_odd : s % 2 = 1 := hs_prime.eq_two_or_odd.resolve_left hs_ne2
    have h2_dvd_1s : 2 ∣ 1 + s := by omega
    exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by positivity)).mp h2_dvd_1s
  have hp_v2 : 2 ≤ (1 + p).factorization 2 := by
    have h4_dvd : 2 ^ 2 ∣ 1 + p := by omega
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp h4_dvd
  have hsplit_p : (1 + p).factorization 2 + ∑ s ∈ S.erase p, (1 + s).factorization 2 =
      ∑ s ∈ S, (1 + s).factorization 2 :=
    Finset.add_sum_erase S (fun s => (1 + s).factorization 2) hp
  have herase_le : S.card - 1 ≤ ∑ s ∈ S.erase p, (1 + s).factorization 2 := by
    calc S.card - 1 = (S.erase p).card := (Finset.card_erase_of_mem hp).symm
      _ = ∑ _s ∈ S.erase p, 1 := by simp
      _ ≤ ∑ s ∈ S.erase p, (1 + s).factorization 2 :=
        Finset.sum_le_sum fun s hs => hs_v2_ge1 s (Finset.mem_of_mem_erase hs)
  have hbud1 : (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
      (S.card - 1) + (1 + p).factorization 2 ≤ a + 1 := by
    omega
  obtain ⟨hpp, hp_ndvd⟩ := hSprime p hp
  have hp_ne2 : p ≠ 2 := fun h => hp_ndvd (h ▸ h2_dvd_b)
  have hcop2p : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp_ne2 (((Nat.dvd_prime hpp).mp h).resolve_left (by decide)).symm
  obtain ⟨hrp, hr_ndvd⟩ := hSprime r hr
  have hr_ne2 : r ≠ 2 := fun h => hr_ndvd (h ▸ h2_dvd_b)
  have hrmod2 : r % 2 = 1 := hrp.eq_two_or_odd.resolve_left hr_ne2
  by_cases hr41 : r % 4 = 1
  · have h2_dvd_r1 : 2 ∣ r + 1 := by omega
    have h2p_dvd : 2 * p ∣ r + 1 := hcop2p.mul_dvd_of_dvd_of_dvd h2_dvd_r1 hp_dvd_r1
    exact (hV2a a S ha5 hS4 hSsub hSprime heq hbal p hp hp43 hp_v2 hbud1
      ⟨r, hr, hpr, hr41, h2p_dvd⟩).trans (le_max_left _ _)
  · have hr43 : r % 4 = 3 := by omega
    have hr_v2 : 2 ≤ (1 + r).factorization 2 := by
      have h4_dvd : 2 ^ 2 ∣ 1 + r := by omega
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp h4_dvd
    have hr_mem_erase : r ∈ S.erase p := Finset.mem_erase.mpr ⟨hpr.ne', hr⟩
    have hsplit_r : (1 + r).factorization 2 +
        ∑ s ∈ (S.erase p).erase r, (1 + s).factorization 2 =
        ∑ s ∈ S.erase p, (1 + s).factorization 2 :=
      Finset.add_sum_erase (S.erase p) (fun s => (1 + s).factorization 2) hr_mem_erase
    have hcard_erase2 : ((S.erase p).erase r).card = S.card - 2 := by
      rw [Finset.card_erase_of_mem hr_mem_erase, Finset.card_erase_of_mem hp]
      omega
    have herase2_le : S.card - 2 ≤ ∑ s ∈ (S.erase p).erase r, (1 + s).factorization 2 := by
      calc S.card - 2 = ((S.erase p).erase r).card := hcard_erase2.symm
        _ = ∑ _s ∈ (S.erase p).erase r, 1 := by simp
        _ ≤ ∑ s ∈ (S.erase p).erase r, (1 + s).factorization 2 :=
          Finset.sum_le_sum fun s hs =>
            hs_v2_ge1 s (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs))
    have hbud2 : (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
        S.card + (1 + p).factorization 2 ≤ a + 1 := by
      omega
    have h4_dvd_r1 : 4 ∣ r + 1 := by omega
    have hcop4p : Nat.Coprime 4 p := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact hcop2p.pow_left 2
    have h4p_dvd : 4 * p ∣ r + 1 := hcop4p.mul_dvd_of_dvd_of_dvd h4_dvd_r1 hp_dvd_r1
    have h4p_le : 4 * p ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) h4p_dvd
    exact (hV2b a S ha5 hS4 hSsub hSprime heq hbal p hp hp43 hp_v2 hbud2
      ⟨r, hr, hpr, hr43, h4p_dvd, h4p_le⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R1
