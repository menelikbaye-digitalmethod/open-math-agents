import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1
import Mathlib

/-!
# Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R1.H1.R1

Refines the same-branch Aurifeuillean prime-pair hypothesis `H1` of
`Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R1` (`p * r | L` or `p * r | M`):
1. Unconditionally settles the `p = 5` or `r = 5` cases (`min p r <= 5`) and proves `13 <= p, r`
   for all other primes `p, r = 1 (mod 4)`.
2. Establishes `(min p r) ^ 2 < F` whenever `p != r`, `0 < F`, and `p * r | F`, as well as
   factor-5 stripping `5 | F -> p * r | F / 5` when `p != 5` and `r != 5`.
3. Splits the remaining pairs into the lower Aurifeuillean branch `L` (`H1`) and the upper
   Aurifeuillean branch `M` (`H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H1_R1

theorem ge_13_of_prime_mod4_ne5 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hp5 : p ≠ 5) :
    13 ≤ p := by
  by_contra hlt
  have hcases : p = 1 ∨ p = 5 ∨ p = 9 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact hp.ne_one rfl
  · exact hp5 rfl
  · exact (by norm_num : ¬ Nat.Prime 9) hp

theorem sq_min_lt_of_dvd_pos {p r F : ℕ} (hne : p ≠ r) (hF : 0 < F) (hd : p * r ∣ F) :
    (min p r) ^ 2 < F := by
  have hle : p * r ≤ F := Nat.le_of_dvd hF hd
  by_cases hpr : p ≤ r
  · rw [min_eq_left hpr]
    rcases Nat.eq_zero_or_pos p with rfl | hp_pos
    · simpa using hF
    · have hlt : p < r := lt_of_le_of_ne hpr hne
      have : p * p < p * r := Nat.mul_lt_mul_of_pos_left hlt hp_pos
      nlinarith
  · rw [min_eq_right (le_of_not_ge hpr)]
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simpa using hF
    · have hlt : r < p := lt_of_not_ge hpr
      have : r * r < p * r := Nat.mul_lt_mul_of_pos_right hlt hr_pos
      nlinarith

theorem dvd_div_five_of_ne5 {p r F : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp5 : p ≠ 5) (hr5 : r ≠ 5) (hd : p * r ∣ F) (h5 : 5 ∣ F) :
    p * r ∣ F / 5 := by
  have h5_prime : Nat.Prime 5 := by norm_num
  have h5p : Nat.Coprime 5 p := h5_prime.coprime_iff_not_dvd.mpr fun h =>
    hp5 ((Nat.dvd_prime hp).mp h |>.resolve_left (by norm_num)).symm
  have h5r : Nat.Coprime 5 r := h5_prime.coprime_iff_not_dvd.mpr fun h =>
    hr5 ((Nat.dvd_prime hr).mp h |>.resolve_left (by norm_num)).symm
  have h5pr : Nat.Coprime 5 (p * r) := h5p.mul_right h5r
  have hmul : p * r ∣ 5 * (F / 5) := by rwa [Nat.mul_div_cancel' h5]
  exact h5pr.symm.dvd_of_dvd_mul_left hmul

theorem L_pos_and_M_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1) ∧ 0 < 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1) := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
  exact ⟨by omega, by omega⟩

/-- Lower Aurifeuillean same-branch pair bound (`p * r | L` with `13 <= p, r`). -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B11 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let k := a / 4
      let L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
      6 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 4 = 2 →
      ∀ p r : ℕ, p.Prime → r.Prime → p % 4 = 1 → r % 4 = 1 → p ∈ S → r ∈ S → p ≠ r →
      13 ≤ p → 13 ≤ r → p * r ∣ L → (min p r) ^ 2 < L → (5 ∣ L → p * r ∣ L / 5) →
      min p r ≤ B11

/-- Upper Aurifeuillean same-branch pair bound (`p * r | M` with `13 <= p, r`). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B12 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let k := a / 4
      let M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
      6 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 4 = 2 →
      ∀ p r : ℕ, p.Prime → r.Prime → p % 4 = 1 → r % 4 = 1 → p ∈ S → r ∈ S → p ≠ r →
      13 ≤ p → 13 ≤ r → p * r ∣ M → (min p r) ^ 2 < M → (5 ∣ M → p * r ∣ M / 5) →
      min p r ≤ B12

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1.H1 := by
  intro hH1 hH2 c hc_odd hc_pow
  obtain ⟨B11, hB11⟩ := hH1 c hc_odd hc_pow
  obtain ⟨B12, hB12⟩ := hH2 c hc_odd hc_pow
  refine ⟨max 5 (max B11 B12), fun a S => ?_⟩
  dsimp only
  intro ha6 hS4 hSub hSprime heq ha42 p r hp hr hp4 hr4 hpS hrS hne hLM
  by_cases hp5 : p = 5
  · subst hp5
    exact (min_le_left 5 r).trans (le_max_left _ _)
  by_cases hr5 : r = 5
  · subst hr5
    exact (min_le_right p 5).trans (le_max_left _ _)
  have hp13 : 13 ≤ p := ge_13_of_prime_mod4_ne5 hp hp4 hp5
  have hr13 : 13 ≤ r := ge_13_of_prime_mod4_ne5 hr hr4 hr5
  have hk1 : 1 ≤ a / 4 := by omega
  obtain ⟨hLpos, hMpos⟩ := L_pos_and_M_pos hk1
  rcases hLM with hdL | hdM
  · have hbound := hB11 a S ha6 hS4 hSub hSprime heq ha42 p r hp hr hp4 hr4 hpS hrS hne
      hp13 hr13 hdL (sq_min_lt_of_dvd_pos hne hLpos hdL)
      (dvd_div_five_of_ne5 hp hr hp5 hr5 hdL)
    exact hbound.trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · have hbound := hB12 a S ha6 hS4 hSub hSprime heq ha42 p r hp hr hp4 hr4 hpS hrS hne
      hp13 hr13 hdM (sq_min_lt_of_dvd_pos hne hMpos hdM)
      (dvd_div_five_of_ne5 hp hr hp5 hr5 hdM)
    exact hbound.trans (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H1_R1
