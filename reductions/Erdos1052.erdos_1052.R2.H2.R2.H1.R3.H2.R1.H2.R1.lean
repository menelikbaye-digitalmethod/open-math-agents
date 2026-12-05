import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1
import Mathlib

/-!
# Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R1.H2.R1

Refines the cross-branch Aurifeuillean prime-pair hypothesis `H2` of
`Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R1` (`(p | L /\ r | M)` or `(p | M /\ r | L)`):
1. Unconditionally settles `p = 5` or `r = 5` (`min p r <= 5`) and proves `13 <= p, r` for all
   remaining primes `p, r = 1 (mod 4)`.
2. Proves `5 | 2 ^ (4 * k + 2) + 1 = L * M`, hence `5 | L \/ 5 | M` for every `k >= 1`.
3. Normalizes the cross-branch condition to `p | L /\ r | M` by `min_comm` symmetry and splits on
   `5 | L` (`H1`, stripping `5` from `L`) versus `5 | M` (`H2`, stripping `5` from `M`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1

theorem five_dvd_pow_four_mul_add_two (k : ℕ) : 5 ∣ 2 ^ (4 * k + 2) + 1 := by
  rw [← Int.natCast_dvd_natCast]
  push_cast
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hid : (2 : ℤ) ^ (4 * (k + 1) + 2) + 1 =
        16 * ((2 : ℤ) ^ (4 * k + 2) + 1) - 15 := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right ih 16) ⟨3, by norm_num⟩

theorem five_dvd_L_or_M {k : ℕ} (hk : 1 ≤ k) :
    5 ∣ 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1) ∨
      5 ∣ 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1) := by
  obtain ⟨_, hfac, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1.aurifeuillean_factorization hk
  have h5 : 5 ∣ (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) *
      (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) := by
    rw [hfac]
    exact five_dvd_pow_four_mul_add_two k
  exact (by norm_num : Nat.Prime 5).dvd_mul.mp h5

theorem ge_13_of_prime_mod4_ne5 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hp5 : p ≠ 5) :
    13 ≤ p := by
  by_contra hlt
  have hcases : p = 1 ∨ p = 5 ∨ p = 9 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact hp.ne_one rfl
  · exact hp5 rfl
  · exact (by norm_num : ¬ Nat.Prime 9) hp

theorem dvd_div_five_prime {p F : ℕ} (hp : p.Prime) (hp5 : p ≠ 5)
    (hd : p ∣ F) (h5 : 5 ∣ F) : p ∣ F / 5 := by
  have h5_prime : Nat.Prime 5 := by norm_num
  have h5p : Nat.Coprime 5 p := h5_prime.coprime_iff_not_dvd.mpr fun h =>
    hp5 ((Nat.dvd_prime hp).mp h |>.resolve_left (by norm_num)).symm
  have hmul : p ∣ 5 * (F / 5) := by rwa [Nat.mul_div_cancel' h5]
  exact h5p.symm.dvd_of_dvd_mul_left hmul

/-- Cross-branch Aurifeuillean pair bound when `5 | L` (stripping factor 5 from `L`). -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B21 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let k := a / 4
      let L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
      let M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
      6 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 4 = 2 →
      ∀ p r : ℕ, p.Prime → r.Prime → p % 4 = 1 → r % 4 = 1 → p ∈ S → r ∈ S → p ≠ r →
      13 ≤ p → 13 ≤ r → 5 ∣ L → p ∣ L / 5 → r ∣ M →
      min p r ≤ B21

/-- Cross-branch Aurifeuillean pair bound when `5 | M` (stripping factor 5 from `M`). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B22 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let k := a / 4
      let L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
      let M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
      6 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 4 = 2 →
      ∀ p r : ℕ, p.Prime → r.Prime → p % 4 = 1 → r % 4 = 1 → p ∈ S → r ∈ S → p ≠ r →
      13 ≤ p → 13 ≤ r → 5 ∣ M → p ∣ L → r ∣ M / 5 →
      min p r ≤ B22

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1.H2 := by
  intro hH1 hH2 c hc_odd hc_pow
  obtain ⟨B21, hB21⟩ := hH1 c hc_odd hc_pow
  obtain ⟨B22, hB22⟩ := hH2 c hc_odd hc_pow
  refine ⟨max 5 (max B21 B22), fun a S => ?_⟩
  dsimp only
  intro ha6 hS4 hSub hSprime heq ha42 p r hp hr hp4 hr4 hpS hrS hne hcross
  by_cases hp5 : p = 5
  · subst hp5
    exact (min_le_left 5 r).trans (le_max_left _ _)
  by_cases hr5 : r = 5
  · subst hr5
    exact (min_le_right p 5).trans (le_max_left _ _)
  have hp13 : 13 ≤ p := ge_13_of_prime_mod4_ne5 hp hp4 hp5
  have hr13 : 13 ≤ r := ge_13_of_prime_mod4_ne5 hr hr4 hr5
  have hk1 : 1 ≤ a / 4 := by omega
  have hord : ∀ q s : ℕ, q.Prime → s.Prime → q % 4 = 1 → s % 4 = 1 →
      q ∈ S → s ∈ S → q ≠ s → q ≠ 5 → s ≠ 5 → 13 ≤ q → 13 ≤ s →
      q ∣ 2 ^ (2 * (a / 4) + 1) + 1 - 2 ^ (a / 4 + 1) →
      s ∣ 2 ^ (2 * (a / 4) + 1) + 1 + 2 ^ (a / 4 + 1) →
      min q s ≤ max B21 B22 := by
    intro q s hq hs hq4 hs4 hqS hsS hqs hq5 hs5 hq13 hs13 hqL hsM
    rcases five_dvd_L_or_M hk1 with h5L | h5M
    · exact (hB21 a S ha6 hS4 hSub hSprime heq ha42 q s hq hs hq4 hs4 hqS hsS hqs
        hq13 hs13 h5L (dvd_div_five_prime hq hq5 hqL h5L) hsM).trans (le_max_left _ _)
    · exact (hB22 a S ha6 hS4 hSub hSprime heq ha42 q s hq hs hq4 hs4 hqS hsS hqs
        hq13 hs13 h5M hqL (dvd_div_five_prime hs hs5 hsM h5M)).trans (le_max_right _ _)
  rcases hcross with ⟨hpL, hrM⟩ | ⟨hpM, hrL⟩
  · exact (hord p r hp hr hp4 hr4 hpS hrS hne hp5 hr5 hp13 hr13 hpL hrM).trans
      (le_max_right _ _)
  · rw [min_comm]
    exact (hord r p hr hp hr4 hp4 hrS hpS hne.symm hr5 hp5 hr13 hp13 hrL hpM).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1
