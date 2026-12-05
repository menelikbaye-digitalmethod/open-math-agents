import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2_H1_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Reduction Erdos366.erdos_366.variants.weaker.R2.H1.R1.H1.R1 of step Erdos366.erdos_366.variants.weaker.R2.H1.R1.H1
-- Credit: @wwise657

/-!
# 3-Isogeny Dual-Mordell Curve Reduction for `Erdos366.erdos_366.variants.weaker.R2.H1.R1.H1`

Maps every elliptic witness `(K * u, K * n)` on `y^2 + K * y = x^3` (`n * (n + 1) = K * u^3`)
simultaneously onto:
1. the integral point `(4 * K * u, 4 * K * (2 * n + 1))` on the Mordell curve
   `E_{16 K^2} : Y^2 = X^3 + 16 * K^2`, and
2. its exact `3`-isogeny image `(4 * (K * u^3 + 1) / u^2, 4 * (2 * n + 1) * (K * u^3 - 2) / u^3)`
   on the dual Mordell curve `E_{-432 K^2} : v^2 = u^3 - 432 * K^2`, cleared of denominators as
   `((K * u^3 - 2) * (2 * n + 1))^2 + 27 * K^2 * u^6 = 4 * (K * u^3 + 1)^3`,

together with the local `8`-adic (`n % 8 ∈ {0, 7}`) and `81`-adic (`3 ∣ K → n % 81 ∈ {0, 80}`)
coprime-splitting obstructions:

* `H1` (3-isogeny dual-Mordell inversion, standalone provable theorem):
  any `(K, u, n)` with `1 < K`, `0 < u`, `2 ∣ u` satisfying the cleared `3`-isogeny equation
  reconstructs `(K * n)^2 + K * (K * n) = (K * u)^3`.
* `H2` (Dual-Mordell `3`-isogeny system with `8`-adic and `81`-adic endpoint congruences).

We prove the full converse `dual_mordell_of_h1` inside this module, certifying `R2.H1.R1.H1 ↔ H2`.
-/

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R1_H1_R1

/-- Exact `3`-isogeny dual-Mordell inversion: for `1 < K`, `0 < u`, `2 ∣ u`, the cleared dual
Mordell equation on `E_{-432 K^2}` implies `(K * n)^2 + K * (K * n) = (K * u)^3`. -/
def H1 : Prop :=
  ∀ K u n : ℕ, 1 < K → 0 < u → 2 ∣ u →
    ((K * u ^ 3 - 2) * (2 * n + 1)) ^ 2 + 27 * K ^ 2 * u ^ 6 = 4 * (K * u ^ 3 + 1) ^ 3 →
    (K * n) ^ 2 + K * (K * n) = (K * u) ^ 3

/-- Dual-Mordell `3`-isogeny system (`E_{-432 K^2}` and `E_{16 K^2}`) with `8`-adic and `81`-adic
endpoint congruences. -/
def H2 : Prop :=
  ∃ K u n : ℕ,
    1 < K ∧ 0 < u ∧ 2 ∣ u ∧ 10000000000 < n ∧
    (∀ p : ℕ, p.Prime → p ∣ K → p ∣ u ∧ ¬ p ^ 3 ∣ K) ∧
    ((K * u ^ 3 - 2) * (2 * n + 1)) ^ 2 + 27 * K ^ 2 * u ^ 6 = 4 * (K * u ^ 3 + 1) ^ 3 ∧
    (4 * K * (2 * n + 1)) ^ 2 = (4 * K * u) ^ 3 + 16 * K ^ 2 ∧
    (n % 8 = 0 ∨ n % 8 = 7) ∧
    (3 ∣ K → n % 81 = 0 ∨ n % 81 = 80)

lemma prime_pow_dvd_consec {p k n : ℕ} (hp : p.Prime) (hdvd : p ^ k ∣ n * (n + 1)) :
    p ^ k ∣ n ∨ p ^ k ∣ n + 1 := by
  by_cases hpn : p ∣ n
  · left
    have hcop : Nat.Coprime (p ^ k) (n + 1) := by
      refine ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun hpn1 => ?_).pow_left k
      exact hp.not_dvd_one (by simpa using Nat.dvd_sub hpn1 hpn)
    exact hcop.dvd_of_dvd_mul_right hdvd
  · right
    have hcop : Nat.Coprime (p ^ k) n := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn).pow_left k
    exact hcop.dvd_of_dvd_mul_left hdvd

/-- Converse certifying losslessness: every witness to `R2.H1.R1.H1` yields a `3`-isogenous dual
Mordell witness solving `H2`. -/
theorem dual_mordell_of_h1
    (h : OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R1.H1) : H2 := by
  obtain ⟨K, u, n, hK1, hu, h2u, hn10, hell, hrad⟩ := h
  have hKpos : 0 < K := by omega
  have hprod : n * (n + 1) = K * u ^ 3 := by
    have hK2pos : 0 < K ^ 2 := pow_pos hKpos 2
    have hmul : K ^ 2 * (n * (n + 1)) = K ^ 2 * (K * u ^ 3) := by
      calc
        K ^ 2 * (n * (n + 1)) = (K * n) ^ 2 + K * (K * n) := by ring
        _ = (K * u) ^ 3 := hell
        _ = K ^ 2 * (K * u ^ 3) := by ring
    exact Nat.eq_of_mul_eq_mul_left hK2pos hmul
  have hw2 : (2 * n + 1) ^ 2 = 4 * (K * u ^ 3) + 1 := by
    calc
      (2 * n + 1) ^ 2 = 4 * (n * (n + 1)) + 1 := by ring
      _ = 4 * (K * u ^ 3) + 1 := by rw [hprod]
  have hTge2 : 2 ≤ K * u ^ 3 := by
    rcases h2u with ⟨r, hr⟩
    have hr1 : 1 ≤ r := by omega
    nlinarith [pow_le_pow_left' (show 2 ≤ u by omega) 3]
  have hisog : ((K * u ^ 3 - 2) * (2 * n + 1)) ^ 2 + 27 * K ^ 2 * u ^ 6 =
      4 * (K * u ^ 3 + 1) ^ 3 := by
    have hsub : ((K * u ^ 3 - 2 : ℕ) : ℤ) = (K : ℤ) * (u : ℤ) ^ 3 - 2 := Int.ofNat_sub hTge2
    have hw2z : (2 * (n : ℤ) + 1) ^ 2 = 4 * ((K : ℤ) * (u : ℤ) ^ 3) + 1 := by
      exact_mod_cast hw2
    have hz : (((((K * u ^ 3 - 2) * (2 * n + 1)) ^ 2 + 27 * K ^ 2 * u ^ 6 : ℕ) : ℤ)) =
        ((4 * (K * u ^ 3 + 1) ^ 3 : ℕ) : ℤ) := by
      push_cast
      rw [hsub]
      linear_combination ((K : ℤ) * (u : ℤ) ^ 3 - 2) ^ 2 * hw2z
    exact Nat.cast_injective hz
  have hmordell : (4 * K * (2 * n + 1)) ^ 2 = (4 * K * u) ^ 3 + 16 * K ^ 2 := by
    calc
      (4 * K * (2 * n + 1)) ^ 2 = 16 * K ^ 2 * (2 * n + 1) ^ 2 := by ring
      _ = 16 * K ^ 2 * (4 * (K * u ^ 3) + 1) := by rw [hw2]
      _ = (4 * K * u) ^ 3 + 16 * K ^ 2 := by ring
  have hmod8 : n % 8 = 0 ∨ n % 8 = 7 := by
    have h8u : 2 ^ 3 ∣ u ^ 3 := pow_dvd_pow_of_dvd h2u 3
    have h8prod : 2 ^ 3 ∣ n * (n + 1) := by
      rw [hprod]
      exact dvd_mul_of_dvd_right h8u K
    rcases prime_pow_dvd_consec Nat.prime_two h8prod with h8n | h8n1
    · left
      omega
    · right
      omega
  have hmod81 : 3 ∣ K → n % 81 = 0 ∨ n % 81 = 80 := by
    intro h3K
    have h3u : 3 ∣ u := (hrad 3 Nat.prime_three h3K).1
    have h27u : 3 ^ 3 ∣ u ^ 3 := pow_dvd_pow_of_dvd h3u 3
    have h81prod : 3 ^ 4 ∣ n * (n + 1) := by
      rw [hprod]
      have hmul : 3 * 3 ^ 3 ∣ K * u ^ 3 := mul_dvd_mul h3K h27u
      simpa [pow_succ'] using hmul
    rcases prime_pow_dvd_consec Nat.prime_three h81prod with h81n | h81n1
    · left
      omega
    · right
      omega
  exact ⟨K, u, n, hK1, hu, h2u, hn10, hrad, hisog, hmordell, hmod8, hmod81⟩

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R1.H1 := by
  rintro hInv ⟨K, u, n, hK1, hu, h2u, hn10, hrad, hisog, _, _, _⟩
  exact ⟨K, u, n, hK1, hu, h2u, hn10, hInv K u n hK1 hu h2u hisog, hrad⟩

end OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R1_H1_R1
