import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3.H2.R2

Credit: @cipherianable

Quadratic-reciprocity seed exclusion and parent-residue split for `v_2(p + 1)` when `3 ∣ p + 1`
in the `3^764` branch:

1. For any prime `p` with `p % 8 = 7` (equivalently `3 ≤ (p + 1).factorization 2`), `2` is a
   quadratic residue modulo `p` and `(p - 1) / 2` is odd, so `(2 : ZMod p) ^ ((p - 1) / 2) = 1`
   and `p` never divides `2 ^ m + 1` for any `m : ℕ`.
2. Hence any `p ∈ P` with `3 ∣ p + 1` and `3 ≤ (p + 1).factorization 2` satisfies `p % 24 = 23`,
   `¬ p ∣ 2 ^ m + 1`, `¬ 7 ∣ p + 1` (since `41 ∈ P` is the unique source of `7` and `v_2(42) = 1`),
   and either `p ∣ 1 + 3 ^ 764` (immediately bounded by `1 + 3 ^ 764`) or `p` has a strictly
   larger shift-parent `q ∈ P` (`p ∣ q + 1`).
3. Splitting on whether that parent `q` satisfies `3 ∣ q + 1` (`q % 3 = 2`, `H1`) or `q % 3 = 1`
   (`H2`) reduces `R3.H2` cleanly to internal `p % 24 = 23` vertices.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow
  one_add_pow_dvd_of_odd_mul)

private theorem not_dvd_two_pow_add_one_of_mod_eight_eq_seven {p m : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 7) : ¬ p ∣ 2 ^ m + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hsq : IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]
    exact Or.inr (by omega)
  obtain ⟨x, hx⟩ := hsq
  have hx2 : x ^ 2 = (2 : ZMod p) := by rw [sq]; exact hx.symm
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hx2
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by simpa using hx2.symm
    have hpd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have := Nat.le_of_dvd (by decide) hpd2
    omega
  have h2pow : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [← hx2, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx0
  intro hdiv
  have hzm : (2 : ZMod p) ^ m = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ m + 1) p).mpr hdiv
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hodd : Odd ((p - 1) / 2) := Nat.odd_iff.mpr (by omega)
  have h1 : ((2 : ZMod p) ^ m) ^ ((p - 1) / 2) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, h2pow, one_pow]
  have h2 : ((2 : ZMod p) ^ m) ^ ((p - 1) / 2) = -1 := by
    rw [hzm, hodd.neg_one_pow]
  have heq : (1 : ZMod p) = -1 := h1.symm.trans h2
  have h20 : ((2 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination heq
  have hpd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
  have := Nat.le_of_dvd (by decide) hpd2
  omega

private theorem factorization_two_le_self (k : ℕ) : k.factorization 2 ≤ k := by
  by_cases hk : k = 0
  · subst hk; simp
  · have h1 : 2 ^ k.factorization 2 ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (Nat.ordProj_dvd k 2)
    have h2 : k.factorization 2 < 2 ^ k.factorization 2 := Nat.lt_two_pow_self
    omega

def H1 : Prop :=
  ∃ D : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P →
    (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p →
    41 ∈ P → 7 ∈ P →
    ∀ p ∈ P, p % 24 = 23 → ¬ p ∣ 2 ^ m + 1 → ¬ 7 ∣ p + 1 →
    (∃ q ∈ P, p ∣ q + 1 ∧ 3 ∣ q + 1) →
    (p + 1).factorization 2 ≤ D

def H2 : Prop :=
  ∃ D : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P →
    (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p →
    41 ∈ P → 7 ∈ P →
    ∀ p ∈ P, p % 24 = 23 → ¬ p ∣ 2 ^ m + 1 → ¬ 7 ∣ p + 1 →
    (∃ q ∈ P, p ∣ q + 1 ∧ q % 3 = 1) →
    (p + 1).factorization 2 ≤ D

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3.H2 := by
  rintro ⟨D1, hD1⟩ ⟨D2, hD2⟩
  refine ⟨max (max D1 D2) (2 + 3 ^ 764), ?_⟩
  intro m hm hm2 P hP h3P E p hpP h3p
  by_cases hlow : (p + 1).factorization 2 ≤ 2
  · exact hlow.trans (le_trans (by omega : 2 ≤ 2 + 3 ^ 764) (le_max_right _ _))
  have hge3 : 3 ≤ (p + 1).factorization 2 := by omega
  have h8d : 8 ∣ p + 1 := by
    have hpow : 2 ^ 3 ∣ 2 ^ (p + 1).factorization 2 := Nat.pow_dvd_pow 2 hge3
    exact hpow.trans (Nat.ordProj_dvd (p + 1) 2)
  have hp8 : p % 8 = 7 := by omega
  have hp24 : p % 24 = 23 := by omega
  have hpnotseed : ¬ p ∣ 2 ^ m + 1 :=
    not_dvd_two_pow_add_one_of_mod_eight_eq_seven (hP p hpP).1 hp8
  obtain ⟨src, _, unique, _, _, _, core, _⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (by norm_num)) E
  have h41core : 41 ∣ 1 + 3 ^ 764 :=
    (by decide : 41 ∣ 1 + 3 ^ 4).trans
      (one_add_pow_dvd_of_odd_mul (z := 3) (e0 := 4) (e := 764) (by decide))
  have h41P : 41 ∈ P := core 41 (by norm_num) (by decide) (by decide) h41core
  have h7P : 7 ∈ P := src 7 (by norm_num) (by decide) (by decide) 41 h41P (by decide)
  have hno7 : ¬ 7 ∣ p + 1 := by
    intro h7d
    have hp41 : p = 41 := unique 7 (by norm_num) (by decide) (by decide) p hpP 41 h41P h7d (by decide)
    omega
  have hpdvdLHS : p ∣ (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ q ∈ P, (q + 1) := by
    rw [E]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q) hpP) _
  rcases (hP p hpP).1.dvd_mul.mp hpdvdLHS with hseedcore | hprod
  · rcases (hP p hpP).1.dvd_mul.mp hseedcore with hseed | hcore
    · exact (hpnotseed hseed).elim
    · have hple : p ≤ 1 + 3 ^ 764 := Nat.le_of_dvd (by positivity) hcore
      have hfac : (p + 1).factorization 2 ≤ p + 1 := factorization_two_le_self (p + 1)
      exact (hfac.trans (by omega : p + 1 ≤ 2 + 3 ^ 764)).trans (le_max_right _ _)
  · obtain ⟨q, hqP, hpq⟩ := ((hP p hpP).1.prime.dvd_finsetProd_iff _).mp hprod
    by_cases h3q : 3 ∣ q + 1
    · exact (hD1 m hm hm2 P hP h3P E h41P h7P p hpP hp24 hpnotseed hno7 ⟨q, hqP, hpq, h3q⟩).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · have hqne3 : q ≠ 3 := fun h => h3P (h ▸ hqP)
      have hqnd3 : ¬ 3 ∣ q := fun h =>
        hqne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP q hqP).1).mp h).symm
      have hqmod1 : q % 3 = 1 := by omega
      exact (hD2 m hm hm2 P hP h3P E h41P h7P p hpP hp24 hpnotseed hno7 ⟨q, hqP, hpq, hqmod1⟩).trans
        ((le_max_right _ _).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R2
