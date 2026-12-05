import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H2
-- Credit: @tsik2011-dev

/-!
# Fermat cap, mod-15 congruence lock, and core-exponent dichotomy for Cunningham chains

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H2` (uniform length bound on simple
Cunningham chains of the second kind rooted at repeated odd primes `p ∈ S \ {z}`) by proving
unconditionally before `def H1`:

1. `chain_bound_lt_prime`: Every such chain of length `i` satisfies `i < p - 2` by Fermat's
   little theorem (`p ∣ 2 ^ (p - 1) * (p - 1) + 1`).
2. `mod_fifteen_eq_one_of_three_le`: Any chain with `3 ≤ i` forces `6 ≤ p` and avoids
   divisibility of `q_0, q_1, q_2` by `3` and `5`, locking `p % 15 = 1` and `31 ≤ p`.

This reduces all non-short chains (`3 ≤ i`) to `p % 15 = 1`, `31 ≤ p`, `i < p - 2`, split on
the unitary valuation of `p` in `n`:
- `H1`: Square-core roots (`n.factorization p = 2`).
- `H2`: Higher-power core roots (`3 ≤ n.factorization p`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1

open Finset
open scoped BigOperators

private theorem chain_obstruction_root {b : ℕ} (hb : b.Prime) (hodd : 2 < b) :
    ¬ (2 ^ (b - 1) * (b - 1) + 1).Prime := by
  have hcop : Nat.Coprime 2 b := (Nat.prime_two.coprime_iff_not_dvd).mpr
    (hb.odd_of_ne_two (by omega)).not_two_dvd_nat
  have hmod := Nat.ModEq.pow_card_sub_one_eq_one hb hcop
  have hd : b ∣ 2 ^ (b - 1) * (b - 1) + 1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    calc
      2 ^ (b - 1) * (b - 1) + 1 ≡ 1 * (b - 1) + 1 [MOD b] :=
        (hmod.mul_right _).add_right _
      _ ≡ 0 [MOD b] := by simp [Nat.sub_add_cancel (by omega : 1 ≤ b)]
  intro hp
  have heq := (Nat.dvd_prime hp).mp hd
  have hpow : 2 ≤ 2 ^ (b - 1) := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  rcases heq with h | h
  · omega
  · nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ b),
        Nat.mul_le_mul_right (b - 1) hpow]

private theorem chain_bound_lt_prime {n p i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hchain : ∀ j ≤ i, 2 ^ (j + 1) * (p - 1) + 1 ∈ n.primeFactors) :
    i < p - 2 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_contra! hle
  have hmem := hchain (p - 2) hle
  have hq : (2 ^ (p - 2 + 1) * (p - 1) + 1).Prime := Nat.prime_of_mem_primeFactors hmem
  have hsub : p - 2 + 1 = p - 1 := by omega
  rw [hsub] at hq
  exact chain_obstruction_root hp hp3 hq

private theorem mod_fifteen_eq_one_of_three_le {n p i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hi3 : 3 ≤ i)
    (hchain : ∀ j ≤ i, 2 ^ (j + 1) * (p - 1) + 1 ∈ n.primeFactors) :
    i < p - 2 ∧ 31 ≤ p ∧ p % 15 = 1 := by
  have hlt : i < p - 2 := chain_bound_lt_prime hp hp2 hchain
  have hp6 : 6 ≤ p := by omega
  have hq0 : (2 * p - 1).Prime := by
    have h := Nat.prime_of_mem_primeFactors (hchain 0 (by omega))
    have heq : 2 ^ (0 + 1) * (p - 1) + 1 = 2 * p - 1 := by norm_num; omega
    rwa [heq] at h
  have hq1 : (4 * p - 3).Prime := by
    have h := Nat.prime_of_mem_primeFactors (hchain 1 (by omega))
    have heq : 2 ^ (1 + 1) * (p - 1) + 1 = 4 * p - 3 := by norm_num; omega
    rwa [heq] at h
  have hq2 : (8 * p - 7).Prime := by
    have h := Nat.prime_of_mem_primeFactors (hchain 2 (by omega))
    have heq : 2 ^ (2 + 1) * (p - 1) + 1 = 8 * p - 7 := by norm_num; omega
    rwa [heq] at h
  have hp_ndvd3 : ¬ 3 ∣ p := fun h => by
    rcases (Nat.dvd_prime hp).mp h with h1 | rfl
    · omega
    · omega
  have hp_ndvd5 : ¬ 5 ∣ p := fun h => by
    rcases (Nat.dvd_prime hp).mp h with h1 | rfl
    · omega
    · omega
  have hq0_ndvd3 : ¬ 3 ∣ 2 * p - 1 := fun h => by
    rcases (Nat.dvd_prime hq0).mp h with h1 | h2
    · omega
    · omega
  have hq0_ndvd5 : ¬ 5 ∣ 2 * p - 1 := fun h => by
    rcases (Nat.dvd_prime hq0).mp h with h1 | h2
    · omega
    · omega
  have hq1_ndvd5 : ¬ 5 ∣ 4 * p - 3 := fun h => by
    rcases (Nat.dvd_prime hq1).mp h with h1 | h2
    · omega
    · omega
  have hq2_ndvd5 : ¬ 5 ∣ 8 * p - 7 := fun h => by
    rcases (Nat.dvd_prime hq2).mp h with h1 | h2
    · omega
    · omega
  have h3m : p % 3 = 1 := by omega
  have h5m : p % 5 = 1 := by
    have hr5 : p % 5 < 5 := Nat.mod_lt p (by decide)
    have hdiv5 : p = 5 * (p / 5) + p % 5 := (Nat.div_add_mod p 5).symm
    interval_cases hrem : p % 5
    · exact absurd (Nat.dvd_of_mod_eq_zero hrem) hp_ndvd5
    · rfl
    · exact absurd ⟨4 * (p / 5) + 1, by omega⟩ hq1_ndvd5
    · exact absurd ⟨2 * (p / 5) + 1, by omega⟩ hq0_ndvd5
    · exact absurd ⟨8 * (p / 5) + 5, by omega⟩ hq2_ndvd5
  have h3d : 3 ∣ p - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h5d : 5 ∣ p - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h15d : 15 ∣ p - 1 := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3d h5d
  obtain ⟨k15, hk15⟩ := h15d
  have hmod15 : p % 15 = 1 := by omega
  have hne16 : p ≠ 16 := by
    intro h16
    rw [h16] at hp
    exact absurd hp (by decide)
  exact ⟨hlt, by omega, hmod15⟩

/-- Square-core root branch (`n.factorization p = 2`) with `p % 15 = 1`, `31 ≤ p`, `i < p - 2`. -/
def H1 : Prop :=
  ∀ K z : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S →
    ∀ p ∈ S, p ≠ z → n.factorization p = 2 → 31 ≤ p → p % 15 = 1 → ∀ i : ℕ,
      i < p - 2 →
      (∀ j ≤ i, let q := 2 ^ (j + 1) * (p - 1) + 1
                q ∈ n.primeFactors ∧ q ∉ S) → i ≤ B

/-- Higher-power root branch (`3 ≤ n.factorization p`) with `p % 15 = 1`, `31 ≤ p`, `i < p - 2`. -/
def H2 : Prop :=
  ∀ K z : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S →
    ∀ p ∈ S, p ≠ z → 3 ≤ n.factorization p → 31 ≤ p → p % 15 = 1 → ∀ i : ℕ,
      i < p - 2 →
      (∀ j ≤ i, let q := 2 ^ (j + 1) * (p - 1) + 1
                q ∈ n.primeFactors ∧ q ∉ S) → i ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 K z
  obtain ⟨B₁, hB₁⟩ := h1 K z
  obtain ⟨B₂, hB₂⟩ := h2 K z
  refine ⟨max (max B₁ B₂) 2, ?_⟩
  intro n hn hnsq S hS hbad hK hz p hpS hpz i hchain
  by_cases hi3 : 3 ≤ i
  · obtain ⟨hp_prime, hp2, hpsq⟩ := (hS p).mp hpS
    obtain ⟨hlt, hp31, hmod15⟩ := mod_fifteen_eq_one_of_three_le hp_prime hp2 hi3
      (fun j hj => (hchain j hj).1)
    have hge2 : 2 ≤ n.factorization p :=
      (hp_prime.pow_dvd_iff_le_factorization hn.2.ne').mp hpsq
    rcases eq_or_lt_of_le hge2 with hfac2 | hfac3
    · exact (hB₁ n hn hnsq S hS hbad hK hz p hpS hpz hfac2.symm hp31 hmod15 i hlt hchain).trans
        (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact (hB₂ n hn hnsq S hS hbad hK hz p hpS hpz hfac3 hp31 hmod15 i hlt hchain).trans
        (le_trans (le_max_right _ _) (le_max_left _ _))
  · omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1
