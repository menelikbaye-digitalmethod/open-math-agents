import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2
-- Credit: @tsik2011-dev

/-!
# Mod-32 seed valuation and forced 65537-core dichotomy for the 19-core simple-parent branch

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2` by splitting on `32 ∣ padicValNat 2 n`
given `16 ∣ padicValNat 2 n` and `16 ≤ padicValNat 2 n`.

Unconditionally proved below (`fermat_65537_mem_core_of_not_32_dvd`):
Whenever `¬ 32 ∣ padicValNat 2 n`, writing `padicValNat 2 n = 16 * (2 * j + 1)` yields
`65537 = 2 ^ 16 + 1 ∣ 1 + 2 ^ padicValNat 2 n ∣ 2 * n`. Since `65537` is an odd prime distinct
from `3` and `5` with `65537 % 3 = 2`, the residue condition forces `65537 ∈ S` (`65537 ^ 2 ∣ n`)
and `padicValNat 2 n % 32 = 16`.

This decomposes `R2.H2` cleanly into:
- `H1`: `padicValNat 2 n % 32 = 16` with forced core prime `65537 ∈ S` (`65537 ^ 2 ∣ n`).
- `H2`: `32 ≤ padicValNat 2 n` and `32 ∣ padicValNat 2 n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1

open scoped Classical

theorem fermat_65537_mem_core_of_not_32_dvd {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ha16 : 16 ≤ padicValNat 2 n) (h16 : 16 ∣ padicValNat 2 n)
    (honly5 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1)
    (hnot32 : ¬ 32 ∣ padicValNat 2 n) :
    padicValNat 2 n % 32 = 16 ∧ 65537 ∈ S ∧ 65537 ^ 2 ∣ n := by
  have hpos : 0 < n := hn.2
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hbal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.prod_eq_two_mul_up hn
  have hseed : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
    rw [← hbal, ← h2fac]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  obtain ⟨k, hk⟩ := h16
  have hk_odd : Odd k := by
    rw [Nat.odd_iff]
    omega
  obtain ⟨j, rfl⟩ := hk_odd
  have h65537_seed : 65537 ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [hk, pow_mul, add_comm]
    have h65536 : (2 ^ 16 : ℕ) = 65536 := by decide
    rw [h65536]
    have hd : (65536 + 1 : ℕ) ∣ 65536 ^ (2 * j + 1) + 1 ^ (2 * j + 1) :=
      Odd.nat_add_dvd_pow_add_pow 65536 1 ⟨j, rfl⟩
    simpa using hd
  have h65537p : Nat.Prime 65537 := by norm_num
  have h65537n : 65537 ∣ n := by
    have := h65537_seed.trans hseed
    exact (h65537p.dvd_mul.mp this).resolve_left (by decide)
  have h65537mem : 65537 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h65537p, h65537n, hpos.ne'⟩
  have h65537S : 65537 ∈ S := by
    by_contra hnotS
    have hmod := honly5 65537 h65537mem (by decide) (by decide) (by decide) hnotS
    omega
  refine ⟨by omega, h65537S, ((hS 65537).mp h65537S).2.2⟩

/-- Mod-32 residue `16` branch with forced repeated Fermat prime `65537 ∈ S`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → padicValNat 2 n % 32 = 16 → 65537 ∈ S → 65537 ^ 2 ∣ n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 37 ≤ p ∧ p % 114 = 37 ∧ 19 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

/-- Higher 2-adic divisibility branch with `32 ≤ padicValNat 2 n` and `32 ∣ padicValNat 2 n`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    32 ≤ padicValNat 2 n → 32 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 37 ≤ p ∧ p % 114 = 37 ∧ 19 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.H2 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hnsq S hS hSz hSprod ha16 h16 h3 h5 h7 h19 hnot13 honly5 hq hp
  by_cases h32 : 32 ∣ padicValNat 2 n
  · have ha32 : 32 ≤ padicValNat 2 n := by
      obtain ⟨m, hm⟩ := h32
      omega
    exact (hA₂ n hn hnsq S hS hSz hSprod ha32 h32 h3 h5 h7 h19 hnot13 honly5 hq hp).trans
      (le_max_right _ _)
  · obtain ⟨hmod, h65537S, h65537sq⟩ :=
      fermat_65537_mem_core_of_not_32_dvd hn hS ha16 h16 honly5 h32
    exact (hA₁ n hn hnsq S hS hSz hSprod ha16 hmod h65537S h65537sq h3 h5 h7 h19 hnot13 honly5
      hq hp).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1
