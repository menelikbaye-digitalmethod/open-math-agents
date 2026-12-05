import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H3
-- Credit: @tsik2011-dev

/-!
# Mod-8 vs 64-divisibility dichotomy and forced prime 41 for 4 | e in the pure 3-core

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H3` (`4 ∣ e`, `44 ≤ e`, excluding the listed
odd-multiplier divisors `d ∈ {6, 8, ..., 39}`) by proving unconditionally before `def H1`:

1. `mod64_or_mod8_of_four_dvd`: Since `d ∈ {8, 16, 32}` belong to the excluded Finset,
   any `e` with `4 ∣ e` and `44 ≤ e` must satisfy either `e % 8 = 4` or `64 ∣ e ∧ 64 ≤ e`.
2. `forty_one_dvd_of_mod_eight_eq_four`: When `e % 8 = 4`, writing `e = 4 * (2 * k + 1)` yields
   `41 ∣ 81 + 1 ∣ 81 ^ (2 * k + 1) + 1 = 1 + 3 ^ e ∣ 2 * n`, forcing `41 ∣ 1 + 3 ^ e`,
   `41 ∣ n`, and `n.factorization 41 = 1` (since `41 ≠ 2, 3`).

This cleanly splits `H3` into:
- `H1`: `e % 8 = 4` with forced simple prime `41 ∈ n.primeFactors`, `41 ∣ 1 + 3 ^ e`, `n.factorization 41 = 1`.
- `H2`: Higher 2-power exponent divisibility `64 ∣ e` and `64 ≤ e`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H3_R1

open scoped Classical

private theorem forty_one_dvd_of_mod_eight_eq_four {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (honly3 : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 3)
    (hmod8 : n.factorization 3 % 8 = 4) :
    41 ∣ 1 + 3 ^ n.factorization 3 ∧ 41 ∣ n ∧ n.factorization 41 = 1 := by
  have hpos : 0 < n := hn.2
  set e := n.factorization 3
  have hk_eq : e = 4 * (2 * (e / 8) + 1) := by omega
  have h41_shift : 41 ∣ 1 + 3 ^ e := by
    rw [hk_eq, pow_mul, add_comm]
    have h81 : (3 ^ 4 : ℕ) = 81 := by decide
    rw [h81]
    have hd : (81 + 1 : ℕ) ∣ 81 ^ (2 * (e / 8) + 1) + 1 ^ (2 * (e / 8) + 1) :=
      Odd.nat_add_dvd_pow_add_pow 81 1 ⟨e / 8, rfl⟩
    have h41_82 : 41 ∣ 81 + 1 := by decide
    simpa using h41_82.trans hd
  have h3dvd : 3 ∣ n :=
    (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((honly3 3).mpr rfl).2.2
  have h3mem : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hpos.ne'⟩
  have hbal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have hshift_dvd : 1 + 3 ^ e ∣ 2 * n := by
    rw [← hbal]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h3mem
  have h41_p : Nat.Prime 41 := by norm_num
  have h41_n : 41 ∣ n :=
    (h41_p.dvd_mul.mp (h41_shift.trans hshift_dvd)).resolve_left (by decide)
  have h41_fac : n.factorization 41 = 1 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3.simple_factorization_eq_one
      hpos honly3 h41_p (by decide) (by decide) h41_n
  exact ⟨h41_shift, h41_n, h41_fac⟩

private theorem mod64_or_mod8_of_four_dvd {e : ℕ} (he44 : 44 ≤ e) (h4 : 4 ∣ e)
    (hexc : ∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), e % (2 * d) ≠ d) :
    e % 8 = 4 ∨ (64 ∣ e ∧ 64 ≤ e) := by
  by_cases hmod8 : e % 8 = 4
  · exact Or.inl hmod8
  · right
    have h8 : e % 16 ≠ 8 := hexc 8 (by decide)
    have h16 : e % 32 ≠ 16 := hexc 16 (by decide)
    have h32 : e % 64 ≠ 32 := hexc 32 (by decide)
    have h64 : 64 ∣ e := by omega
    obtain ⟨m, hm⟩ := h64
    exact ⟨⟨m, hm⟩, by omega⟩

/-- `e % 8 = 4` branch with forced simple prime `41 ∣ 1 + 3 ^ e` (`41 ∣ n`, `n.factorization 41 = 1`). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    44 ≤ n.factorization 3 → n.factorization 3 % 8 = 4 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (1 + 3 ^ n.factorization 3).factorization 2 = 1 →
    padicValNat 2 n =
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    ¬ 5 ∣ 1 + 3 ^ n.factorization 3 →
    41 ∣ 1 + 3 ^ n.factorization 3 → 41 ∣ n → n.factorization 41 = 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 3 ^ n.factorization 3 → q % 8 = 1) →
    padicValNat 2 n ≤ A

/-- Higher 2-power exponent branch (`64 ∣ e` and `64 ≤ e`). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    64 ≤ n.factorization 3 → 64 ∣ n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (1 + 3 ^ n.factorization 3).factorization 2 = 1 →
    padicValNat 2 n =
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    ¬ 5 ∣ 1 + 3 ^ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 3 ^ n.factorization 3 → q % 8 = 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3.H3 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn honly3 he44 h4 hexc hv2 hbud hnot5 hmod8q
  rcases mod64_or_mod8_of_four_dvd he44 h4 hexc with hmod8 | ⟨h64dvd, h64le⟩
  · obtain ⟨h41s, h41n, h41f⟩ := forty_one_dvd_of_mod_eight_eq_four hn honly3 hmod8
    exact (hA₁ n hn honly3 he44 hmod8 hexc hv2 hbud hnot5 h41s h41n h41f hmod8q).trans
      (le_max_left _ _)
  · exact (hA₂ n hn honly3 h64le h64dvd hexc hv2 hbud hnot5 hmod8q).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H3_R1
