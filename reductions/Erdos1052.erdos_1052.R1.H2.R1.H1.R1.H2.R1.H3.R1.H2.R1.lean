import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1

/-! For the unique repeated odd prime 5 with even exponent e, each odd prime
factor of 1 + 5^e is 1 modulo 3. Indeed its odd part is 1 modulo 3, so
a factor 2 modulo 3 would have a second such factor counted with multiplicity.
A repeated factor contradicts simplicity. Two distinct factors both contribute
3 via their unitary divisor sums, contradicting simplicity of 3.
This removes four further entire valuation classes of e. In the two low
valuation classes the forced simple-prime chains start at 13 and 313.
Their contributions also forbid a = 6 modulo 12 and a = 26 modulo 52,
respectively, for a = v₂(n). -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 4 = 2 → 13 ∣ n → 7 ∣ n → padicValNat 2 n % 12 ≠ 6 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n → padicValNat 2 n % 52 ≠ 26 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    1024 ∣ n.factorization 5 → n.factorization 5 % 4096 ≠ 2048 →
    n.factorization 5 % 16384 ≠ 8192 → n.factorization 5 % 65536 ≠ 32768 →
    padicValNat 2 n ≤ A

theorem core_residue {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hev : Even e) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 1 + 5 ^ e) : p % 3 = 1 := by
  obtain ⟨j, hj⟩ := hev
  have hmod : 5 ^ e ≡ 1 [MOD 12] := by
    rw [hj, ← two_mul, pow_mul]
    simpa using (show 5 ^ 2 ≡ 1 [MOD 12] by decide).pow j
  change 5 ^ e % 12 = 1 at hmod
  let u := (1 + 5 ^ e) / 2
  have hU : 1 + 5 ^ e = 2 * u := by dsimp [u]; omega
  have hu6 : u % 6 = 1 := by dsimp [u]; omega
  rw [hU] at hd
  have hpu : p ∣ u := (hp.dvd_mul.mp hd).resolve_left
    (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  obtain ⟨v, hv⟩ := hpu
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.dvd_of_mod_eq_zero h0).trans (show p ∣ u from ⟨v, hv⟩)
    omega
  by_contra hne
  have hpmod : p % 3 = 2 := by omega
  have hvmod : v % 3 = 2 := by
    have hrem : (p * v) % 3 = 1 := by rw [← hv]; omega
    rw [Nat.mul_mod, hpmod] at hrem
    omega
  obtain ⟨q, hq, hqv, hqmod⟩ := exists_prime_mod3 v hvmod
  have hqU : q ∣ u := hv ▸ (hqv.mul_left p)
  have hq2 : q ≠ 2 := by rintro rfl; omega
  have hn5 : ∀ r : ℕ, r ∣ 1 + 5 ^ e → r ≠ 5 := by
    intro r hr h5
    subst r
    have he0 : e ≠ 0 := by
      rintro rfl
      norm_num at hr
    have := (Nat.dvd_add_left (dvd_pow_self 5 he0)).mp hr
    omega
  have hpD : p ∣ 1 + 5 ^ e := hU ▸ hd
  have hqD : q ∣ 1 + 5 ^ e := hU ▸ hqU.mul_left 2
  have hp5 : p ∉ ({5} : Finset ℕ) := by simpa using hn5 p hpD
  have hq5 : q ∉ ({5} : Finset ℕ) := by simpa using hn5 q hqD
  obtain ⟨_, _, unique, _, _, _, member, _⟩ := facts hP (hK5 e) E
  have heq := unique 3 Nat.prime_three (by decide) (by decide)
    p (member p hp hp2 hp5 hpD) q (member q hq hq2 hq5 hqD) (by omega) (by omega)
  subst q
  have hs : p * p ∣ u := by rw [hv]; exact mul_dvd_mul_left p hqv
  have hsq : p * p ∣ 1 + 5 ^ e := hU ▸ hs.mul_left 2
  exact S_sq hP (hK5 e) E hp hp2 hp5 ((hsq.mul_left _).mul_right _)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn h5 he hev sieve oddA mod14 fermat
  let e := n.factorization 5
  obtain ⟨hP, _, E⟩ := setup hn h5
  have residue := fun p hp hp2 hd => core_residue hP E hev (p := p) hp hp2 hd
  obtain ⟨nextPrime, _, _, noOverlap, _, _, member, _⟩ := facts hP (hK5 e) E
  have divides : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)), p ∣ n :=
    fun _ h => Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)
  by_cases h2 : e % 4 = 2
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2) h2
    have h13 := member 13 (by norm_num) (by decide) (by decide)
      ((by decide : 13 ∣ 1 + 5 ^ 2).trans hd)
    have h7 := nextPrime 7 (by norm_num) (by decide) (by decide) 13 h13 (by decide)
    have h6 : padicValNat 2 n % 12 ≠ 6 := by
      intro ha
      have ha13 := (show 13 ∣ 2 ^ 6 + 1 by decide).trans
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1.tpd (d := 6) ha)
      have he13 := (show 13 ∣ 1 + 5 ^ 2 by decide).trans hd
      exact S_sq hP (hK5 e) E (by norm_num : Nat.Prime 13) (by decide) (by decide)
        ((mul_dvd_mul ha13 he13).mul_right _)
    exact (hA n hn h5 he hev sieve oddA mod14 fermat residue h2
      (divides _ h13) (divides _ h7) h6).trans (le_max_left _ _)
  by_cases h4 : e % 8 = 4
  · have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 4) h4
    have h313 := member 313 (by norm_num) (by decide) (by decide)
      ((by decide : 313 ∣ 1 + 5 ^ 4).trans hd)
    have h157 := nextPrime 157 (by norm_num) (by decide) (by decide) 313 h313 (by decide)
    have h79 := nextPrime 79 (by norm_num) (by decide) (by decide) 157 h157 (by decide)
    have h26 : padicValNat 2 n % 52 ≠ 26 := by
      intro ha
      have ha157 := (show 157 ∣ 2 ^ 26 + 1 by decide).trans
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1.tpd (d := 26) ha)
      exact noOverlap 157 (by norm_num) (by decide) (by decide) ha157 313 h313 (by decide)
    exact (hB n hn h5 he hev sieve oddA mod14 fermat residue h4
      (divides _ h313) (divides _ h157) (divides _ h79) h26).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have forbidden (d p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2)
      (hd : p ∣ 1 + 5 ^ d) : e % (2 * d) ≠ d := by
    intro h
    have := residue p hp hp2 (hd.trans (one_add_pow_dvd_of_odd_mul h))
    omega
  have x512 := forbidden 512 19457 (by norm_num) (by decide) (by decide) (by
    apply (ZMod.natCast_eq_zero_iff _ 19457).mp
    push_cast
    reduce_mod_char)
  have x2048 := forbidden 2048 1503233 (by norm_num) (by decide) (by decide) (by
    apply (ZMod.natCast_eq_zero_iff _ 1503233).mp
    push_cast
    reduce_mod_char)
  have x8192 := forbidden 8192 163841 (by norm_num) (by decide) (by decide) (by
    apply (ZMod.natCast_eq_zero_iff _ 163841).mp
    push_cast
    reduce_mod_char)
  have x32768 := forbidden 32768 65537 (by norm_num) (by decide) (by decide) (by
    apply (ZMod.natCast_eq_zero_iff _ 65537).mp
    push_cast
    reduce_mod_char)
  have h1024 : 1024 ∣ e := by
    have he2 : e % 2 = 0 := Nat.even_iff.mp hev
    have s8 : e % 16 ≠ 8 := sieve 8 (by decide) (by decide) (by decide)
    have s16 : e % 32 ≠ 16 := sieve 16 (by decide) (by decide) (by decide)
    have s32 : e % 64 ≠ 32 := sieve 32 (by decide) (by decide) (by decide)
    have s64 : e % 128 ≠ 64 := sieve 64 (by decide) (by decide) (by decide)
    have s128 : e % 256 ≠ 128 := sieve 128 (by decide) (by decide) (by decide)
    have s256 : e % 512 ≠ 256 := sieve 256 (by decide) (by decide) (by decide)
    have z4 : e % 4 = 0 := by
      clear * - he2 h2
      omega
    have z8 : e % 8 = 0 := by
      clear * - z4 h4
      omega
    have z16 : e % 16 = 0 := by
      clear * - z8 s8
      omega
    have z32 : e % 32 = 0 := by
      clear * - z16 s16
      omega
    have z64 : e % 64 = 0 := by
      clear * - z32 s32
      omega
    have z128 : e % 128 = 0 := by
      clear * - z64 s64
      omega
    have z256 : e % 256 = 0 := by
      clear * - z128 s128
      omega
    have z512 : e % 512 = 0 := by
      clear * - z256 s256
      omega
    clear * - z512 x512
    omega
  exact (hC n hn h5 he hev sieve oddA mod14 fermat residue h1024 x2048 x8192 x32768).trans
    ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
