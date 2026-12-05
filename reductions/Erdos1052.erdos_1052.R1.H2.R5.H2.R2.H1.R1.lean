import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2
import Mathlib

/-!
# Mod-4 2-Adic Trichotomy & Exact Unique 3-Supplier Law for Simple `p = 3` Bottom (`R1.H2.R5.H2.R2.H1.R1`)

Reduces `OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2.H1` (unitary perfect numbers with non-squarefree
odd part, `n.factorization 3 = 1`, `2 ≤ a = padicValNat 2 n`, `2 ^ a + 1 ∣ n`, `¬ 9 ∣ 2 ^ a + 1`)
by proving unconditionally:

1. **Odd-`a` threshold & global `2 (mod 3)` even-exponent forcing**:
   when `Odd a`, `2 ≤ a` and `¬ 3 ∣ a` force `5 ≤ a`, `(2 ^ a + 1) / 3` is an odd divisor of `n`
   at least `11` and coprime to `3`, every odd prime `r ∣ n` with `r % 3 = 2` has even exponent
   `2 ≤ n.factorization r`, and every simple odd prime `r ≠ 3` dividing `n` satisfies `r % 3 = 1`.
2. **Exact unique 3-supplier theorem for `Even a` (`unique_three_supplier_of_even`)**:
   when `Even a`, `(2 ^ a + 1) % 3 = 2`, while `1 + 3 ^ 1 = 4` is also coprime to `3`. Because
   `(2 * n).factorization 3 = n.factorization 3 = 1`, there exists a unique prime `q₀ ∈ n.primeFactors`
   with `5 ≤ q₀`, `q₀ % 3 = 2`, `Odd (n.factorization q₀)`, and `(1 + q₀ ^ v_{q₀}(n)).factorization 3 = 1`;
   every other prime `r ∈ n.primeFactors` satisfies `¬ 3 ∣ 1 + r ^ n.factorization r` (forcing even
   exponent on all `r ≠ 2, q₀` with `r % 3 = 2`).
3. **Mod-4 seed split on `Even a`**:
   - `a % 4 = 2` forces `5 ∣ 2 ^ a + 1 ∣ n` (`5 ∈ n.primeFactors`),
   - `4 ∣ a` forces `4 ≤ a` and `¬ 5 ∣ 2 ^ a + 1`.

This splits `R1.H2.R5.H2.R2.H1` into three crisp structural regimes `H1` (`Odd a`, `5 ≤ a`),
`H2` (`a % 4 = 2`, `5 ∈ n.primeFactors`, unique 3-supplier `q₀`), and `H3` (`4 ∣ a`, `4 ≤ a`,
unique 3-supplier `q₀`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H1_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

/-- Odd-`a` regime (`5 ≤ a`, `¬ 3 ∣ a`): `3 ∣ 2 ^ a + 1` saturates `v₃(n) = 1`, forcing even
exponents on all `r ≡ 2 (mod 3)` and `r ≡ 1 (mod 3)` on all simple odd primes `r ≠ 3`. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) → 3 ∈ n.primeFactors → n.factorization 3 = 1 →
    5 ≤ a → Odd a → ¬ 3 ∣ a →
    2 ^ a + 1 ∣ n → ¬ 9 ∣ 2 ^ a + 1 →
    11 ≤ (2 ^ a + 1) / 3 → ¬ 3 ∣ (2 ^ a + 1) / 3 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → r % 3 = 2 → Even (n.factorization r) ∧ 2 ≤ n.factorization r) →
    (∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 → r % 3 = 1) →
    a ≤ A₁

/-- Even-`a` regime with `a % 4 = 2`: `5 ∈ n.primeFactors`, together with a unique `3`-supplier
prime `q₀ ≥ 5` (`q₀ % 3 = 2`, `Odd v_{q₀}(n)`, `v₃(1 + q₀^{v_{q₀}(n)}) = 1`) and even exponents on
all other `r ≡ 2 (mod 3)`. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) → 3 ∈ n.primeFactors → n.factorization 3 = 1 →
    2 ≤ a → a % 4 = 2 → 2 ^ a + 1 ∣ n → 5 ∈ n.primeFactors →
    (∃ q₀ ∈ n.primeFactors, 5 ≤ q₀ ∧ q₀ % 3 = 2 ∧ Odd (n.factorization q₀) ∧
      (1 + q₀ ^ n.factorization q₀).factorization 3 = 1 ∧
      ∀ r ∈ n.primeFactors, r ≠ q₀ → ¬ 3 ∣ 1 + r ^ n.factorization r) →
    a ≤ A₂

/-- Even-`a` regime with `4 ∣ a` (`4 ≤ a`, `¬ 5 ∣ 2 ^ a + 1`), together with a unique `3`-supplier
prime `q₀ ≥ 5` (`q₀ % 3 = 2`, `Odd v_{q₀}(n)`, `v₃(1 + q₀^{v_{q₀}(n)}) = 1`). -/
def H3 : Prop :=
  ∃ A₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) → 3 ∈ n.primeFactors → n.factorization 3 = 1 →
    4 ≤ a → 4 ∣ a → 2 ^ a + 1 ∣ n → ¬ 5 ∣ 2 ^ a + 1 →
    (∃ q₀ ∈ n.primeFactors, 5 ≤ q₀ ∧ q₀ % 3 = 2 ∧ Odd (n.factorization q₀) ∧
      (1 + q₀ ^ n.factorization q₀).factorization 3 = 1 ∧
      ∀ r ∈ n.primeFactors, r ≠ q₀ → ¬ 3 ∣ 1 + r ^ n.factorization r) →
    a ≤ A₃

lemma even_exp_of_mod3_eq_two {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r ∈ n.primeFactors) (hmod : r % 3 = 2)
    (hno3 : ¬ 3 ∣ 1 + r ^ n.factorization r) :
    Even (n.factorization r) ∧ 2 ≤ n.factorization r := by
  have he_pos : 1 ≤ n.factorization r :=
    (Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
  have he_even : Even (n.factorization r) := by
    by_contra hne
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hne
    have hpow : r ^ n.factorization r % 3 = 2 := by
      have hsq : r ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod, hmod]
      rw [hk, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hmod]; decide
    exact hno3 (by omega)
  obtain ⟨m, hm⟩ := he_even
  exact ⟨⟨m, hm⟩, by omega⟩

lemma simple_mod3_eq_one {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r ∈ n.primeFactors) (hr3 : r ≠ 3) (hfac : n.factorization r = 1)
    (hno3 : ¬ 3 ∣ 1 + r ^ n.factorization r) :
    r % 3 = 1 := by
  have hrP := Nat.prime_of_mem_primeFactors hr
  have hnd3 : ¬ 3 ∣ r := fun hd => hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hrP).mp hd).symm
  have hmod_ne0 : r % 3 ≠ 0 := fun h => hnd3 (Nat.dvd_of_mod_eq_zero h)
  by_contra hne1
  have hmod2 : r % 3 = 2 := by omega
  have ⟨_, hge2⟩ := even_exp_of_mod3_eq_two hn hr hmod2 hno3
  omega

lemma five_dvd_of_mod4_eq_two {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  have h1 : a = 4 * (a / 4) + 2 := by omega
  have hmod : (2 ^ a) % 5 = 4 := by
    have h4 : (2 ^ 4 : ℕ) % 5 = 1 := by decide
    rw [h1, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h4, one_pow]; decide
  omega

lemma not_five_dvd_of_four_dvd {a : ℕ} (ha : 4 ∣ a) : ¬ 5 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := ha
  have hmod : (2 ^ (4 * k)) % 5 = 1 := by
    have h4 : (2 ^ 4 : ℕ) % 5 = 1 := by decide
    rw [pow_mul, Nat.pow_mod, h4, one_pow]; decide
  omega

lemma unique_three_supplier_of_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hv3 : n.factorization 3 = 1) (ha_even : Even (padicValNat 2 n)) :
    ∃ q₀ ∈ n.primeFactors, 5 ≤ q₀ ∧ q₀ % 3 = 2 ∧ Odd (n.factorization q₀) ∧
      (1 + q₀ ^ n.factorization q₀).factorization 3 = 1 ∧
      ∀ r ∈ n.primeFactors, r ≠ q₀ → ¬ 3 ∣ 1 + r ^ n.factorization r := by
  have hprod := prod_eq_two_mul hn
  have hsum3 : ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 3 = 1 := by
    have h1 := congrArg (fun m => m.factorization 3) hprod
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add, hv3] at h1
    exact h1
  have hex : ∃ q₀ ∈ n.primeFactors, 0 < (1 + q₀ ^ n.factorization q₀).factorization 3 := by
    by_contra hall
    push_neg at hall
    have hzero : ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 3 = 0 :=
      Finset.sum_eq_zero fun q hq => Nat.eq_zero_of_le_zero (hall q hq)
    omega
  obtain ⟨q₀, hq₀_mem, hq₀_pos⟩ := hex
  have hsplit := Finset.add_sum_erase n.primeFactors
    (fun q => (1 + q ^ n.factorization q).factorization 3) hq₀_mem
  rw [hsum3] at hsplit
  have hq₀_eq1 : (1 + q₀ ^ n.factorization q₀).factorization 3 = 1 := by omega
  have hrest_zero : ∑ r ∈ n.primeFactors.erase q₀, (1 + r ^ n.factorization r).factorization 3 = 0 := by omega
  have hother : ∀ r ∈ n.primeFactors, r ≠ q₀ → ¬ 3 ∣ 1 + r ^ n.factorization r := by
    intro r hr hrne h3r
    have hr_erase : r ∈ n.primeFactors.erase q₀ := Finset.mem_erase.mpr ⟨hrne, hr⟩
    have hle := Finset.single_le_sum (f := fun q => (1 + q ^ n.factorization q).factorization 3)
      (fun _ _ => Nat.zero_le _) hr_erase
    have hpos : 1 ≤ (1 + r ^ n.factorization r).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd (by positivity) h3r
    omega
  have h3_dvd_q₀ : 3 ∣ 1 + q₀ ^ n.factorization q₀ :=
    (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mpr (by omega)
  have hq₀_ne2 : q₀ ≠ 2 := by
    rintro rfl
    have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    rw [hfac2] at h3_dvd_q₀
    obtain ⟨m, hm⟩ := ha_even
    have hmod : (2 ^ (m + m)) % 3 = 1 := by
      have hsq : (2 ^ 2 : ℕ) % 3 = 1 := by decide
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]; decide
    rw [hm] at h3_dvd_q₀
    omega
  have hq₀_ne3 : q₀ ≠ 3 := by
    rintro rfl
    rw [hv3] at h3_dvd_q₀
    omega
  have hq₀P : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
  have hq₀_ge5 : 5 ≤ q₀ := by
    have hge2 := hq₀P.two_le
    have hne4 : q₀ ≠ 4 := by rintro rfl; exact absurd hq₀P (by decide)
    omega
  have hq₀_mod3 : q₀ % 3 = 2 := by
    have hnd3 : ¬ 3 ∣ q₀ := fun hd => hq₀_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₀P).mp hd).symm
    have hne0 : q₀ % 3 ≠ 0 := fun h => hnd3 (Nat.dvd_of_mod_eq_zero h)
    by_contra hne2
    have hm1 : q₀ % 3 = 1 := by omega
    have hpow1 : (q₀ ^ n.factorization q₀) % 3 = 1 := by
      rw [Nat.pow_mod, hm1, one_pow]; decide
    omega
  have hq₀_odd : Odd (n.factorization q₀) := by
    by_contra hnotodd
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnotodd
    have hpow1 : (q₀ ^ (m + m)) % 3 = 1 := by
      have hsq : (q₀ ^ 2) % 3 = 1 := by rw [sq, Nat.mul_mod, hq₀_mod3]
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]; decide
    rw [hm] at h3_dvd_q₀
    omega
  exact ⟨q₀, hq₀_mem, hq₀_ge5, hq₀_mod3, hq₀_odd, hq₀_eq1, hother⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2.H1 := by
  rintro ⟨A₁, h1⟩ ⟨A₂, h2⟩ ⟨A₃, h3⟩
  refine ⟨max (max A₁ A₂) A₃, fun n hn hsq h3mem hv3 ha2 hseed hno9 hodd_law => ?_⟩
  set a := padicValNat 2 n
  rcases Nat.even_or_odd a with ha_ev | ha_odd
  · have hsup := unique_three_supplier_of_even hn hv3 ha_ev
    by_cases h4a : 4 ∣ a
    · have ha4 : 4 ≤ a := by obtain ⟨m, hm⟩ := h4a; omega
      have hno5 : ¬ 5 ∣ 2 ^ a + 1 := not_five_dvd_of_four_dvd h4a
      exact (h3 n hn hsq h3mem hv3 ha4 h4a hseed hno5 hsup).trans (le_max_right _ _)
    · have ha_mod4 : a % 4 = 2 := by obtain ⟨m, hm⟩ := ha_ev; omega
      have h5_dvd : 5 ∣ n := (five_dvd_of_mod4_eq_two ha_mod4).trans hseed
      have h5_mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5_dvd, hn.2.ne'⟩
      exact (h2 n hn hsq h3mem hv3 ha2 ha_mod4 hseed h5_mem hsup).trans
        ((le_max_right A₁ A₂).trans (le_max_left _ _))
  · obtain ⟨hnd3a, hno3_fac⟩ := hodd_law ha_odd
    have ha5 : 5 ≤ a := by obtain ⟨k, hk⟩ := ha_odd; omega
    have hpow32 : 32 ≤ 2 ^ a := by
      calc 32 = 2 ^ 5 := by decide
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha5
    have h11 : 11 ≤ (2 ^ a + 1) / 3 := by omega
    have h3_dvd_seed : 3 ∣ 2 ^ a + 1 := by
      have hd := Odd.nat_add_dvd_pow_add_pow 2 1 (n := a) ha_odd
      simpa using hd
    have hnd3_quo : ¬ 3 ∣ (2 ^ a + 1) / 3 := by
      intro ⟨t, ht⟩
      apply hno9
      obtain ⟨u, hu⟩ := h3_dvd_seed
      have hu_eq : u = (2 ^ a + 1) / 3 := by omega
      exact ⟨t, by omega⟩
    have heven_all : ∀ r ∈ n.primeFactors, r ≠ 2 → r % 3 = 2 →
        Even (n.factorization r) ∧ 2 ≤ n.factorization r :=
      fun r hr hr2 hmod => even_exp_of_mod3_eq_two hn hr hmod (hno3_fac r hr hr2)
    have hsimp_all : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 → r % 3 = 1 :=
      fun r hr hr2 hr3 hfac => simple_mod3_eq_one hn hr hr3 hfac (hno3_fac r hr hr2)
    exact (h1 n hn hsq h3mem hv3 ha5 ha_odd hnd3a hseed hno9 h11 hnd3_quo heven_all hsimp_all).trans
      ((le_max_left A₁ A₂).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H1_R1
