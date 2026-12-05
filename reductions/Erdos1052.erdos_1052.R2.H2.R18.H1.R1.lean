import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R18.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R18.H1

/-!
# Decoupled Descending-Prime Routing and Mod-4 Cyclotomic Trichotomy for `Erdos1052.R2.H2.R18.H1`

Reduces `Erdos1052.erdos_1052.R2.H2.R18.H1` (finiteness of admissible binary exponents `a ≥ 5` at
every odd powerful core `c` outside the `7^3 C / 7^4 C` exchange families) by proving
unconditionally for every admissible `(a, S)`:

1. **Factorization of `u`, exact 2-adic conservation, and odd-part balance**:
   With `u_c := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)`,
   - `u = (1 + 2 ^ a) * u_c`,
   - `u_c.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1`,
   - `(1 + 2 ^ a) * ordCompl[2] u_c * ∏ p ∈ S, ordCompl[2] (1 + p) = c * ∏ p ∈ S, p`.
2. **Descending-prime support splitting (`split_support`)**:
   By strong induction on the largest prime `p = S.max'`, the odd-part balance decouples into
   disjoint `T, U ⊆ S` (`T ∪ U = S`) and a factorization `d * e = c` such that
   - `(1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (1 + q) = d * ∏ q ∈ T, q`,
   - `ordCompl[2] u_c * ∏ q ∈ U, ordCompl[2] (1 + q) = e * ∏ q ∈ U, q`.
   Consequently, every prime divisor `p ∣ 1 + 2 ^ a` must satisfy `p ∣ d ∨ p ∈ T`.
3. **Multiplicative-order cyclotomic congruence theorem (`ZMod p`) and mod-4 trichotomy on `a`**:
   - `H1` (`Odd a`): `3 ∣ 1 + 2 ^ a`, forcing `3 ∣ d ∨ 3 ∈ T` alongside the decoupled routing;
   - `H2` (`a % 4 = 2`, `6 ≤ a`): `¬ 3 ∣ 1 + 2 ^ a`, `5 ∣ 1 + 2 ^ a` (`5 ∣ d ∨ 5 ∈ T`), and every
     prime `p ∣ 1 + 2 ^ a` satisfies `p % 4 = 1 ∧ 5 ≤ p ∧ (p ∣ d ∨ p ∈ T)`;
   - `H3` (`4 ∣ a`, `8 ≤ a`): `¬ 3 ∣ 1 + 2 ^ a`, `¬ 5 ∣ 1 + 2 ^ a`, and every prime
     `p ∣ 1 + 2 ^ a` satisfies `p % 8 = 1 ∧ 17 ≤ p ∧ (p ∣ d ∨ p ∈ T)` (with at least one such
     prime existing).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1

open Finset
open scoped BigOperators

/-- Odd binary-exponent regime for odd powerful cores outside the `7^3 C / 7^4 C` families:
carries exact 2-adic conservation, decoupled descending-prime routing `(T, U, d, e)`, and
`3 ∣ d ∨ 3 ∈ T`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             let u_c := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
             Odd a ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p ∧
               u_c.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
               ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = S ∧ d * e = c ∧
                 (1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (1 + q) = d * ∏ q ∈ T, q ∧
                 ordCompl[2] u_c * ∏ q ∈ U, ordCompl[2] (1 + q) = e * ∏ q ∈ U, q ∧
                 (3 ∣ d ∨ 3 ∈ T)}.Finite

/-- Mod-4 residue `2` regime (`a % 4 = 2`, `6 ≤ a`): carries exact 2-adic conservation, decoupled
descending-prime routing `(T, U, d, e)`, `¬ 3 ∣ 1 + 2 ^ a`, `5 ∣ d ∨ 5 ∈ T`, and `p % 4 = 1` for
all prime divisors of `1 + 2 ^ a`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             let u_c := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
             a % 4 = 2 ∧ 6 ≤ a ∧ ¬ 3 ∣ 1 + 2 ^ a ∧
               ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
                 u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p ∧
                 u_c.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
                 ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = S ∧ d * e = c ∧
                   (1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (1 + q) = d * ∏ q ∈ T, q ∧
                   ordCompl[2] u_c * ∏ q ∈ U, ordCompl[2] (1 + q) = e * ∏ q ∈ U, q ∧
                   (5 ∣ d ∨ 5 ∈ T) ∧
                   (∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ a → p % 4 = 1 ∧ 5 ≤ p ∧ (p ∣ d ∨ p ∈ T))}.Finite

/-- Divisible-by-4 regime (`4 ∣ a`, `8 ≤ a`): carries exact 2-adic conservation, decoupled
descending-prime routing `(T, U, d, e)`, `¬ 3 ∣ 1 + 2 ^ a`, `¬ 5 ∣ 1 + 2 ^ a`, and
`p % 8 = 1 ∧ 17 ≤ p` for all prime divisors of `1 + 2 ^ a` (with at least one such prime). -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             let u_c := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
             4 ∣ a ∧ 8 ≤ a ∧ ¬ 3 ∣ 1 + 2 ^ a ∧ ¬ 5 ∣ 1 + 2 ^ a ∧
               ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
                 u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p ∧
                 u_c.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
                 ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = S ∧ d * e = c ∧
                   (1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (1 + q) = d * ∏ q ∈ T, q ∧
                   ordCompl[2] u_c * ∏ q ∈ U, ordCompl[2] (1 + q) = e * ∏ q ∈ U, q ∧
                   (∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ a → p % 8 = 1 ∧ 17 ≤ p ∧ (p ∣ d ∨ p ∈ T)) ∧
                   (∃ p : ℕ, p.Prime ∧ p ∣ 1 + 2 ^ a ∧ p % 8 = 1 ∧ 17 ≤ p ∧ (p ∣ d ∨ p ∈ T))}.Finite

/- ### Section 1: Factorization of `u`, exact 2-adic conservation, and odd-part balance -/

lemma u_eq_fermat_mul_core {a c : ℕ} (ha : 1 ≤ a) (hc : Odd c) :
    ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h2a0 : (2 : ℕ) ^ a ≠ 0 := by positivity
  have h2not : 2 ∉ c.primeFactors := fun h => hc.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2a0 hc0, Nat.primeFactors_pow 2 (by omega),
      Nat.prime_two.primeFactors, Finset.singleton_union]
  rw [hpf, Finset.prod_insert h2not]
  have hf2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply, Nat.prime_two.factorization_pow,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat, add_zero]
  rw [hf2]
  congr 1
  refine Finset.prod_congr rfl fun q hq => ?_
  have hq2 : q ≠ 2 := fun h => h2not (h ▸ hq)
  rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply, Nat.prime_two.factorization_pow,
    Finsupp.single_eq_of_ne hq2, zero_add]

lemma balance_split_two_adic_and_odd {a c : ℕ} {S : Finset ℕ}
    (ha : 1 ≤ a) (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 2 +
        ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
      (1 + 2 ^ a) * ordCompl[2] (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, ordCompl[2] (1 + p)) = c * ∏ p ∈ S, p := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  set u_c := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have huc0 : u_c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have h1a0 : 1 + 2 ^ a ≠ 0 := by positivity
  have hS1_0 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hS_0 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hbal' : ((1 + 2 ^ a) * u_c) * (∏ p ∈ S, (1 + p)) = (2 ^ (a + 1) * c) * ∏ p ∈ S, p := by
    rw [← u_eq_fermat_mul_core ha hc, hbal, pow_succ']
    ring
  have hnot2_1a : ¬ 2 ∣ 1 + 2 ^ a := by
    intro hd
    have hev : Even (2 ^ a) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨t, ht⟩ := hev
    obtain ⟨s, hs⟩ := hd
    omega
  have hvS : ∑ p ∈ S, p.factorization 2 = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hnd : ¬ 2 ∣ p := fun h =>
      (hS p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).mp h).symm
    exact Nat.factorization_eq_zero_of_not_dvd hnd
  have hS1_fac : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
  have hS_fac : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
    exact hvS
  have hv2 : u_c.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 := by
    have hfac := congrArg (fun m : ℕ => m.factorization 2) hbal'
    rw [Nat.factorization_mul (Nat.mul_ne_zero h1a0 huc0) hS1_0,
      Nat.factorization_mul h1a0 huc0,
      Nat.factorization_mul (Nat.mul_ne_zero (by positivity) hc0) hS_0,
      Nat.factorization_mul (by positivity) hc0] at hfac
    simp only [Finsupp.add_apply] at hfac
    rw [Nat.factorization_eq_zero_of_not_dvd hnot2_1a, zero_add, hS1_fac,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat, add_zero, hS_fac, add_zero] at hfac
    exact hfac
  have hprod_S : (∏ p ∈ S, (1 + p)) =
      2 ^ (∑ p ∈ S, (1 + p).factorization 2) * (∏ p ∈ S, ordCompl[2] (1 + p)) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => (Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2).symm
  have huc_split : u_c = 2 ^ u_c.factorization 2 * ordCompl[2] u_c :=
    (Nat.ordProj_mul_ordCompl_eq_self u_c 2).symm
  have hlhs : ((1 + 2 ^ a) * u_c) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * ((1 + 2 ^ a) * ordCompl[2] u_c * ∏ p ∈ S, ordCompl[2] (1 + p)) := by
    calc
      ((1 + 2 ^ a) * u_c) * (∏ p ∈ S, (1 + p))
          = ((1 + 2 ^ a) * (2 ^ u_c.factorization 2 * ordCompl[2] u_c)) *
              (2 ^ (∑ p ∈ S, (1 + p).factorization 2) * ∏ p ∈ S, ordCompl[2] (1 + p)) := by
            rw [← huc_split, ← hprod_S]
      _ = (2 ^ u_c.factorization 2 * 2 ^ (∑ p ∈ S, (1 + p).factorization 2)) *
            ((1 + 2 ^ a) * ordCompl[2] u_c * ∏ p ∈ S, ordCompl[2] (1 + p)) := by ring
      _ = 2 ^ (u_c.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2) *
            ((1 + 2 ^ a) * ordCompl[2] u_c * ∏ p ∈ S, ordCompl[2] (1 + p)) := by rw [pow_add]
      _ = 2 ^ (a + 1) * ((1 + 2 ^ a) * ordCompl[2] u_c * ∏ p ∈ S, ordCompl[2] (1 + p)) := by
            rw [hv2]
  have hodd : (1 + 2 ^ a) * ordCompl[2] u_c * (∏ p ∈ S, ordCompl[2] (1 + p)) =
      c * ∏ p ∈ S, p := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (a + 1))
    calc
      2 ^ (a + 1) * ((1 + 2 ^ a) * ordCompl[2] u_c * ∏ p ∈ S, ordCompl[2] (1 + p))
          = ((1 + 2 ^ a) * u_c) * (∏ p ∈ S, (1 + p)) := hlhs.symm
      _ = (2 ^ (a + 1) * c) * ∏ p ∈ S, p := hbal'
      _ = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by ring
  exact ⟨hv2, hodd⟩

/- ### Section 2: Descending-prime support decoupling -/

lemma max_not_dvd_prod_ordCompl {R : Finset ℕ} (hRne : R.Nonempty)
    (hR : ∀ q ∈ R, q.Prime ∧ q ≠ 2) :
    ¬ R.max' hRne ∣ ∏ q ∈ R, ordCompl[2] (1 + q) := by
  set p := R.max' hRne
  have hp : p ∈ R := Finset.max'_mem R hRne
  have hpp := (hR p hp).1
  have hp2 := (hR p hp).2
  have hp3 : 3 ≤ p := by
    have := hpp.two_le
    omega
  intro hd
  obtain ⟨q, hqR, hpq⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hd
  have hqp : p ∣ 1 + q := hpq.trans (Nat.ordCompl_dvd (1 + q) 2)
  have hqodd : Odd q := (hR q hqR).1.odd_of_ne_two (hR q hqR).2
  have h2q : 2 ∣ 1 + q := by
    obtain ⟨t, ht⟩ := hqodd
    exact ⟨t + 1, by omega⟩
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hpp).mpr hp2.symm
  have h2p : 2 * p ∣ 1 + q := hcop.mul_dvd_of_dvd_of_dvd h2q hqp
  have hle : 2 * p ≤ 1 + q := Nat.le_of_dvd (by positivity) h2p
  have hq_le_p : q ≤ p := Finset.le_max' R q hqR
  omega

lemma split_support (R : Finset ℕ) {A B D : ℕ} (hR : ∀ q ∈ R, q.Prime ∧ q ≠ 2)
    (hbal : A * B * (∏ q ∈ R, ordCompl[2] (1 + q)) = D * (∏ q ∈ R, q)) :
    ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d * e = D ∧
      A * (∏ q ∈ T, ordCompl[2] (1 + q)) = d * (∏ q ∈ T, q) ∧
      B * (∏ q ∈ U, ordCompl[2] (1 + q)) = e * (∏ q ∈ U, q) := by
  induction R using Finset.strongInductionOn generalizing A B with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, ∅, A, B, by simp, by simp, by simpa using hbal, by simp, by simp⟩
    set p := R.max' hne
    have hp : p ∈ R := Finset.max'_mem R hne
    have hpp := (hR p hp).1
    have hnot : ¬ p ∣ ∏ q ∈ R, ordCompl[2] (1 + q) := max_not_dvd_prod_ordCompl hne hR
    have hdiv : p ∣ A * B := by
      have h : p ∣ D * (∏ q ∈ R, q) :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp) D
      rw [← hbal] at h
      exact (hpp.dvd_mul.mp h).resolve_right hnot
    have leftCase : ∀ (a b : ℕ),
        a * b * (∏ q ∈ R, ordCompl[2] (1 + q)) = D * (∏ q ∈ R, q) → p ∣ a →
        ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d * e = D ∧
          a * (∏ q ∈ T, ordCompl[2] (1 + q)) = d * (∏ q ∈ T, q) ∧
          b * (∏ q ∈ U, ordCompl[2] (1 + q)) = e * (∏ q ∈ U, q) := by
      intro a b hb hpa
      obtain ⟨w, rfl⟩ := hpa
      have hrem : (w * ordCompl[2] (1 + p)) * b * (∏ q ∈ R.erase p, ordCompl[2] (1 + q)) =
          D * (∏ q ∈ R.erase p, q) := by
        apply Nat.eq_of_mul_eq_mul_left hpp.pos
        calc
          p * ((w * ordCompl[2] (1 + p)) * b * (∏ q ∈ R.erase p, ordCompl[2] (1 + q)))
              = (p * w) * b * (ordCompl[2] (1 + p) * ∏ q ∈ R.erase p, ordCompl[2] (1 + q)) := by
                ring
          _ = (p * w) * b * (∏ q ∈ R, ordCompl[2] (1 + q)) := by
                rw [Finset.mul_prod_erase R (fun q => ordCompl[2] (1 + q)) hp]
          _ = D * (∏ q ∈ R, q) := hb
          _ = D * (p * ∏ q ∈ R.erase p, q) := by
                rw [Finset.mul_prod_erase R (fun q => q) hp]
          _ = p * (D * ∏ q ∈ R.erase p, q) := by ring
      obtain ⟨T, U, d, e, hdis, hcov, hde, hT, hU⟩ :=
        ih (R.erase p) (Finset.erase_ssubset hp)
          (fun q hq => hR q (Finset.mem_of_mem_erase hq)) hrem
      have hout : p ∉ T ∪ U := by simp [hcov]
      have hpT : p ∉ T := fun h => hout (Finset.mem_union_left U h)
      have hpU : p ∉ U := fun h => hout (Finset.mem_union_right T h)
      refine ⟨insert p T, U, d, e, Finset.disjoint_insert_left.mpr ⟨hpU, hdis⟩, ?_, hde, ?_, hU⟩
      · rw [Finset.insert_union, hcov, Finset.insert_erase hp]
      · rw [Finset.prod_insert hpT, Finset.prod_insert hpT]
        calc
          p * w * (ordCompl[2] (1 + p) * ∏ q ∈ T, ordCompl[2] (1 + q))
              = p * (w * ordCompl[2] (1 + p) * ∏ q ∈ T, ordCompl[2] (1 + q)) := by ring
          _ = p * (d * ∏ q ∈ T, q) := by rw [hT]
          _ = d * (p * ∏ q ∈ T, q) := by ring
    rcases hpp.dvd_mul.mp hdiv with ha | hb
    · exact leftCase A B hbal ha
    · obtain ⟨T, U, d, e, hdis, hcov, hde, hT, hU⟩ :=
        leftCase B A (by simpa [mul_comm B A] using hbal) hb
      exact ⟨U, T, e, d, hdis.symm, (Finset.union_comm U T).trans hcov,
        (Nat.mul_comm e d).trans hde, hU, hT⟩

lemma prime_dvd_or_mem_of_routing {A d : ℕ} {T : Finset ℕ}
    (hT : ∀ q ∈ T, q.Prime)
    (hbal : A * (∏ q ∈ T, ordCompl[2] (1 + q)) = d * (∏ q ∈ T, q))
    {p : ℕ} (hp : p.Prime) (hpA : p ∣ A) :
    p ∣ d ∨ p ∈ T := by
  have hprod : p ∣ d * ∏ q ∈ T, q := by
    rw [← hbal]
    exact dvd_mul_of_dvd_left hpA _
  rcases hp.dvd_mul.mp hprod with hd | hTp
  · exact Or.inl hd
  · obtain ⟨q, hqT, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hTp
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hT q hqT)).mp hpq
    exact Or.inr (heq ▸ hqT)

/- ### Section 3: Multiplicative-order congruences and mod-4 arithmetic on `1 + 2 ^ a` -/

lemma prime_mod_two_pow_succ_of_dvd_one_add_pow {p x r : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 1 + x ^ (2 ^ r)) :
    p % (2 ^ (r + 1)) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set z : ZMod p := (x : ZMod p)
  have hzero : ((1 + x ^ (2 ^ r) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hd
  have hzpow : z ^ (2 ^ r) = -1 := by
    have h1 : (1 : ZMod p) + z ^ (2 ^ r) = 0 := by simpa [z] using hzero
    exact eq_neg_of_add_eq_zero_right h1
  have hzpow2 : z ^ (2 ^ (r + 1)) = 1 := by
    rw [pow_succ, pow_mul, hzpow]
    norm_num
  have hz_ne_zero : z ≠ 0 := by
    intro h0
    have hr0 : 2 ^ r ≠ 0 := by positivity
    rw [h0, zero_pow hr0] at hzpow
    have h10 : (1 : ZMod p) = 0 := by simpa using congrArg Neg.neg hzpow.symm
    exact one_ne_zero h10
  have hz_ne_one : z ^ (2 ^ r) ≠ 1 := by
    intro h1
    have h2z : ((2 : ℕ) : ZMod p) = 0 := by
      have : (-1 : ZMod p) = 1 := hzpow.symm.trans h1
      have hadd : (1 : ZMod p) + 1 = 0 := by
        calc
          (1 : ZMod p) + 1 = (-1 : ZMod p) + 1 := by rw [this]
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using hadd
    have hp_dvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp_dvd2
    have hge := hp.two_le
    omega
  have hdvd_ord : orderOf z ∣ 2 ^ (r + 1) := orderOf_dvd_of_pow_eq_one hzpow2
  obtain ⟨j, hjle, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_ord
  have hjeq : j = r + 1 := by
    by_contra hne
    have hjr : j ≤ r := by omega
    have hdiv : orderOf z ∣ 2 ^ r := by
      rw [hord]
      exact Nat.pow_dvd_pow 2 hjr
    exact hz_ne_one (orderOf_dvd_iff_pow_eq_one.mp hdiv)
  have hord_eq : orderOf z = 2 ^ (r + 1) := by rw [hord, hjeq]
  have hflt : z ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz_ne_zero
  have hdvd_pm1 : 2 ^ (r + 1) ∣ p - 1 := by
    rw [← hord_eq]
    exact orderOf_dvd_of_pow_eq_one hflt
  obtain ⟨m, hm⟩ := hdvd_pm1
  have hp2ge : 2 ≤ p := hp.two_le
  have hpeq : p = 2 ^ (r + 1) * m + 1 := by omega
  have hmod_gt : 1 < 2 ^ (r + 1) := by
    have : 2 ≤ 2 ^ (r + 1) := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [hpeq, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_gt]

lemma three_dvd_one_add_two_pow_of_odd {a : ℕ} (ha : Odd a) : 3 ∣ 1 + 2 ^ a := by
  obtain ⟨k, rfl⟩ := ha
  have h4 : ∀ m : ℕ, (2 ^ 2) ^ m % 3 = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  rw [pow_add, pow_mul, pow_one]
  have hm : ((2 ^ 2) ^ k * 2) % 3 = 2 := by
    rw [Nat.mul_mod, h4 k]
  omega

lemma not_three_dvd_one_add_two_pow_of_even {a : ℕ} (ha : Even a) : ¬ 3 ∣ 1 + 2 ^ a := by
  obtain ⟨k, rfl⟩ := ha
  have h4 : ∀ m : ℕ, (2 ^ 2) ^ m % 3 = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  rw [show k + k = 2 * k by omega, pow_mul]
  have hm := h4 k
  omega

lemma five_dvd_one_add_two_pow_of_mod4_two {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 1 + 2 ^ a := by
  have h16 : ∀ m : ℕ, (2 ^ 4) ^ m % 5 = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  have heq : a = 4 * (a / 4) + 2 := by omega
  rw [heq, pow_add, pow_mul]
  have hm : ((2 ^ 4) ^ (a / 4) * 2 ^ 2) % 5 = 4 := by
    rw [Nat.mul_mod, h16 (a / 4)]; norm_num
  omega

lemma not_five_dvd_one_add_two_pow_of_four_dvd {a : ℕ} (ha : 4 ∣ a) : ¬ 5 ∣ 1 + 2 ^ a := by
  obtain ⟨k, rfl⟩ := ha
  have h16 : ∀ m : ℕ, (2 ^ 4) ^ m % 5 = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  rw [pow_mul]
  have hm := h16 k
  omega

lemma prime_dvd_one_add_two_pow_of_even {a p : ℕ}
    (ha : 1 ≤ a) (hev : Even a) (hp : p.Prime) (hd : p ∣ 1 + 2 ^ a) :
    p % 4 = 1 ∧ 5 ≤ p := by
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    have h2e : Even (2 ^ a) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨t, ht⟩ := h2e
    obtain ⟨s, hs⟩ := hd
    omega
  obtain ⟨k, rfl⟩ := hev
  have hrew : 1 + 2 ^ (k + k) = 1 + (2 ^ k) ^ (2 ^ 1) := by
    rw [show k + k = k * 2 by omega, pow_mul, pow_one]
  rw [hrew] at hd
  have hmod : p % 4 = 1 := by
    simpa using prime_mod_two_pow_succ_of_dvd_one_add_pow (r := 1) hp hp2 hd
  have h5 : 5 ≤ p := by
    by_contra hlt
    have : p = 1 := by omega
    exact hp.ne_one this
  exact ⟨hmod, h5⟩

lemma prime_dvd_one_add_two_pow_of_four_dvd {a p : ℕ}
    (ha : 1 ≤ a) (hd4 : 4 ∣ a) (hp : p.Prime) (hd : p ∣ 1 + 2 ^ a) :
    p % 8 = 1 ∧ 17 ≤ p := by
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    have h2e : Even (2 ^ a) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨t, ht⟩ := h2e
    obtain ⟨s, hs⟩ := hd
    omega
  obtain ⟨k, rfl⟩ := hd4
  have hrew : 1 + 2 ^ (4 * k) = 1 + (2 ^ k) ^ (2 ^ 2) := by
    rw [mul_comm, pow_mul]
    norm_num
  rw [hrew] at hd
  have hmod : p % 8 = 1 := by
    simpa using prime_mod_two_pow_succ_of_dvd_one_add_pow (r := 2) hp hp2 hd
  have h17 : 17 ≤ p := by
    by_contra hlt
    have hcases : p = 1 ∨ p = 9 := by omega
    rcases hcases with rfl | rfl
    · exact hp.ne_one rfl
    · exact absurd hp (by decide)
  exact ⟨hmod, h17⟩

/- ### Section 4: Assembly -/

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R18.H1 := by
  intro h1 h2 h3 c hc hpow hnot7
  refine ((h1 c hc hpow hnot7).union ((h2 c hc hpow hnot7).union (h3 c hc hpow hnot7))).subset ?_
  rintro a ⟨ha5, S, hScard, hSIcc, hSprop, hbal⟩
  have ha1 : 1 ≤ a := by omega
  have hSodd : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hp
    have h3 : 3 ≤ p := (Finset.mem_Icc.mp (hSIcc hp)).1
    exact ⟨(hSprop p hp).1, by omega⟩
  obtain ⟨hv2, hodd_bal⟩ := balance_split_two_adic_and_odd ha1 hc hSodd hbal
  obtain ⟨T, U, d, e, hdis, hcov, hde, hTbal, hUbal⟩ := split_support S hSodd hodd_bal
  have hTprime : ∀ q ∈ T, q.Prime := fun q hq =>
    (hSodd q (hcov ▸ Finset.mem_union_left U hq)).1
  have htrich : Odd a ∨ a % 4 = 2 ∨ 4 ∣ a := by
    rcases Nat.even_or_odd a with hev | hodd
    · right
      obtain ⟨k, hk⟩ := hev
      omega
    · left
      exact hodd
  rcases htrich with hodd | hm2 | hd4
  · left
    refine ⟨hodd, ha5, S, hScard, hSIcc, hSprop, hbal, hv2,
      T, U, d, e, hdis, hcov, hde, hTbal, hUbal, ?_⟩
    exact prime_dvd_or_mem_of_routing hTprime hTbal Nat.prime_three
      (three_dvd_one_add_two_pow_of_odd hodd)
  · right
    left
    have ha6 : 6 ≤ a := by omega
    have hev : Even a := ⟨a / 2, by omega⟩
    have hnot3 : ¬ 3 ∣ 1 + 2 ^ a := not_three_dvd_one_add_two_pow_of_even hev
    have h5 : 5 ∣ d ∨ 5 ∈ T :=
      prime_dvd_or_mem_of_routing hTprime hTbal (by decide : Nat.Prime 5)
        (five_dvd_one_add_two_pow_of_mod4_two hm2)
    have hall4 : ∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ a → p % 4 = 1 ∧ 5 ≤ p ∧ (p ∣ d ∨ p ∈ T) := by
      intro p hp hd
      obtain ⟨hm, h5p⟩ := prime_dvd_one_add_two_pow_of_even ha1 hev hp hd
      exact ⟨hm, h5p, prime_dvd_or_mem_of_routing hTprime hTbal hp hd⟩
    exact ⟨hm2, ha6, hnot3, S, hScard, hSIcc, hSprop, hbal, hv2,
      T, U, d, e, hdis, hcov, hde, hTbal, hUbal, h5, hall4⟩
  · right
    right
    have ha8 : 8 ≤ a := by
      obtain ⟨k, hk⟩ := hd4
      omega
    have hev : Even a := by
      obtain ⟨k, hk⟩ := hd4
      exact ⟨2 * k, by omega⟩
    have hnot3 : ¬ 3 ∣ 1 + 2 ^ a := not_three_dvd_one_add_two_pow_of_even hev
    have hnot5 : ¬ 5 ∣ 1 + 2 ^ a := not_five_dvd_one_add_two_pow_of_four_dvd hd4
    have hall8 : ∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ a → p % 8 = 1 ∧ 17 ≤ p ∧ (p ∣ d ∨ p ∈ T) := by
      intro p hp hd
      obtain ⟨hm, h17p⟩ := prime_dvd_one_add_two_pow_of_four_dvd ha1 hd4 hp hd
      exact ⟨hm, h17p, prime_dvd_or_mem_of_routing hTprime hTbal hp hd⟩
    have hex8 : ∃ p : ℕ, p.Prime ∧ p ∣ 1 + 2 ^ a ∧ p % 8 = 1 ∧ 17 ≤ p ∧ (p ∣ d ∨ p ∈ T) := by
      set M := 1 + 2 ^ a
      have hM_gt : 1 < M := by
        have : 2 ≤ 2 ^ a := by
          calc
            2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
        omega
      set p := M.minFac
      have hpp : p.Prime := Nat.minFac_prime (by omega)
      have hpM : p ∣ 1 + 2 ^ a := Nat.minFac_dvd M
      obtain ⟨hm, h17p, hmem⟩ := hall8 p hpp hpM
      exact ⟨p, hpp, hpM, hm, h17p, hmem⟩
    exact ⟨hd4, ha8, hnot3, hnot5, S, hScard, hSIcc, hSprop, hbal, hv2,
      T, U, d, e, hdis, hcov, hde, hTbal, hUbal, hall8, hex8⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1
