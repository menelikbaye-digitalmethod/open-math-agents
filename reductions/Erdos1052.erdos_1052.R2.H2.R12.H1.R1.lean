import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R12.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R12.H1

/-!
# Neutral-Seed Obstruction and Mod-8 Cyclotomic Routing for Even Binary Exponents (`Erdos1052.R2.H2.R12.H1`)

Reduces `Erdos1052.erdos_1052.R2.H2.R12.H1` (finiteness of even binary exponents `a ≥ 6` at a fixed
odd powerful core `c`) by combining the parent reduction's descending-prime support splitting
(`Core1594323Support.NinthRouting.split_support`) and normalized dyadic path bound
(`OddNormalizedPaths.even_parity`) with multiplicative-order cyclotomic prime constraints:

1. **Exact 2-adic conservation and odd-part decoupling**:
   With `u_c := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)`, every admissible `(a, S)`
   satisfies `u_c.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1` and decouples into
   disjoint `T, U ⊆ S` (`T ∪ U = S`) and `d * e = c` with
   `(1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (1 + q) = d * ∏ q ∈ T, q` and
   `ordCompl[2] u_c * ∏ q ∈ U, ordCompl[2] (1 + q) = e * ∏ q ∈ U, q`.
2. **Neutral-seed obstruction theorem (`neutral_seed_forces_three_and_mod6_five`)**:
   Whenever the Fermat component consumes no core factor (`d = 1`), `OddNormalizedPaths.even_parity`
   with `V = (1 + 2 ^ a) / 2 ^ a ∈ (1, 4 / 3)` (for all `a ≥ 6`) forces `3 ∈ T`, `¬ 3 ∣ c`,
   a prime `q ∈ T` with `q % 6 = 5` (since `¬ 3 ∣ 1 + 2 ^ a` for even `a`), and every prime
   divisor `p ∣ 1 + 2 ^ a` to satisfy `p % 4 = 1 ∧ 5 ≤ p ∧ p ∈ T`.
3. **Core-consuming mod-8 / cyclotomic-order trichotomy (`1 < d ∧ d ∣ c`)**:
   When `1 < d`, every prime `p ∣ 1 + 2 ^ a` satisfies `p ∣ d ∨ p ∈ T` and splits by `a mod 8`:
   - `H2` (`a % 4 = 2`, `6 ≤ a`): `5 ∣ d ∨ 5 ∈ T` and `p % 4 = 1 ∧ 5 ≤ p`;
   - `H3` (`a % 8 = 4`, `12 ≤ a`): `¬ 5 ∣ 1 + 2 ^ a`, `17 ∣ d ∨ 17 ∈ T`, and `p % 8 = 1 ∧ 17 ≤ p`;
   - `H4` (`8 ∣ a`, `8 ≤ a`): `¬ 5 ∣ 1 + 2 ^ a`, `¬ 17 ∣ 1 + 2 ^ a`, every prime `p ∣ 1 + 2 ^ a`
     has `p % 16 = 1 ∧ 97 ≤ p` (with at least one such prime existing).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R1

open Finset
open scoped BigOperators

/-- Neutral-seed regime (`d = 1`) for even binary exponents `a ≥ 6`: `OddNormalizedPaths.even_parity`
forces `3 ∈ T`, `¬ 3 ∣ c`, a witness `q ∈ T` with `q % 6 = 5`, and every prime factor of
`1 + 2 ^ a` to lie in `T` with `p % 4 = 1` and `5 ≤ p`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             let u_c := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
             Even a ∧ 6 ≤ a ∧ ¬ 3 ∣ c ∧ ¬ 3 ∣ 1 + 2 ^ a ∧
               ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
                 u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p ∧
                 u_c.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
                 ∃ T U : Finset ℕ, Disjoint T U ∧ T ∪ U = S ∧ 3 ∈ T ∧
                   (∃ q ∈ T, q % 6 = 5) ∧
                   (1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (1 + q) = ∏ q ∈ T, q ∧
                   ordCompl[2] u_c * ∏ q ∈ U, ordCompl[2] (1 + q) = c * ∏ q ∈ U, q ∧
                   (∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ a → p % 4 = 1 ∧ 5 ≤ p ∧ p ∈ T)}.Finite

/-- Core-consuming mod-4 residue `2` regime (`1 < d ∣ c`, `a % 4 = 2`, `6 ≤ a`): forces
`5 ∣ d ∨ 5 ∈ T` and `p % 4 = 1 ∧ 5 ≤ p ∧ (p ∣ d ∨ p ∈ T)` for every prime `p ∣ 1 + 2 ^ a`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             let u_c := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
             a % 4 = 2 ∧ 6 ≤ a ∧ ¬ 3 ∣ 1 + 2 ^ a ∧
               ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
                 u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p ∧
                 u_c.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
                 ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = S ∧ 1 < d ∧ d * e = c ∧
                   (1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (1 + q) = d * ∏ q ∈ T, q ∧
                   ordCompl[2] u_c * ∏ q ∈ U, ordCompl[2] (1 + q) = e * ∏ q ∈ U, q ∧
                   (5 ∣ d ∨ 5 ∈ T) ∧
                   (∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ a → p % 4 = 1 ∧ 5 ≤ p ∧ (p ∣ d ∨ p ∈ T))}.Finite

/-- Core-consuming mod-8 residue `4` regime (`1 < d ∣ c`, `a % 8 = 4`, `12 ≤ a`): forces
`¬ 5 ∣ 1 + 2 ^ a`, `17 ∣ d ∨ 17 ∈ T`, and `p % 8 = 1 ∧ 17 ≤ p ∧ (p ∣ d ∨ p ∈ T)` for every
prime `p ∣ 1 + 2 ^ a`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             let u_c := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
             a % 8 = 4 ∧ 12 ≤ a ∧ ¬ 3 ∣ 1 + 2 ^ a ∧ ¬ 5 ∣ 1 + 2 ^ a ∧
               ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
                 u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p ∧
                 u_c.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
                 ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = S ∧ 1 < d ∧ d * e = c ∧
                   (1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (1 + q) = d * ∏ q ∈ T, q ∧
                   ordCompl[2] u_c * ∏ q ∈ U, ordCompl[2] (1 + q) = e * ∏ q ∈ U, q ∧
                   (17 ∣ d ∨ 17 ∈ T) ∧
                   (∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ a → p % 8 = 1 ∧ 17 ≤ p ∧ (p ∣ d ∨ p ∈ T))}.Finite

/-- Core-consuming divisible-by-8 regime (`1 < d ∣ c`, `8 ∣ a`, `8 ≤ a`): forces `¬ 5 ∣ 1 + 2 ^ a`,
`¬ 17 ∣ 1 + 2 ^ a`, and `p % 16 = 1 ∧ 97 ≤ p ∧ (p ∣ d ∨ p ∈ T)` for every prime `p ∣ 1 + 2 ^ a`
(with at least one such prime existing). -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             let u_c := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
             8 ∣ a ∧ 8 ≤ a ∧ ¬ 3 ∣ 1 + 2 ^ a ∧ ¬ 5 ∣ 1 + 2 ^ a ∧ ¬ 17 ∣ 1 + 2 ^ a ∧
               ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
                 u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p ∧
                 u_c.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
                 ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = S ∧ 1 < d ∧ d * e = c ∧
                   (1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (1 + q) = d * ∏ q ∈ T, q ∧
                   ordCompl[2] u_c * ∏ q ∈ U, ordCompl[2] (1 + q) = e * ∏ q ∈ U, q ∧
                   (∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ a → p % 16 = 1 ∧ 97 ≤ p ∧ (p ∣ d ∨ p ∈ T)) ∧
                   (∃ p : ℕ, p.Prime ∧ p ∣ 1 + 2 ^ a ∧ p % 16 = 1 ∧ 97 ≤ p ∧ (p ∣ d ∨ p ∈ T))}.Finite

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
    have h2e : Even (2 ^ a) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨t, ht⟩ := h2e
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

/- ### Section 2: Multiplicative-order congruences and mod-8 arithmetic -/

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

lemma two_pow_four_mul_mod_five (k : ℕ) : (2 ^ 4) ^ k % 5 = 1 := by
  induction k with
  | zero => simp
  | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num

lemma five_dvd_one_add_two_pow_of_mod4_two {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 1 + 2 ^ a := by
  have heq : a = 4 * (a / 4) + 2 := by omega
  rw [heq, pow_add, pow_mul]
  have hm : ((2 ^ 4) ^ (a / 4) * 2 ^ 2) % 5 = 4 := by
    rw [Nat.mul_mod, two_pow_four_mul_mod_five (a / 4)]; norm_num
  omega

lemma not_five_dvd_one_add_two_pow_of_four_dvd {a : ℕ} (ha : 4 ∣ a) : ¬ 5 ∣ 1 + 2 ^ a := by
  obtain ⟨k, rfl⟩ := ha
  rw [pow_mul]
  have hm := two_pow_four_mul_mod_five k
  omega

lemma two_pow_eight_mul_mod_seventeen (k : ℕ) : (2 ^ 8) ^ k % 17 = 1 := by
  induction k with
  | zero => simp
  | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num

lemma seventeen_dvd_one_add_two_pow_of_mod8_four {a : ℕ} (ha : a % 8 = 4) : 17 ∣ 1 + 2 ^ a := by
  have heq : a = 8 * (a / 8) + 4 := by omega
  rw [heq, pow_add, pow_mul]
  have hm : ((2 ^ 8) ^ (a / 8) * 2 ^ 4) % 17 = 16 := by
    rw [Nat.mul_mod, two_pow_eight_mul_mod_seventeen (a / 8)]; norm_num
  omega

lemma not_seventeen_dvd_one_add_two_pow_of_eight_dvd {a : ℕ} (ha : 8 ∣ a) :
    ¬ 17 ∣ 1 + 2 ^ a := by
  obtain ⟨k, rfl⟩ := ha
  rw [pow_mul]
  have hm := two_pow_eight_mul_mod_seventeen k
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

lemma prime_dvd_one_add_two_pow_of_eight_dvd {a p : ℕ}
    (ha : 1 ≤ a) (hd8 : 8 ∣ a) (hp : p.Prime) (hd : p ∣ 1 + 2 ^ a) :
    p % 16 = 1 ∧ 97 ≤ p := by
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    have h2e : Even (2 ^ a) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨t, ht⟩ := h2e
    obtain ⟨s, hs⟩ := hd
    omega
  have hp17 : p ≠ 17 := by
    intro h17
    subst h17
    exact not_seventeen_dvd_one_add_two_pow_of_eight_dvd hd8 hd
  obtain ⟨k, rfl⟩ := hd8
  have hrew : 1 + 2 ^ (8 * k) = 1 + (2 ^ k) ^ (2 ^ 3) := by
    rw [mul_comm, pow_mul]
    norm_num
  rw [hrew] at hd
  have hmod : p % 16 = 1 := by
    simpa using prime_mod_two_pow_succ_of_dvd_one_add_pow (r := 3) hp hp2 hd
  have h97 : 97 ≤ p := by
    by_contra hlt
    have hcases : p = 1 ∨ p = 33 ∨ p = 49 ∨ p = 65 ∨ p = 81 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact hp.ne_one rfl
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
  exact ⟨hmod, h97⟩

/- ### Section 3: Neutral-seed obstruction via normalized dyadic path bound -/

lemma neutral_seed_forces_three_and_mod6_five {a : ℕ} {T : Finset ℕ}
    (hev : Even a) (ha6 : 6 ≤ a)
    (hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2)
    (hbal : (1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (1 + q) = ∏ q ∈ T, q) :
    3 ∈ T ∧ ∃ q ∈ T, q % 6 = 5 := by
  have h3in : 3 ∈ T := by
    by_contra hno3
    have hbal' : (1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (q + 1) = ∏ q ∈ T, q := by
      simpa only [Nat.add_comm 1] using hbal
    set V : ℚ := ((1 + 2 ^ a : ℕ) : ℚ) / (2 : ℚ) ^ a
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
    have hnorm : ((1 + 2 ^ a : ℕ) : ℚ) = (2 : ℚ) ^ (a : ℤ) * V := by
      rw [zpow_natCast]
      dsimp only [V]
      field_simp [h2pos.ne']
    have h2ge64 : (64 : ℚ) ≤ (2 : ℚ) ^ a := by
      have : (2 : ℚ) ^ 6 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha6
      linarith [show (2 : ℚ) ^ 6 = 64 by norm_num]
    have hV1 : 1 < V := by
      dsimp only [V]
      rw [one_lt_div h2pos]
      push_cast
      linarith
    have hV43 : V < 4 / 3 := by
      dsimp only [V]
      rw [div_lt_div_iff₀ h2pos (by norm_num : (0 : ℚ) < 3)]
      push_cast
      linarith
    exact OddNormalizedPaths.even_parity hT hno3 hbal' hnorm ⟨hV1, hV43⟩
  have h3dvd_prod : 3 ∣ (1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (1 + q) := by
    rw [hbal]
    exact Finset.dvd_prod_of_mem (fun q : ℕ => q) h3in
  have hnot3_1a : ¬ 3 ∣ 1 + 2 ^ a := not_three_dvd_one_add_two_pow_of_even hev
  have h3dvd_ord : 3 ∣ ∏ q ∈ T, ordCompl[2] (1 + q) :=
    (Nat.prime_three.dvd_mul.mp h3dvd_prod).resolve_left hnot3_1a
  obtain ⟨q, hqT, h3q_ord⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h3dvd_ord
  have h3q : 3 ∣ 1 + q := h3q_ord.trans (Nat.ordCompl_dvd (1 + q) 2)
  have hqodd : Odd q := (hT q hqT).1.odd_of_ne_two (hT q hqT).2
  have hqmod6 : q % 6 = 5 := by
    obtain ⟨t, ht⟩ := hqodd
    omega
  exact ⟨h3in, q, hqT, hqmod6⟩

/- ### Section 4: Assembly -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R12.H1 := by
  intro h1 h2 h3 h4 c hc hpow
  refine ((h1 c hc hpow).union ((h2 c hc hpow).union ((h3 c hc hpow).union (h4 c hc hpow)))).subset ?_
  rintro a ⟨hev, ha5, S, hScard, hSIcc, hSprop, hbal⟩
  have ha6 : 6 ≤ a := by
    obtain ⟨k, hk⟩ := hev
    omega
  have ha1 : 1 ≤ a := by omega
  have hSodd : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hp
    have h3 : 3 ≤ p := (Finset.mem_Icc.mp (hSIcc hp)).1
    exact ⟨(hSprop p hp).1, by omega⟩
  obtain ⟨hv2, hodd_bal⟩ := balance_split_two_adic_and_odd ha1 hc hSodd hbal
  obtain ⟨T, U, d, e, hdis, hcov, hde, hTbal, hUbal⟩ :=
    Core1594323Support.NinthRouting.split_support S hSodd hodd_bal
  have hTodd : ∀ q ∈ T, q.Prime ∧ q ≠ 2 := fun q hq =>
    hSodd q (hcov ▸ Finset.mem_union_left U hq)
  have hTprime : ∀ q ∈ T, q.Prime := fun q hq => (hTodd q hq).1
  have hnot3_1a : ¬ 3 ∣ 1 + 2 ^ a := not_three_dvd_one_add_two_pow_of_even hev
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hd0 : d ≠ 0 := by
    intro hd
    rw [hd, zero_mul] at hde
    exact hc0 hde.symm
  by_cases hd1 : d = 1
  · left
    have hec : e = c := by simpa [hd1] using hde
    have hTbal1 : (1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (1 + q) = ∏ q ∈ T, q := by
      simpa [hd1] using hTbal
    have hUbalc : ordCompl[2] (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        ∏ q ∈ U, ordCompl[2] (1 + q) = c * ∏ q ∈ U, q := by
      simpa [hec] using hUbal
    obtain ⟨h3T, hq6⟩ := neutral_seed_forces_three_and_mod6_five hev ha6 hTodd hTbal1
    have h3S : 3 ∈ S := hcov ▸ Finset.mem_union_left U h3T
    have hnot3c : ¬ 3 ∣ c := fun h3c =>
      (hSprop 3 h3S).2 (dvd_mul_of_dvd_right h3c (2 ^ a))
    have hall4 : ∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ a → p % 4 = 1 ∧ 5 ≤ p ∧ p ∈ T := by
      intro p hp hd
      obtain ⟨hm, h5p⟩ := prime_dvd_one_add_two_pow_of_even ha1 hev hp hd
      have hor := prime_dvd_or_mem_of_routing hTprime hTbal hp hd
      rw [hd1] at hor
      exact ⟨hm, h5p, hor.resolve_left hp.not_dvd_one⟩
    exact ⟨hev, ha6, hnot3c, hnot3_1a, S, hScard, hSIcc, hSprop, hbal, hv2,
      T, U, hdis, hcov, h3T, hq6, hTbal1, hUbalc, hall4⟩
  · have hdgt1 : 1 < d := by omega
    have htrich : a % 4 = 2 ∨ a % 8 = 4 ∨ 8 ∣ a := by
      obtain ⟨k, hk⟩ := hev
      omega
    rcases htrich with hm2 | hm4 | hd8
    · right
      left
      have h5 : 5 ∣ d ∨ 5 ∈ T :=
        prime_dvd_or_mem_of_routing hTprime hTbal (by decide : Nat.Prime 5)
          (five_dvd_one_add_two_pow_of_mod4_two hm2)
      have hall4 : ∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ a → p % 4 = 1 ∧ 5 ≤ p ∧ (p ∣ d ∨ p ∈ T) := by
        intro p hp hd
        obtain ⟨hm, h5p⟩ := prime_dvd_one_add_two_pow_of_even ha1 hev hp hd
        exact ⟨hm, h5p, prime_dvd_or_mem_of_routing hTprime hTbal hp hd⟩
      exact ⟨hm2, ha6, hnot3_1a, S, hScard, hSIcc, hSprop, hbal, hv2,
        T, U, d, e, hdis, hcov, hdgt1, hde, hTbal, hUbal, h5, hall4⟩
    · right
      right
      left
      have ha12 : 12 ≤ a := by omega
      have hd4 : 4 ∣ a := by omega
      have hnot5 : ¬ 5 ∣ 1 + 2 ^ a := not_five_dvd_one_add_two_pow_of_four_dvd hd4
      have h17 : 17 ∣ d ∨ 17 ∈ T :=
        prime_dvd_or_mem_of_routing hTprime hTbal (by decide : Nat.Prime 17)
          (seventeen_dvd_one_add_two_pow_of_mod8_four hm4)
      have hall8 : ∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ a → p % 8 = 1 ∧ 17 ≤ p ∧ (p ∣ d ∨ p ∈ T) := by
        intro p hp hd
        obtain ⟨hm, h17p⟩ := prime_dvd_one_add_two_pow_of_four_dvd ha1 hd4 hp hd
        exact ⟨hm, h17p, prime_dvd_or_mem_of_routing hTprime hTbal hp hd⟩
      exact ⟨hm4, ha12, hnot3_1a, hnot5, S, hScard, hSIcc, hSprop, hbal, hv2,
        T, U, d, e, hdis, hcov, hdgt1, hde, hTbal, hUbal, h17, hall8⟩
    · right
      right
      right
      have ha8 : 8 ≤ a := by
        obtain ⟨k, hk⟩ := hd8
        omega
      have hd4 : 4 ∣ a := dvd_trans (by decide : 4 ∣ 8) hd8
      have hnot5 : ¬ 5 ∣ 1 + 2 ^ a := not_five_dvd_one_add_two_pow_of_four_dvd hd4
      have hnot17 : ¬ 17 ∣ 1 + 2 ^ a := not_seventeen_dvd_one_add_two_pow_of_eight_dvd hd8
      have hall16 : ∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ a → p % 16 = 1 ∧ 97 ≤ p ∧ (p ∣ d ∨ p ∈ T) := by
        intro p hp hd
        obtain ⟨hm, h97p⟩ := prime_dvd_one_add_two_pow_of_eight_dvd ha1 hd8 hp hd
        exact ⟨hm, h97p, prime_dvd_or_mem_of_routing hTprime hTbal hp hd⟩
      have hex16 : ∃ p : ℕ, p.Prime ∧ p ∣ 1 + 2 ^ a ∧ p % 16 = 1 ∧ 97 ≤ p ∧ (p ∣ d ∨ p ∈ T) := by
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
        obtain ⟨hm, h97p, hmem⟩ := hall16 p hpp hpM
        exact ⟨p, hpp, hpM, hm, h97p, hmem⟩
      exact ⟨hd8, ha8, hnot3_1a, hnot5, hnot17, S, hScard, hSIcc, hSprop, hbal, hv2,
        T, U, d, e, hdis, hcov, hdgt1, hde, hTbal, hUbal, hall16, hex16⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R1
