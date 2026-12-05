import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2_H1_R1
import Mathlib

/-!
# The odd supplier of five, split by its residue class

The companion of five has odd exponent and is a quadratic non-residue modulo
five. The odd supplier of five, however, comes in one of two kinds: either it
is 19 modulo 30 with odd exponent, or it is repeated, in S, with exponent two
modulo four. The lifting of the exponent pins the exact five-adic contribution
of each kind, and each kind donates a full predecessor to the kernel. The two
kinds are handed out separately, and the repeated kind is further split by the
size of S.
-/

-- Credit: @Asynonymous
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2 (odd_factor)

/-- An odd supplier congruent to 19 modulo 30 donates its full predecessor to
the kernel, and its five-adic contribution lifts exactly onto 1+p. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → 5 ∈ S →
    (S.card = 2 → ∀ d ∈ ({8,10,34,116,154,158,194,224,254,286} : Finset ℕ),
      ¬ ∃ k : ℕ, n.factorization 5 = d*(2*k+1)) →
    ∀ t m q : ℕ, 1 ≤ t → Odd m → n.factorization 5 = 2^t*m →
    q ∈ n.primeFactors → q ∣ 5^(2^t)+1 →
    2^(t+1) ∣ q-1 → ¬ 2^(t+2) ∣ q-1 →
    Odd (n.factorization q) → q % 3 = 1 → (q+1)/2 ∣ n →
    (q%5=2 ∨ q%5=3) →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ q ∧ p % 30 = 19 ∧ n.factorization p % 2 = 1 ∧
      padicValNat 5 (1 + p ^ n.factorization p) =
        padicValNat 5 (1 + p) + padicValNat 5 (n.factorization p) ∧
      p + 1 ∣ 2 * n) → padicValNat 2 n ≤ A

/-- A repeated supplier in S with exactly two squared odd primes: the sieve on
the exponent of five applies unconditionally, and the supplier donates 1+p² to
the kernel with a lifted five-adic contribution. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    S.card = 2 →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → 5 ∈ S →
    (∀ d ∈ ({8,10,34,116,154,158,194,224,254,286} : Finset ℕ),
      ¬ ∃ k : ℕ, n.factorization 5 = d*(2*k+1)) →
    ∀ t m q : ℕ, 1 ≤ t → Odd m → n.factorization 5 = 2^t*m →
    q ∈ n.primeFactors → q ∣ 5^(2^t)+1 →
    2^(t+1) ∣ q-1 → ¬ 2^(t+2) ∣ q-1 →
    Odd (n.factorization q) → q % 3 = 1 → (q+1)/2 ∣ n →
    (q%5=2 ∨ q%5=3) →
    (∃ p ∈ S, p ≠ q ∧ (p % 5 = 2 ∨ p % 5 = 3) ∧ n.factorization p % 4 = 2 ∧
      padicValNat 5 (1 + p ^ n.factorization p) =
        padicValNat 5 (1 + p ^ 2) + padicValNat 5 (n.factorization p / 2) ∧
      p ^ 2 + 1 ∣ 2 * n) → padicValNat 2 n ≤ A

/-- A repeated supplier in S with at least three squared odd primes. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → 5 ∈ S →
    (S.card = 2 → ∀ d ∈ ({8,10,34,116,154,158,194,224,254,286} : Finset ℕ),
      ¬ ∃ k : ℕ, n.factorization 5 = d*(2*k+1)) →
    ∀ t m q : ℕ, 1 ≤ t → Odd m → n.factorization 5 = 2^t*m →
    q ∈ n.primeFactors → q ∣ 5^(2^t)+1 →
    2^(t+1) ∣ q-1 → ¬ 2^(t+2) ∣ q-1 →
    Odd (n.factorization q) → q % 3 = 1 → (q+1)/2 ∣ n →
    (q%5=2 ∨ q%5=3) →
    (∃ p ∈ S, p ≠ q ∧ (p % 5 = 2 ∨ p % 5 = 3) ∧ n.factorization p % 4 = 2 ∧
      padicValNat 5 (1 + p ^ n.factorization p) =
        padicValNat 5 (1 + p ^ 2) + padicValNat 5 (n.factorization p / 2) ∧
      p ^ 2 + 1 ∣ 2 * n) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2_H1_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n up S spec card rough n3 meven mlarge simple even seed oddcard each m4 five sieve
    t m q tpos mo e5 qp qroot order strict qo qthree qhalf qfive src
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨p, pm, hp2, hpq, psrc, hcases⟩ := src
  rcases hcases with ⟨r19, eodd⟩ | ⟨hpS, r23, emod⟩
  · -- Case A: an odd supplier congruent to 19 modulo 30 with odd exponent.
    have hp := Nat.prime_of_mem_primeFactors pm
    have hmem := Nat.dvd_of_mem_primeFactors pm
    have hodd : Odd (n.factorization p) := Nat.odd_iff.mpr eodd
    have fivep1 : 5 ∣ p + 1 := by
      have hmod : p % 5 = 4 := by omega
      exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have n5p : ¬ 5 ∣ p := fun hd => by
      have hmod : p % 5 = 4 := by omega
      have := Nat.dvd_iff_mod_eq_zero.mp hd
      omega
    have src_dvd : 1 + p ^ n.factorization p ∣ 2 * n := by
      rw [← prod_eq_two_mul up]
      exact Finset.dvd_prod_of_mem _ pm
    have p1dvd : p + 1 ∣ 2 * n := by
      have hd := odd_factor p (n.factorization p) hodd
      rw [Nat.add_comm (p ^ n.factorization p) 1] at hd
      exact hd.trans src_dvd
    have lte : padicValNat 5 (1 + p ^ n.factorization p) =
        padicValNat 5 (1 + p) + padicValNat 5 (n.factorization p) := by
      have h := padicValNat.pow_add_pow (x := p) (y := 1)
        (by decide : Odd 5) fivep1 n5p hodd
      rw [one_pow, Nat.add_comm (p ^ n.factorization p) 1, Nat.add_comm p 1] at h
      exact h
    exact le_trans (hA n up S spec card rough n3 meven mlarge simple even seed oddcard each
      m4 five sieve t m q tpos mo e5 qp qroot order strict qo qthree qhalf qfive
      ⟨p, pm, hp2, hpq, r19, eodd, lte, p1dvd⟩) (le_max_left A (max B C))
  · -- Case B: a repeated supplier inside S, exponent two modulo four.
    have hp := ((spec p).mp hpS).1
    have p2n : p ^ 2 ∣ n := ((spec p).mp hpS).2.2
    have pdvd : p ∣ n := (dvd_pow_self p (by decide)).trans p2n
    have pmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, pdvd, up.2.ne'⟩
    have hmem := Nat.dvd_of_mem_primeFactors pmem
    have he : n.factorization p = 2 * (n.factorization p / 2) := by
      have := emod
      omega
    have hodd : Odd (n.factorization p / 2) := by
      have := emod
      exact Nat.odd_iff.mpr (by omega)
    have fivep2 : 5 ∣ p ^ 2 + 1 := by
      have hm : (p * p) % 5 = 4 := by
        rcases r23 with h | h
        · rw [Nat.mul_mod, h] <;> norm_num
        · rw [Nat.mul_mod, h] <;> norm_num
      rw [pow_two, Nat.dvd_iff_mod_eq_zero]
      omega
    have n5p2 : ¬ 5 ∣ p ^ 2 := fun hd => by
      have h5p : 5 ∣ p := (by decide : Nat.Prime 5).dvd_of_dvd_pow hd
      have := Nat.dvd_iff_mod_eq_zero.mp h5p
      rcases r23 with h | h <;> omega
    have src_dvd : 1 + p ^ n.factorization p ∣ 2 * n := by
      rw [← prod_eq_two_mul up]
      exact Finset.dvd_prod_of_mem _ pmem
    have p2dvd : p ^ 2 + 1 ∣ 2 * n := by
      have hd := odd_factor (p ^ 2) (n.factorization p / 2) hodd
      rw [← pow_mul, ← he, Nat.add_comm (p ^ n.factorization p) 1] at hd
      exact hd.trans src_dvd
    have lte : padicValNat 5 (1 + p ^ n.factorization p) =
        padicValNat 5 (1 + p ^ 2) + padicValNat 5 (n.factorization p / 2) := by
      have key : ∀ k : ℕ, n.factorization p = 2 * k → Odd k →
          padicValNat 5 (1 + p ^ n.factorization p) =
            padicValNat 5 (1 + p ^ 2) + padicValNat 5 k := by
        intro k hk hok
        have h := padicValNat.pow_add_pow (x := p ^ 2) (y := 1)
          (by decide : Odd 5) fivep2 n5p2 hok
        rw [one_pow, Nat.add_comm ((p ^ 2) ^ k) 1, Nat.add_comm (p ^ 2) 1, ← pow_mul, ← hk] at h
        exact h
      exact key (n.factorization p / 2) he hodd
    rcases Nat.eq_or_lt_of_le card with h2 | h3
    · exact le_trans (hB n up S spec card h2.symm rough n3 meven mlarge simple even seed
        oddcard each m4 five (fun d hd => sieve h2.symm d hd) t m q tpos mo e5 qp qroot order
        strict qo qthree qhalf qfive ⟨p, hpS, hpq, r23, emod, lte, p2dvd⟩)
        (le_trans (le_max_left B C) (le_max_right A (max B C)))
    · exact le_trans (hC n up S spec card (by omega) rough n3 meven mlarge simple even seed
        oddcard each m4 five sieve t m q tpos mo e5 qp qroot order strict qo qthree qhalf
        qfive ⟨p, hpS, hpq, r23, emod, lte, p2dvd⟩)
        (le_trans (le_max_right B C) (le_max_right A (max B C)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2_H1_R1_H1_R1
