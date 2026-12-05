import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R2
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Base and exponent contributions to the valuation of a unitary perfect number

For each prime power component `r ^ e` whose shift is divisible by the odd
prime `q`, lifting the exponent separates the valuation of the shift into
that of `r ^ (q - 1) - 1` and that of `e`. Only repeated prime factors
contribute to the exponent sum. The two bounds may depend on `q`.
-/

-- Credit: @rautej1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R2_H2_R2

open scoped BigOperators

/-- Bound the sum of base valuations over the primes that supply a factor of q. -/
def H1 : Prop :=
  ∀ q : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let T := (n.primeFactors.erase q).filter (fun r => q ∣ 1 + r ^ n.factorization r)
    4 ≤ S.card → q.Prime → q ∣ c →
      (∑ r ∈ T, (r ^ (q - 1) - 1).factorization q) ≤ A

/-- Bound the sum of exponent valuations over repeated suppliers, including
the prime 2 when its exponent is repeated and its shift is divisible by q. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let T := (n.primeFactors.erase q).filter (fun r => q ∣ 1 + r ^ n.factorization r)
    4 ≤ S.card → q.Prime → q ∣ c →
      (∑ r ∈ T.filter (fun r => n.factorization r ≠ 1), (n.factorization r).factorization q) ≤ B

/-- Compare two applications of LTE at the common exponent 2e(q-1). -/
theorem factorization_shift {q r e : ℕ} (hq : q.Prime) (hodd : q ≠ 2)
    (hr : 1 < r) (he : e ≠ 0) (hs : q ∣ 1 + r ^ e) :
    (1 + r ^ e).factorization q =
      (r ^ (q - 1) - 1).factorization q + e.factorization q := by
  have : Fact q.Prime := ⟨hq⟩
  have oddq := hq.odd_of_ne_two hodd
  have qgt : 2 < q := by have := hq.two_le; omega
  have hm : q - 1 ≠ 0 := by omega
  have htwo : ¬q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) qgt
  have hminus : ¬q ∣ q - 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hbase : ¬q ∣ r := by
    intro h
    have hh : q ∣ r ^ e := h.trans (dvd_pow_self _ he)
    have : q ∣ 1 := (Nat.dvd_add_left hh).mp hs
    exact hq.not_dvd_one this
  have hcop := (hq.coprime_iff_not_dvd.mpr hbase).symm
  have hfermat := (Nat.ModEq.pow_totient hcop).symm.dvd'
  rw [Nat.totient_prime hq] at hfermat
  have hgt : 1 < r ^ e := one_lt_pow' hr he
  have hnofac : ¬q ∣ r ^ e - 1 := by
    intro hd
    have small := Nat.dvd_sub hs hd
    have diff : 1 + r ^ e - (r ^ e - 1) = 2 := by omega
    exact htwo (diff ▸ small)
  have hsplit : r ^ (e * 2) - 1 = (1 + r ^ e) * (r ^ e - 1) := by
    simpa only [pow_mul, one_pow, Nat.add_comm 1] using Nat.pow_two_sub_pow_two (r ^ e) 1
  have hsq : q ∣ r ^ (e * 2) - 1 := by
    rw [hsplit]
    exact dvd_mul_of_dvd_left hs _
  have hnodvd (k : ℕ) : ¬q ∣ r ^ k := fun h => hbase (hq.dvd_of_dvd_pow h)
  have lhs := padicValNat.pow_sub_pow (x := r ^ (e * 2)) (y := 1) oddq
    (one_lt_pow' hr (by positivity)) hsq (hnodvd _) hm
  have rhs := padicValNat.pow_sub_pow (x := r ^ (q - 1)) (y := 1) oddq
    (one_lt_pow' hr hm) hfermat (hnodvd _) (n := e * 2) (by positivity)
  simp only [one_pow, ← pow_mul] at lhs rhs
  rw [Nat.mul_comm (e * 2) (q - 1)] at lhs
  rw [hsplit, padicValNat.mul (by positivity) (by omega),
    padicValNat.eq_zero_of_not_dvd hnofac, padicValNat.eq_zero_of_not_dvd hminus] at lhs
  rw [padicValNat.mul he (by decide), padicValNat.eq_zero_of_not_dvd htwo] at rhs
  simp only [Nat.factorization_def _ hq]
  omega

/-- The base valuations account for all suppliers, and the exponent valuations
of the simple suppliers vanish. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R2.H2 := by
  intro bases exponents q
  obtain ⟨A, hA⟩ := bases q
  obtain ⟨B, hB⟩ := exponents q
  refine ⟨A + B, ?_⟩
  intro n hn
  dsimp only
  intro hS hq hc balance
  have hodd : q ≠ 2 := by
    rintro rfl
    obtain ⟨r, hr, hd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff
      (fun p => p ^ n.factorization p)).mp hc
    obtain ⟨hrn, hr2, _⟩ := Finset.mem_filter.mp hr
    exact hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (Nat.prime_of_mem_primeFactors hrn)).mp
      (Nat.prime_two.dvd_of_dvd_pow hd)).symm
  let T := (n.primeFactors.erase q).filter (fun r => q ∣ 1 + r ^ n.factorization r)
  have total : n.factorization q =
      (∑ r ∈ T, (r ^ (q - 1) - 1).factorization q) +
        ∑ r ∈ T, (n.factorization r).factorization q := by
    rw [balance, ← Finset.sum_add_distrib]
    unfold T
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hs : q ∣ 1 + r ^ n.factorization r
    · have hrn := Finset.mem_of_mem_erase hr
      have hrp := Nat.prime_of_mem_primeFactors hrn
      simpa only [if_pos hs] using factorization_shift hq hodd hrp.one_lt
        (hrp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hrn)).ne' hs
    · simp only [if_neg hs, Nat.factorization_eq_zero_of_not_dvd hs]
  have repeated : (∑ r ∈ T, (n.factorization r).factorization q) =
      ∑ r ∈ T.filter (fun r => n.factorization r ≠ 1), (n.factorization r).factorization q := by
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    by_cases he : n.factorization r = 1 <;> simp [he]
  rw [total, repeated]
  exact Nat.add_le_add (hA n hn hS hq hc) (hB n hn hS hq hc)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R2_H2_R2
