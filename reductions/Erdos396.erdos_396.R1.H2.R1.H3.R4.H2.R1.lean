import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R4
import Mathlib

/-!
# Logarithmic Mersenne Instantiation, Large-Prime Uniqueness, and Kummer Base-`p` Digit Reduction (`R1.H2.R1.H3.R4.H2.R1`)

Reduces `OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4.H2` by proving unconditionally:

1. **Logarithmic Mersenne elimination (`logarithmic_option`)**: fixing `s = Nat.log 2 (k + 3)`
   automatically discharges all four Mersenne alignment constraints on `s` for every `k ≥ 17`,
   eliminating the existential variable `s` and fixing the alignment modulus
   `M(k) = (k + 2)! / 2 ^ (s - 1) * ∏_{p ∈ ((k+2)/2, k+2]} p`.
2. **Large-prime uniqueness across the window (`large_prime_unique_shift`)**: for any prime `p > L`
   and `L ≤ n`, at most one index `i < L` satisfies `p ∣ n - i`.
3. **Squarefree valuation collapse (`descFactorial_factorization_le_one`)**: consequently, if no
   `i < L` satisfies `p ^ 2 ∣ n - i`, then `(n.descFactorial L).factorization p ≤ 1` (and equals
   `0` unless some `i < L` has `p ∣ n - i`).

This splits `R1.H2.R1.H3.R4.H2` into:
- `H1`: Kummer's single-carry criterion (`p < 2 * ((n / p ^ r) % p) → 1 ≤ n.centralBinom.factorization p`
  for odd primes `p > 2`);
- `H2`: existence of a logarithmically aligned endpoint `n ≥ k + 2` (`M(k) ∣ n + 1`) whose window
  `{n - i | i < k + 2}` avoids `p ^ 2 ∣ n - i` for all primes `p > k + 2` and admits an upper-half
  base-`p` digit whenever `p ∣ n - i`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R1

open Finset

/-- Kummer single-carry base-`p` digit criterion: if an odd prime `p > 2` admits a base-`p` digit
`(n / p ^ r) % p` exceeding `p / 2`, then `p` divides `n.centralBinom`. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → 2 < p →
    (∃ r : ℕ, p < 2 * ((n / p ^ r) % p)) →
    1 ≤ n.centralBinom.factorization p

/-- Logarithmically aligned large-prime squarefree and upper-half base-`p` digit endpoint search
with `s = Nat.log 2 (k + 3)` fixed. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    let L := k + 2
    let s := Nat.log 2 (L + 1)
    ∃ n : ℕ, L ≤ n ∧
      (L.factorial / 2 ^ (s - 1) * ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) ∣ n + 1 ∧
      ∀ p : ℕ, p.Prime → L < p → ∀ i < L,
        ¬ p ^ 2 ∣ n - i ∧
        (p ∣ n - i → ∃ r : ℕ, p < 2 * ((n / p ^ r) % p))

/-- Any prime `p > L` divides at most one factor `n - i` (`i < L`) of `n.descFactorial L`. -/
lemma large_prime_unique_shift {n L p i j : ℕ} (hLp : L < p) (hLn : L ≤ n)
    (hi : i < L) (hj : j < L) (hdi : p ∣ n - i) (hdj : p ∣ n - j) :
    i = j := by
  rcases le_total i j with hij | hji
  · have hsub : (n - i) - (n - j) = j - i := by omega
    have hd : p ∣ j - i := by
      rw [← hsub]
      exact Nat.dvd_sub hdi hdj
    have hlt : j - i < p := by omega
    have hz : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
    omega
  · have hsub : (n - j) - (n - i) = i - j := by omega
    have hd : p ∣ i - j := by
      rw [← hsub]
      exact Nat.dvd_sub hdj hdi
    have hlt : i - j < p := by omega
    have hz : i - j = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
    omega

/-- If a prime `p > L` never divides `n - i` to the second power for `i < L`, then
`(n.descFactorial L).factorization p ≤ 1`. -/
lemma descFactorial_factorization_le_one {n L p : ℕ} (hp : p.Prime) (hLp : L < p) (hLn : L ≤ n)
    (hsq : ∀ i < L, ¬ p ^ 2 ∣ n - i) :
    (n.descFactorial L).factorization p ≤ 1 := by
  rw [Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod (fun i hi => by have := Finset.mem_range.mp hi; omega),
    Finsupp.finsetSum_apply]
  by_cases hex : ∃ i ∈ range L, p ∣ n - i
  · obtain ⟨i₀, hi₀_mem, hi₀_dvd⟩ := hex
    have hi₀ : i₀ < L := Finset.mem_range.mp hi₀_mem
    have hsum_single : ∑ i ∈ range L, (n - i).factorization p = (n - i₀).factorization p := by
      refine Finset.sum_eq_single i₀ ?_ ?_
      · intro j hj_mem hjne
        have hj : j < L := Finset.mem_range.mp hj_mem
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdj
        exact hjne (large_prime_unique_shift hLp hLn hj hi₀ hdj hi₀_dvd)
      · intro hnot; exact absurd hi₀_mem hnot
    rw [hsum_single]
    by_contra hgt
    have hge2 : 2 ≤ (n - i₀).factorization p := by omega
    exact hsq i₀ hi₀ ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hge2)
  · have hsum_zero : ∑ i ∈ range L, (n - i).factorization p = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdi
      exact hex ⟨i, hi, hdi⟩
    omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4.H2 := by
  intro hkummer hsearch k hk _hprev
  set L := k + 2
  set s := Nat.log 2 (L + 1)
  have hlog := OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4.logarithmic_option (L := L) (by omega)
  obtain ⟨_hs2, hbudget, hdepth, hmdvd⟩ := hlog
  obtain ⟨n, hLn, halign, hlarge⟩ := hsearch k hk
  refine ⟨s, n, le_rfl, hbudget, hdepth, hmdvd, hLn, halign, ?_⟩
  intro p hp hLp
  by_cases hdvd_all : p ∣ n.descFactorial L
  · rw [Nat.descFactorial_eq_prod_range] at hdvd_all
    obtain ⟨i, hi_mem, hi_dvd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd_all
    have hi : i < L := Finset.mem_range.mp hi_mem
    have hle1 : (n.descFactorial L).factorization p ≤ 1 :=
      descFactorial_factorization_le_one hp hLp hLn fun j hj => (hlarge p hp hLp j hj).1
    have hdig : ∃ r : ℕ, p < 2 * ((n / p ^ r) % p) := (hlarge p hp hLp i hi).2 hi_dvd
    have hcb : 1 ≤ n.centralBinom.factorization p := hkummer n p hp (by omega) hdig
    exact hle1.trans hcb
  · rw [Nat.factorization_eq_zero_of_not_dvd hdvd_all]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R1
