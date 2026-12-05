import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R23 of Erdős Problem 396

/-!
# Pairwise Shift-GCD Factorial Bound, `n ≡ 0 (mod p^(k+1))` Ultrametric Law, and Individual-Factor Split (`R23`)

We reduce Erdős Problem 396 via the pairwise GCD structure of consecutive shifts `n - i` (`0 ≤ i ≤ k`)
and the `n ≡ 0 (mod p^(k+1))` ultrametric valuation law:

1. **Pairwise Shift-GCD Theorem & Zero-Residue Ultrametric Valuation (`H1`)**:
   - for all `k < n` and `0 ≤ i < j ≤ k`,
     `Nat.gcd (n - i) (n - j) ∣ j - i` and `Nat.gcd (n - i) (n - j) ∣ k.factorial`;
   - for all `k < n` and every prime `p` with `p ^ (k + 1) ∣ n`, ultrametric cancellation on
     `(n - (j + 1)) + (j + 1) = n` gives
     `((n - 1).descFactorial k).factorization p = (k.factorial).factorization p` and
     `(n.descFactorial (k + 1)).factorization p = n.factorization p + (k.factorial).factorization p`.
2. **Unconditional Single-Shift Isolation Above `k` & Individual-Factor Equivalence (`main`)**:
   from `Nat.gcd (n - i) (n - j) ∣ j - i` we prove unconditionally that every prime `p > k` divides
   at most one shift `n - i` (`i ≤ k`), making `n.descFactorial (k + 1) ∣ n.centralBinom` strictly
   equivalent to `p ≤ k` valuation domination plus individual prime-power divisibility
   `p ^ ((n - i).factorization p) ∣ n.centralBinom` for each `i ≤ k` and `p > k`.
-/

namespace OMA.R_Erdos396_erdos_396_R23

open Finset
open scoped BigOperators

/-- Pairwise GCD divisibility `gcd(n - i, n - j) ∣ j - i ∣ k!` across `[n - k, n]` and exact
ultrametric valuation formula along `p ^ (k + 1) ∣ n`. -/
def H1 : Prop :=
  (∀ k n i j : ℕ, k < n → i < j → j ≤ k →
    Nat.gcd (n - i) (n - j) ∣ j - i ∧ Nat.gcd (n - i) (n - j) ∣ k.factorial) ∧
  (∀ k n p : ℕ, k < n → p.Prime → p ^ (k + 1) ∣ n →
    ((n - 1).descFactorial k).factorization p = (k.factorial).factorization p ∧
    (n.descFactorial (k + 1)).factorization p = n.factorization p + (k.factorial).factorization p)

/-- Equivalent individual-factor prime-power divisibility core above `k` equipped with the
`p ^ (k + 1) ∣ n` ultrametric valuation law. -/
def H2 : Prop :=
  ∀ k : ℕ,
    (∀ n p : ℕ, k < n → p.Prime → p ^ (k + 1) ∣ n →
      (n.descFactorial (k + 1)).factorization p = n.factorization p + (k.factorial).factorization p) →
    ∃ n : ℕ,
      k < n ∧
      (∀ p : ℕ, p.Prime → p ≤ k →
        (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
      (∀ i ≤ k, ∀ p : ℕ, p.Prime → k < p →
        p ^ ((n - i).factorization p) ∣ n.centralBinom)

lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) : n.descFactorial m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ]
    exact mul_ne_zero (by omega) (ih (by omega))

lemma descFactorial_factorization_eq_sum {n m : ℕ} (h : m ≤ n) (p : ℕ) :
    (n.descFactorial m).factorization p = ∑ i ∈ Finset.range m, (n - i).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Finset.sum_range_succ, ← ih (by omega),
      Nat.factorization_mul (by omega) (descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, Nat.add_comm]

lemma prime_hits_desc {p x w : ℕ} (hp : p.Prime) (hd : p ∣ x.descFactorial w) :
    ∃ i < w, p ∣ x - i := by
  induction w with
  | zero => exfalso; exact hp.not_dvd_one (by simpa using hd)
  | succ w ih =>
    rw [Nat.descFactorial_succ] at hd
    rcases hp.dvd_mul.mp hd with hxw | hprev
    · exact ⟨w, Nat.lt_succ_self w, hxw⟩
    · obtain ⟨i, hiw, hxi⟩ := ih hprev
      exact ⟨i, hiw.trans (Nat.lt_succ_self w), hxi⟩

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨h_gcd, h_zero_prog⟩ h2 k
  obtain ⟨n, hkn, hsmall, hlarge⟩ :=
    h2 k (fun n p hkn' hp hd => (h_zero_prog k n p hkn' hp hd).2)
  refine ⟨n, ?_⟩
  have hdf_nz : n.descFactorial (k + 1) ≠ 0 := descFactorial_ne_zero_of_le (by omega)
  have hcb_nz : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hdf_nz hcb_nz]
  intro p
  by_cases hp : p.Prime
  · by_cases hple : p ≤ k
    · exact hsmall p hp hple
    · push Not at hple
      by_cases hpdvd : p ∣ n.descFactorial (k + 1)
      · obtain ⟨i₀, hi₀_lt, hp_ni₀⟩ := prime_hits_desc hp hpdvd
        have hi₀_le : i₀ ≤ k := by omega
        have hother_zero :
            ∑ i ∈ (Finset.range (k + 1)).erase i₀, (n - i).factorization p = 0 := by
          refine Finset.sum_eq_zero fun i hi_er => ?_
          obtain ⟨hne_i, hi_r⟩ := Finset.mem_erase.mp hi_er
          have hi_le : i ≤ k := by have := Finset.mem_range.mp hi_r; omega
          have hnot_dvd : ¬ p ∣ n - i := by
            intro hp_ni
            have hp_g : p ∣ Nat.gcd (n - i) (n - i₀) := Nat.dvd_gcd hp_ni hp_ni₀
            rcases lt_trichotomy i i₀ with hlt | rfl | hgt_i
            · have hg_diff := (h_gcd k n i i₀ hkn hlt hi₀_le).1
              have hle_diff := Nat.le_of_dvd (by omega) (hp_g.trans hg_diff)
              omega
            · exact hne_i rfl
            · have hp_g' : p ∣ Nat.gcd (n - i₀) (n - i) := Nat.dvd_gcd hp_ni₀ hp_ni
              have hg_diff := (h_gcd k n i₀ i hkn hgt_i hi_le).1
              have hle_diff := Nat.le_of_dvd (by omega) (hp_g'.trans hg_diff)
              omega
          exact Nat.factorization_eq_zero_of_not_dvd hnot_dvd
        have hsum_single :
            (n.descFactorial (k + 1)).factorization p = (n - i₀).factorization p := by
          rw [descFactorial_factorization_eq_sum (by omega : k + 1 ≤ n) p,
            ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi₀_lt),
            hother_zero, add_zero]
        rw [hsum_single]
        exact (hp.pow_dvd_iff_le_factorization hcb_nz).mp (hlarge i₀ hi₀_le p hp hple)
      · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]
        exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R23
