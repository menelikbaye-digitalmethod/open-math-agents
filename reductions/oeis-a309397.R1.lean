import OMAStatements.S_oeis_a309397
import Mathlib

/-!
Reduction oeis-a309397.R1 of A309397: for `n > 3`, if `gcd(n^2, numerator(H_{n-1})) = n^2`
then `n` is prime.

Proved here: the statement for every even `n` (the numerator of a harmonic number `H_m` with
`m ≥ 2` is odd, by the `2`-adic valuation of `H_m`, so `n^2` cannot divide it).  What is left is
the odd composite case, split into odd prime powers (`H1`) and odd composites with at least two
prime factors (`H2`).
-/

namespace OMA.R_oeis_a309397_R1

/-- Odd composite prime powers `n = p^k`: `n^2` does not divide the numerator of `H_{n-1}`. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → Odd n → ¬ Nat.Prime n → IsPrimePow n →
  ¬ n ^ 2 ∣ OMA.S_oeis_a309397.harmonicNum (n - 1)

/-- Odd composites that are not prime powers: `n^2` does not divide the numerator of
`H_{n-1}`. -/
def H2 : Prop := ∀ n : ℕ, 3 < n → Odd n → ¬ Nat.Prime n → ¬ IsPrimePow n →
  ¬ n ^ 2 ∣ OMA.S_oeis_a309397.harmonicNum (n - 1)

lemma sum_eq_harmonic (m : ℕ) :
    (Finset.Icc 1 m).sum (fun i => (1 : ℚ) / (i : ℚ)) = harmonic m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, harmonic_succ]
    simp

lemma num_odd (m : ℕ) (hm : 2 ≤ m) : ¬ 2 ∣ (harmonic m).num.natAbs := by
  intro h
  have hv := padicValRat_two_harmonic m
  have hlog : 1 ≤ Nat.log 2 m := Nat.log_pos (by norm_num) hm
  have hden : ¬ 2 ∣ (harmonic m).den := by
    intro hd
    have hc : Nat.gcd (harmonic m).num.natAbs (harmonic m).den = 1 := (harmonic m).reduced
    have h2 := Nat.dvd_gcd h hd
    rw [hc] at h2
    omega
  unfold padicValRat at hv
  rw [padicValNat.eq_zero_of_not_dvd hden] at hv
  have h0 : (0 : ℤ) ≤ (padicValInt 2 (harmonic m).num : ℤ) := Int.natCast_nonneg _
  have h1 : (1 : ℤ) ≤ (Nat.log 2 m : ℤ) := by exact_mod_cast hlog
  push_cast at hv
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309397.main := by
  intro h1 h2 n hn h
  unfold OMA.S_oeis_a309397.a309397 at h
  have hdvd : n ^ 2 ∣ OMA.S_oeis_a309397.harmonicNum (n - 1) := by
    rw [← h]
    exact Nat.gcd_dvd_right _ _
  by_contra hp
  rcases Nat.even_or_odd n with he | ho
  · have h2n : 2 ∣ n ^ 2 := Dvd.dvd.pow he.two_dvd (by norm_num)
    have h2d := dvd_trans h2n hdvd
    unfold OMA.S_oeis_a309397.harmonicNum at h2d
    rw [sum_eq_harmonic] at h2d
    exact num_odd (n - 1) (by omega) h2d
  · by_cases hpp : IsPrimePow n
    · exact h1 n hn ho hp hpp hdvd
    · exact h2 n hn ho hp hpp hdvd

end OMA.R_oeis_a309397_R1
