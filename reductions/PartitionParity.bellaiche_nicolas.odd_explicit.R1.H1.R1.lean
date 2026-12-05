import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1
import Mathlib

/-!
Alternative effective proof of the middle range using Eichhorn,
A New Lower Bound on the Number of Odd Values of the Ordinary
Partition Function (2009), Lemma 2.1 and equation (2.2),
and Bennett, Martin, O'Bryant, Rechnitzer, Explicit Bounds for
Primes in Arithmetic Progressions (2018), arXiv:1802.00085.

The finite interval can be certified by the characteristic-two
Euler inverse, as in csjune's work on PR 146025 (a stronger finite
bound than the root theorem's bound is needed here).

The two prime families p and 9*p are disjoint. By Eichhorn both
give odd 4-core coefficients. The support of the second factor
in his equation (2.2), through x, contains at most
1 + sqrt(x/6 + 1/9) integers, hence at most 0.42*sqrt(x)
when x >= 10^10. H2 isolates the resulting counting inequality.
H3 follows from the explicit theta estimate, since each prime
contributes at most log y and phi(8) = 4.

Credit: @f58364. Numerical assembly only; all three inputs are
explicitly stated as hypotheses for subsequent independent proofs.
-/

namespace OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H1_R1

open Real

def H1 : Prop := ∀ x : ℝ, 7 ≤ x → x ≤ 10^10 →
  4.57 * sqrt x / log x ≤
    ({n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ)

def H2 : Prop := ∀ x : ℝ, 10^10 ≤ x →
  ({p : ℕ | (p : ℝ) ≤ 8*x ∧ Nat.Prime p ∧ p % 8 = 5}.ncard : ℝ) +
  ({p : ℕ | (p : ℝ) ≤ 8*x/9 ∧ Nat.Prime p ∧ p % 8 = 5}.ncard : ℝ) ≤
  0.42 * sqrt x *
    ({n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ)

def H3 : Prop := ∀ y : ℝ, 8000000000 ≤ y →
  0.249 * y / log y ≤
    ({p : ℕ | (p : ℝ) ≤ y ∧ Nat.Prime p ∧ p % 8 = 5}.ncard : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1.H1 := by
  intro hfinite hcount hprime x hx _
  by_cases hsmall : x ≤ (10:ℝ)^10
  · exact hfinite x hx hsmall
  have hxlarge : (10:ℝ)^10 ≤ x := (lt_of_not_ge hsmall).le
  have hxpos : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  have hx8 : 8000000000 ≤ 8*x := by norm_num at hxlarge ⊢; linarith
  have hx9 : 8000000000 ≤ 8*x/9 := by norm_num at hxlarge ⊢; linarith
  have hl8 : 0 < log (8*x) := log_pos (by linarith)
  have hl9 : 0 < log (8*x/9) := log_pos (by linarith)
  have hpow : (8:ℝ)^10 ≤ x := (by norm_num : (8:ℝ)^10 ≤ (10:ℝ)^10).trans hxlarge
  have hlog := log_le_log (by positivity : 0 < (8:ℝ)^10) hpow
  rw [Real.log_pow] at hlog
  have hratio : log (8*x) ≤ 1.1 * log x := by
    rw [Real.log_mul (by norm_num : (8:ℝ) ≠ 0) hxpos.ne']
    norm_num at hlog
    linarith
  have hratio9 : log (8*x/9) ≤ 1.1 * log x :=
    (log_le_log (by positivity : 0 < 8*x/9) (by linarith : 8*x/9 ≤ 8*x)).trans hratio
  let P : ℝ → ℝ := fun y =>
    ({p : ℕ | (p : ℝ) ≤ y ∧ Nat.Prime p ∧ p % 8 = 5}.ncard : ℝ)
  let A : ℝ := ({n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ)
  have hp8 : 0.249 * (8*x) / log (8*x) ≤ P (8*x) := hprime (8*x) hx8
  have hp9 : 0.249 * (8*x/9) / log (8*x/9) ≤ P (8*x/9) := hprime (8*x/9) hx9
  have hp8' : 0.249*(8*x) ≤ P (8*x)*(1.1*log x) := by
    calc
      _ ≤ P (8*x)*log (8*x) := (div_le_iff₀ hl8).mp hp8
      _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by dsimp [P]; positivity)
  have hp9' : 0.249*(8*x/9) ≤ P (8*x/9)*(1.1*log x) := by
    calc
      _ ≤ P (8*x/9)*log (8*x/9) := (div_le_iff₀ hl9).mp hp9
      _ ≤ _ := mul_le_mul_of_nonneg_left hratio9 (by dsimp [P]; positivity)
  have hsum : 0.249*(8*x) + 0.249*(8*x/9) ≤
      (P (8*x) + P (8*x/9))*(1.1*log x) := by
    rw [add_mul]
    exact add_le_add hp8' hp9'
  have hcount' : P (8*x) + P (8*x/9) ≤ 0.42*sqrt x*A := hcount x hxlarge
  have hprod := mul_le_mul_of_nonneg_right hcount' (by positivity : 0 ≤ 1.1*log x)
  have hc : 4.57*(0.42*1.1)*x ≤ 0.249*(8*x) + 0.249*(8*x/9) := by
    nlinarith only [hxpos.le]
  have hfinal := hc.trans (hsum.trans hprod)
  have hs : 0 < sqrt x := sqrt_pos.mpr hxpos
  have hscaled : (4.57*sqrt x)*(0.42*1.1*sqrt x) ≤
      (A*log x)*(0.42*1.1*sqrt x) := by
    calc
      _ = 4.57*(0.42*1.1)*x := by
        linear_combination (4.57*0.42*1.1) * (sq_sqrt hxpos.le)
      _ ≤ (0.42*sqrt x*A)*(1.1*log x) := hfinal
      _ = _ := by ring
  change 4.57*sqrt x/log x ≤ A
  exact (div_le_iff₀ hl).mpr (le_of_mul_le_mul_right hscaled (by positivity))

end OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H1_R1
