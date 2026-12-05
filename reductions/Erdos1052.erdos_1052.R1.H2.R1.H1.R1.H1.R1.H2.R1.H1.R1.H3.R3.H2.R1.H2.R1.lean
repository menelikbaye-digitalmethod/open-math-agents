import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1

-- Credit: @jonathanbertholet

/-!
Split the exact 23-and-31 residual balance by the distribution of the four
factors of three. The largest valuation is at least three in the first
case. Otherwise, valuations of exactly two can occur twice, once, or zero
times. Each case can use a separate finite replay of the exponent-eleven
search developed by @kaleidoKurt. The parent balance is from PR #50486.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1

open Finset
open scoped Classical

/-- One successor supplies at least three factors of three. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ R, 31 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^30*(∏ r ∈ R,(r+1)) = 2^(a+1)*(3^4*257*37*23*31)*(∏ r ∈ R,r) →
    (∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ R,(r+1).factorization 3 = 4) →
    (∃ r ∈ R, 3 ≤ (r+1).factorization 3) → a ≤ A

/-- The positive valuations are 2 and 2. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ R, 31 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^30*(∏ r ∈ R,(r+1)) = 2^(a+1)*(3^4*257*37*23*31)*(∏ r ∈ R,r) →
    (∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ R,(r+1).factorization 3 = 4) →
    (∀ r ∈ R, (r+1).factorization 3 ≤ 2) →
    (R.filter (fun r => (r+1).factorization 3 = 2)).card = 2 → a ≤ A

/-- The positive valuations are 2, 1, and 1. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ R, 31 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^30*(∏ r ∈ R,(r+1)) = 2^(a+1)*(3^4*257*37*23*31)*(∏ r ∈ R,r) →
    (∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ R,(r+1).factorization 3 = 4) →
    (∀ r ∈ R, (r+1).factorization 3 ≤ 2) →
    (R.filter (fun r => (r+1).factorization 3 = 2)).card = 1 → a ≤ A

/-- All four positive valuations equal one. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ R, 31 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^30*(∏ r ∈ R,(r+1)) = 2^(a+1)*(3^4*257*37*23*31)*(∏ r ∈ R,r) →
    (∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ R,(r+1).factorization 3 = 4) →
    (∀ r ∈ R, (r+1).factorization 3 ≤ 2) →
    (R.filter (fun r => (r+1).factorization 3 = 2)).card = 0 → a ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨A1, h1⟩ := h1
  obtain ⟨A2, h2⟩ := h2
  obtain ⟨A3, h3⟩ := h3
  obtain ⟨A4, h4⟩ := h4
  refine ⟨A1 + A2 + A3 + A4, ?_⟩
  intro a R hmod hlarge hres hprime hbalance hforbidden hbudget
  by_cases big : ∃ r ∈ R, 3 ≤ (r+1).factorization 3
  · have h := h1 a R hmod hlarge hres hprime hbalance hforbidden hbudget big
    omega
  · have small (r : ℕ) (hr : r ∈ R) : (r+1).factorization 3 ≤ 2 := by
      by_contra! h
      exact big ⟨r, hr, h⟩
    let T := R.filter (fun r => (r+1).factorization 3 = 2)
    have hsum : ∑ r ∈ T, (r+1).factorization 3 = 2 * T.card := by
      calc
        _ = ∑ _r ∈ T, (2 : ℕ) := by
          apply Finset.sum_congr rfl
          intro r hr
          exact (Finset.mem_filter.mp hr).2
        _ = _ := by simp [Nat.mul_comm]
    have hle : (∑ r ∈ T, (r+1).factorization 3) ≤
        ∑ r ∈ R, (r+1).factorization 3 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hc : T.card = 2 ∨ T.card = 1 ∨ T.card = 0 := by omega
    rcases hc with hc | hc | hc
    · have h := h2 a R hmod hlarge hres hprime hbalance hforbidden hbudget small hc
      omega
    · have h := h3 a R hmod hlarge hres hprime hbalance hforbidden hbudget small hc
      omega
    · have h := h4 a R hmod hlarge hres hprime hbalance hforbidden hbudget small hc
      omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1
