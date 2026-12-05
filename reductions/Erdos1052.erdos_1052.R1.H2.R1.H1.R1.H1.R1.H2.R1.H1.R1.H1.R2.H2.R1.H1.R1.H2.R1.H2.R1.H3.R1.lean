import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# Strip `5 ∈ T`, tighten the 3-adic budget, force a 5-adic donor, and split `k = 2, 3, 4`

In `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3`,
we are given `5 ∈ T` in the balance equation
`(2^p + 1) * (∏ r ∈ T, (r + 1)) = 2^(p - 3*k) * 9^k * (∏ r ∈ T, r)`
for a prime `p > 400` with `p % 3 = 2` and `2 ≤ k ≤ 4`.

1. By factoring out `5 ∈ T` (`U := T.erase 5`, where every `r ∈ U` now satisfies `5 < r`) and
   cancelling `5 + 1 = 6 = 2 * 3` from both sides, we obtain the stripped balance equation
   `(2^p + 1) * (∏ r ∈ U, (r + 1)) = 2^(p - 3*k - 1) * 3^(2*k - 1) * 5 * (∏ r ∈ U, r)`.
2. Since `p` is odd, `3 ∣ 2^p + 1`, so any subset `S ⊆ U` with `∀ r ∈ S, 3 ∣ r + 1` satisfies
   `3^(S.card + 1) ∣ 3^(2*k - 1)`, yielding the tighter 3-adic leaf budget `S.card ≤ 2*k - 2`.
3. Since `5` divides the right-hand side of the stripped balance equation, primality of `5` forces
   either `5 ∣ 2^p + 1` or `∃ q ∈ U, 5 ∣ q + 1`.
4. We then separate the three exponent levels `k = 2` (`H1`), `k = 3` (`H2`), and `k = 4` (`H3`).
-/

-- Credit: @dotneet

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (three_dvd_two_pow_add_one)
open Finset

/-- For `k = 2`, the stripped balance after removing `5` has no solution for `p > 400`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → ∀ U : Finset ℕ,
    (∀ r ∈ U, r.Prime ∧ 5 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2 ^ p + 1) * (∏ r ∈ U, (r + 1)) = 2 ^ (p - 7) * 27 * 5 * (∏ r ∈ U, r) →
    (5 ∣ 2 ^ p + 1 ∨ ∃ q ∈ U, 5 ∣ q + 1) →
    (∀ S ⊆ U, (∀ r ∈ S, 3 ∣ r + 1) → S.card ≤ 2) → False

/-- For `k = 3`, uniform bound on `p` in the stripped balance after removing `5`. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → ∀ U : Finset ℕ,
    (∀ r ∈ U, r.Prime ∧ 5 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2 ^ p + 1) * (∏ r ∈ U, (r + 1)) = 2 ^ (p - 10) * 243 * 5 * (∏ r ∈ U, r) →
    (5 ∣ 2 ^ p + 1 ∨ ∃ q ∈ U, 5 ∣ q + 1) →
    (∀ S ⊆ U, (∀ r ∈ S, 3 ∣ r + 1) → S.card ≤ 4) → p ≤ B

/-- For `k = 4`, uniform bound on `p` in the stripped balance after removing `5`. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → ∀ U : Finset ℕ,
    (∀ r ∈ U, r.Prime ∧ 5 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2 ^ p + 1) * (∏ r ∈ U, (r + 1)) = 2 ^ (p - 13) * 2187 * 5 * (∏ r ∈ U, r) →
    (5 ∣ 2 ^ p + 1 ∨ ∃ q ∈ U, 5 ∣ q + 1) →
    (∀ S ⊆ U, (∀ r ∈ S, 3 ∣ r + 1) → S.card ≤ 6) → p ≤ B

theorem strip_five_balance {p k : ℕ} {T : Finset ℕ} (hp : 400 < p) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (h5 : 5 ∈ T)
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r)) :
    (2 ^ p + 1) * (∏ r ∈ T.erase 5, (r + 1)) =
      2 ^ (p - 3 * k - 1) * 3 ^ (2 * k - 1) * 5 * (∏ r ∈ T.erase 5, r) := by
  have hprod1 : (∏ r ∈ T, (r + 1)) = 6 * (∏ r ∈ T.erase 5, (r + 1)) := by
    have := Finset.mul_prod_erase T (fun r => r + 1) h5
    simpa using this.symm
  have hprod2 : (∏ r ∈ T, r) = 5 * (∏ r ∈ T.erase 5, r) :=
    (Finset.mul_prod_erase T (fun r => r) h5).symm
  have hpow2 : 2 ^ (p - 3 * k) = 2 * 2 ^ (p - 3 * k - 1) := by
    have hexp : p - 3 * k = (p - 3 * k - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ']
  have hpow3 : 9 ^ k = 3 * 3 ^ (2 * k - 1) := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_mul]
    have hexp : 2 * k = (2 * k - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ']
  rw [hprod1, hprod2, hpow2, hpow3] at E
  have h6 : 6 * ((2 ^ p + 1) * (∏ r ∈ T.erase 5, (r + 1))) =
      6 * (2 ^ (p - 3 * k - 1) * 3 ^ (2 * k - 1) * 5 * (∏ r ∈ T.erase 5, r)) := by
    linear_combination E
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) h6

theorem stripped_three_budget {p k : ℕ} {U S : Finset ℕ}
    (hodd : p % 2 = 1) (hU : ∀ q ∈ U, q.Prime ∧ 5 < q) (hSU : S ⊆ U)
    (hthree : ∀ r ∈ S, 3 ∣ r + 1)
    (E' : (2 ^ p + 1) * (∏ r ∈ U, (r + 1)) =
      2 ^ (p - 3 * k - 1) * 3 ^ (2 * k - 1) * 5 * (∏ r ∈ U, r)) :
    S.card ≤ 2 * k - 2 := by
  have left_dvd : 3 ^ S.card ∣ ∏ r ∈ U, (r + 1) := by
    rw [← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hthree).trans
      (Finset.prod_dvd_prod_of_subset S U _ hSU)
  have hd := mul_dvd_mul (three_dvd_two_pow_add_one hodd) left_dvd
  have hd' : 3 ^ (S.card + 1) ∣ (2 ^ (p - 3 * k - 1) * 3 ^ (2 * k - 1)) * (5 * (∏ r ∈ U, r)) := by
    have hrw : (2 ^ (p - 3 * k - 1) * 3 ^ (2 * k - 1)) * (5 * (∏ r ∈ U, r)) =
        2 ^ (p - 3 * k - 1) * 3 ^ (2 * k - 1) * 5 * (∏ r ∈ U, r) := by ring
    rw [hrw, ← E', pow_succ, Nat.mul_comm (3 ^ S.card) 3]
    exact hd
  have hcU : (3 ^ (S.card + 1)).Coprime (∏ q ∈ U, q) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    exact fun q h => (Nat.coprime_primes Nat.prime_three (hU q h).1).mpr (by have := (hU q h).2; omega)
  have hc5 : (3 ^ (S.card + 1)).Coprime 5 := (by decide : Nat.Coprime 3 5).pow_left _
  have hc_right : (3 ^ (S.card + 1)).Coprime (5 * (∏ q ∈ U, q)) := hc5.mul_right hcU
  have c2 : (3 ^ (S.card + 1)).Coprime (2 ^ (p - 3 * k - 1)) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  have rd := c2.dvd_of_dvd_mul_left (hc_right.dvd_of_dvd_mul_right hd')
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp rd
  omega

theorem stripped_five_donor {p k : ℕ} {U : Finset ℕ}
    (E' : (2 ^ p + 1) * (∏ r ∈ U, (r + 1)) =
      2 ^ (p - 3 * k - 1) * 3 ^ (2 * k - 1) * 5 * (∏ r ∈ U, r)) :
    5 ∣ 2 ^ p + 1 ∨ ∃ q ∈ U, 5 ∣ q + 1 := by
  have hdvd : 5 ∣ (2 ^ p + 1) * (∏ r ∈ U, (r + 1)) := by
    rw [E']
    refine ⟨2 ^ (p - 3 * k - 1) * 3 ^ (2 * k - 1) * (∏ r ∈ U, r), ?_⟩
    ring
  have hp5 : Nat.Prime 5 := by decide
  rcases hp5.dvd_mul.mp hdvd with h | h
  · exact Or.inl h
  · obtain ⟨q, hqU, hq5⟩ := Prime.exists_mem_finset_dvd hp5.prime h
    exact Or.inr ⟨q, hqU, hq5⟩

theorem main :
    H1 → H2 → H3 →
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  rintro h1 ⟨B3, hB3⟩ ⟨B4, hB4⟩
  refine ⟨max B3 B4, fun p hp h400 h3 k hk2 hk4 T hT E h5 => ?_⟩
  let U := T.erase 5
  have hU : ∀ r ∈ U, r.Prime ∧ 5 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ) := by
    intro r hr
    have hr5 : r ≠ 5 := (Finset.mem_erase.mp hr).1
    have hrT : r ∈ T := (Finset.mem_erase.mp hr).2
    obtain ⟨hpr, hgt3, hnot⟩ := hT r hrT
    have hne4 : r ≠ 4 := by rintro rfl; exact absurd hpr (by decide)
    exact ⟨hpr, by omega, hnot⟩
  have E' := strip_five_balance h400 hk2 hk4 h5 E
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hbudg : ∀ S ⊆ U, (∀ r ∈ S, 3 ∣ r + 1) → S.card ≤ 2 * k - 2 :=
    fun S hSU hS3 => stripped_three_budget hodd (fun q hq => ⟨(hU q hq).1, (hU q hq).2.1⟩) hSU hS3 E'
  have hdon := stripped_five_donor E'
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · exact (h1 p hp h400 h3 U hU E' hdon hbudg).elim
  · exact (hB3 p hp h400 h3 U hU E' hdon hbudg).trans (le_max_left B3 B4)
  · exact (hB4 p hp h400 h3 U hU E' hdon hbudg).trans (le_max_right B3 B4)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
