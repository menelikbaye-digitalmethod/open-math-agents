import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R2
import Mathlib

/-!
# Reusable balance-equation and seed-modulus lemmas for Erdos1052 Wave 5A (18 slots)
-/

namespace Scratch1052W5A

open scoped BigOperators

private lemma prod_odd_of_forall_odd {S : Finset ℕ} (h : ∀ q ∈ S, Odd q) :
    Odd (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq]
    exact (h q (Finset.mem_insert_self _ _)).mul
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem bal_two_adic :
    ∀ c : ℕ, Odd c → ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 ∧ S.card ≤ a + 1 := by
  intro c hc a S b u _ hsub hS hbal
  have hu0 : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hP0 : (∏ q ∈ S, (1 + q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hQ0 : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hS q hq).1.ne_zero
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hQodd : Odd (∏ q ∈ S, q) := prod_odd_of_forall_odd fun q hq =>
    (hS q hq).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hsub hq)).1; omega)
  have hodd_rhs : Odd (c * ∏ q ∈ S, q) := hc.mul hQodd
  have hnot2 : ¬ 2 ∣ c * ∏ q ∈ S, q := fun h => by
    rcases hodd_rhs with ⟨k, hk⟩; rcases h with ⟨m, hm⟩; omega
  have hrhs_eq : (2 * (2 ^ a * c)) * (∏ q ∈ S, q) = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) := by
    rw [pow_succ]; ring
  have hfac_eq : (u * ∏ q ∈ S, (1 + q)).factorization 2 =
      (2 ^ (a + 1) * (c * ∏ q ∈ S, q)).factorization 2 := by
    rw [hbal, hrhs_eq]
  rw [Nat.factorization_mul hu0 hP0, Finsupp.add_apply] at hfac_eq
  rw [Nat.factorization_mul (by positivity) (mul_ne_zero hc0 hQ0), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero] at hfac_eq
  have hprod_fac : (∏ q ∈ S, (1 + q)).factorization 2 = ∑ q ∈ S, (1 + q).factorization 2 := by
    rw [Nat.factorization_prod (g := fun q => 1 + q) (fun q _ => by omega), Finsupp.finsetSum_apply]
  have hsum_le : (∑ q ∈ S, (1 + q).factorization 2) ≤ a + 1 := by
    rw [← hprod_fac]; omega
  have hcard_le : S.card ≤ ∑ q ∈ S, (1 + q).factorization 2 := by
    have h1 : ∀ q ∈ S, 1 ≤ (1 + q).factorization 2 := fun q hq => by
      have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
      have hqo : Odd q := (hS q hq).1.odd_of_ne_two (by omega)
      have h2q : 2 ∣ 1 + q := by rcases hqo with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
      exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2q
    calc S.card = ∑ _q ∈ S, 1 := by simp
      _ ≤ ∑ q ∈ S, (1 + q).factorization 2 := Finset.sum_le_sum h1
  exact ⟨hsum_le, le_trans hcard_le hsum_le⟩

end Scratch1052W5A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R2.H1 := Scratch1052W5A.bal_two_adic
