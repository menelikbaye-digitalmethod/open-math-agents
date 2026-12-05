import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1
import Mathlib
-- Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R1.H1: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

namespace Scratch1052R3H1

open scoped BigOperators ArithmeticFunction.Omega
open ArithmeticFunction

private lemma two_pow_sub_one_dvd {d e : ℕ} : 2 ^ d - 1 ∣ 2 ^ (d * e) - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.mul_succ, pow_add]
    have h1 : 1 ≤ 2 ^ (d * e) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have h12 : 1 ≤ 2 ^ (d * e) * 2 ^ d := Nat.mul_pos h1 h2
    have hEq : 2 ^ (d * e) * 2 ^ d - 1 = (2 ^ (d * e) - 1) * 2 ^ d + (2 ^ d - 1) := by
      zify [h1, h2, h12]
      ring
    rw [hEq]
    exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl

private lemma prime_of_mersenne {t k : ℕ} (ht : t.Prime) (hk : 1 + t = 2 ^ k) :
    2 ≤ k ∧ k.Prime := by
  have ht2 : 2 ≤ t := ht.two_le
  have hk2 : 2 ≤ k := by
    by_contra hklt
    push Not at hklt
    interval_cases k <;> omega
  refine ⟨hk2, Nat.prime_def.mpr ⟨hk2, ?_⟩⟩
  intro d hd
  obtain ⟨e, rfl⟩ := hd
  have hdiv : 2 ^ d - 1 ∣ t := by
    have hsub : 2 ^ (d * e) - 1 = t := by omega
    rw [← hsub]
    exact two_pow_sub_one_dvd
  rcases ht.eq_one_or_self_of_dvd _ hdiv with h1 | hself
  · left
    have h2d : 2 ^ d = 2 ^ 1 := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      omega
    exact Nat.pow_right_injective (by decide : 1 < 2) h2d
  · right
    have h2eq : 2 ^ d = 2 ^ (d * e) := by
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      omega
    exact Nat.pow_right_injective (by decide : 1 < 2) h2eq

theorem r1_h1 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        (∀ t ∈ S, ordCompl[2] (1 + t) = 1 →
          2 ≤ (1 + t).factorization 2 ∧ ((1 + t).factorization 2).Prime ∧
            1 + t = 2 ^ (1 + t).factorization 2) ∧
        Set.InjOn (fun t => (1 + t).factorization 2)
          ((S.filter (fun t => ordCompl[2] (1 + t) = 1) : Finset ℕ) : Set ℕ) := by
  intro c _ _ a S b u _ _ hS
  have hchar : ∀ t ∈ S, ordCompl[2] (1 + t) = 1 →
      2 ≤ (1 + t).factorization 2 ∧ ((1 + t).factorization 2).Prime ∧
        1 + t = 2 ^ (1 + t).factorization 2 := by
    intro t ht hoc
    have heq : 1 + t = 2 ^ (1 + t).factorization 2 := by
      have h := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
      rw [hoc, mul_one] at h
      exact h.symm
    obtain ⟨h2, hp⟩ := prime_of_mersenne (hS t ht).1 heq
    exact ⟨h2, hp, heq⟩
  refine ⟨hchar, ?_⟩
  intro x hx y hy hxy
  obtain ⟨hxS, hxoc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
  obtain ⟨hyS, hyoc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
  have hxEq := (hchar x hxS hxoc).2.2
  have hyEq := (hchar y hyS hyoc).2.2
  dsimp only at hxy
  rw [hxy] at hxEq
  omega

end Scratch1052R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1.H1 := Scratch1052R3H1.r1_h1
