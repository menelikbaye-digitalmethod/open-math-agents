import OMAReductions.R_OeisA234246_conjecture_6_R2
import Mathlib.Data.Nat.Totient

-- Reduction OeisA234246.conjecture_6.R2.H2.R1 of step OeisA234246.conjecture_6.R2.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA234246_conjecture_6_R2_H2_R1

open scoped BigOperators

/-- An odd total has one odd summand and one positive even summand. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → Odd n →
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = n ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1)

/-- For even totals outside the explicit Euler-product family, the two summands
are either both odd or both even. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → Even n →
    (¬ ∃ a : ℕ, 0 < a ∧ a.totient.primeFactors ⊆ a.primeFactors ∧
      n = a + a.totient * a) →
    ∃ a b m : ℕ, Odd a ∧ Odd b ∧
      ((a + b = n ∧ a.totient + b.totient = m * (m + 1)) ∨
        ∃ e f : ℕ, 2 ^ (e + 1) * a + 2 ^ (f + 1) * b = n ∧
          2 ^ e * a.totient + 2 ^ f * b.totient = m * (m + 1))

private theorem totient_pow_two_mul {b : ℕ} (hb : Odd b) (e : ℕ) :
    (2 ^ (e + 1) * b).totient = 2 ^ e * b.totient := by
  rw [Nat.totient_mul (hb.coprime_two_left.pow_left _),
    Nat.totient_prime_pow_succ Nat.prime_two]
  simp

private theorem totient_mul_same_support {a : ℕ} (ha : 0 < a)
    (h : a.totient.primeFactors ⊆ a.primeFactors) :
    (a.totient * a).totient = a.totient * a.totient := by
  have hm := Nat.totient_pos.mpr ha
  have hs : (a.totient * a).primeFactors = a.primeFactors := by
    rw [Nat.primeFactors_mul hm.ne' ha.ne', Finset.union_eq_right.mpr h]
  have ht := Nat.totient_mul_prod_primeFactors (a.totient * a)
  rw [hs] at ht
  have hprod : 0 < ∏ p ∈ a.primeFactors, p :=
    Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp
  apply Nat.eq_of_mul_eq_mul_right hprod
  calc
    (a.totient * a).totient * (∏ p ∈ a.primeFactors, p) =
        (a.totient * a) * (∏ p ∈ a.primeFactors, (p - 1)) := ht
    _ = a.totient * (a * (∏ p ∈ a.primeFactors, (p - 1))) := by rw [Nat.mul_assoc]
    _ = (a.totient * a.totient) * (∏ p ∈ a.primeFactors, p) := by
      rw [← Nat.totient_mul_prod_primeFactors a, Nat.mul_assoc]

private theorem witness_of_add {n a b m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : a + b = n) (hm : a.totient + b.totient = m * (m + 1)) :
    ∃ k, 0 < k ∧ k < n ∧ ∃ m : ℕ, k.totient + (n - k).totient = m * (m + 1) := by
  have hsub : n - a = b := by omega
  exact ⟨a, ha, by omega, m, by simpa only [hsub] using hm⟩

theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_6_R2.H2 := by
  intro h1 h2 n hn
  have htwo : 0 < (2 : ℕ) := by decide
  by_cases hfamily : ∃ a : ℕ, 0 < a ∧ a.totient.primeFactors ⊆ a.primeFactors ∧
      n = a + a.totient * a
  · obtain ⟨a, ha, hs, hsum⟩ := hfamily
    have hm := Nat.totient_pos.mpr ha
    apply witness_of_add ha (Nat.mul_pos hm ha) hsum.symm (m := a.totient)
    rw [totient_mul_same_support ha hs, Nat.mul_add, Nat.mul_one, Nat.add_comm]
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨a, b, m, ha, hb, h | ⟨e, f, hsum, htot⟩⟩ := h2 n hn he hfamily
    · exact witness_of_add ha.pos hb.pos h.1 h.2
    · apply witness_of_add (Nat.mul_pos (Nat.pow_pos htwo) ha.pos)
        (Nat.mul_pos (Nat.pow_pos htwo) hb.pos) hsum (m := m)
      simpa only [totient_pow_two_mul ha e, totient_pow_two_mul hb f] using htot
  · obtain ⟨a, b, e, m, ha, hb, hsum, htot⟩ := h1 n hn ho
    apply witness_of_add ha.pos (Nat.mul_pos (Nat.pow_pos htwo) hb.pos) hsum (m := m)
    simpa only [totient_pow_two_mul hb e] using htot

end OMA.R_OeisA234246_conjecture_6_R2_H2_R1
