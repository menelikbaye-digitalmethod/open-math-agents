import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2

/-!
Under the step hypotheses one endpoint has exactly three prime factors counted
with multiplicity and the other has at least five, and some prime repeats at
one of the endpoints. The length-three endpoint is either a cube, a square times
a distinct prime, or a squarefree product of three primes. Each shape gets its
own child, and every child is stated for both directions of the gap, taking the
raw jump equations, so each is self-contained. The cube child already follows
from the uniform surplus bound: a number with at least five prime factors has
surplus at least the four fifths power of itself, while a cube has surplus
one plus p plus p squared, which is smaller for p at least five, and p two or
three gives the other endpoint twenty or thirty nine with too few factors.
-/

-- Reduction OeisA56777.comesFromPrimeQuadruple_of_a.R2.H2.R2 of step OeisA56777.comesFromPrimeQuadruple_of_a.R2.H2
-- Credit: @theopavlove

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R2

open Nat OeisA56777
open scoped ArithmeticFunction.sigma
open OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2.A056777RepeatedTriple

def H1 : Prop :=
  ∀ a b : ℕ, b = a + 12 → totient b = totient a + 12 → σ 1 b = σ 1 a + 12 →
    ((∃ p : ℕ, p.Prime ∧ a = p ^ 3 ∧ 5 ≤ b.primeFactorsList.length) ∨
      (∃ p : ℕ, p.Prime ∧ b = p ^ 3 ∧ 5 ≤ a.primeFactorsList.length)) →
    False

def H2 : Prop :=
  ∀ a b : ℕ, b = a + 12 → totient b = totient a + 12 → σ 1 b = σ 1 a + 12 →
    ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ a = p ^ 2 * q ∧
        5 ≤ b.primeFactorsList.length) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ b = p ^ 2 * q ∧
        5 ≤ a.primeFactorsList.length)) →
    False

def H3 : Prop :=
  ∀ a b : ℕ, b = a + 12 → totient b = totient a + 12 → σ 1 b = σ 1 a + 12 →
    ((∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ a = p * q * r ∧ Squarefree a ∧
        ¬ Squarefree b ∧ 5 ≤ b.primeFactorsList.length) ∨
      (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ b = p * q * r ∧ Squarefree b ∧
        ¬ Squarefree a ∧ 5 ≤ a.primeFactorsList.length)) →
    False

private theorem exists_prime_mul_of_length_three {n : ℕ}
    (h : n.primeFactorsList.length = 3) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n = p * q * r := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  obtain ⟨x, y, z, heq⟩ : ∃ x y z, n.primeFactorsList = [x, y, z] := by
    generalize hl : n.primeFactorsList = l at h ⊢
    cases l with
    | nil => simp at h
    | cons x l =>
      cases l with
      | nil => simp at h
      | cons y l =>
        cases l with
        | nil => simp at h
        | cons z l =>
          cases l with
          | nil => exact ⟨x, y, z, rfl⟩
          | cons w l => simp at h
  have hx' : x ∈ n.primeFactorsList := by rw [heq]; simp
  have hy' : y ∈ n.primeFactorsList := by rw [heq]; simp
  have hz' : z ∈ n.primeFactorsList := by rw [heq]; simp
  have hx := Nat.prime_of_mem_primeFactorsList hx'
  have hy := Nat.prime_of_mem_primeFactorsList hy'
  have hz := Nat.prime_of_mem_primeFactorsList hz'
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  have hprod := Nat.prod_primeFactorsList hn
  rw [heq, List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, mul_one] at hprod
  exact hprod.symm.trans (mul_assoc x y z).symm

theorem main : H1 → H2 → H3 →
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2.H2 := by
  intro h1 h2 h3 n hA hlen hns _hc1 _hc2 _hsupp
  have ⟨_hnp, _hn1, hφ, hσ⟩ := hA
  rcases hlen with ⟨h3a, h5b⟩ | ⟨h3b, h5a⟩
  · by_cases hsq : Squarefree n
    · obtain ⟨p, q, r, hp, hq, hr, heq⟩ := exists_prime_mul_of_length_three h3a
      rcases hns with hns' | hns'
      · exact absurd hsq hns'
      · exact h3 n (n + 12) rfl hφ hσ
          (Or.inl ⟨p, q, r, hp, hq, hr, heq, hsq, hns', h5b⟩)
    · obtain ⟨p, q, hp, hq, heq⟩ :=
        pow_two_mul_of_nonsquarefree_length_three h3a hsq
      by_cases hpq : p = q
      · refine h1 n (n + 12) rfl hφ hσ (Or.inl ⟨p, hp, ?_, h5b⟩)
        rw [← hpq] at heq
        have hpow : p ^ 3 = p ^ 2 * p := by ring
        rw [hpow]
        exact heq
      · exact h2 n (n + 12) rfl hφ hσ (Or.inl ⟨p, q, hp, hq, hpq, heq, h5b⟩)
  · by_cases hsq : Squarefree (n + 12)
    · obtain ⟨p, q, r, hp, hq, hr, heq⟩ := exists_prime_mul_of_length_three h3b
      rcases hns with hns' | hns'
      · exact h3 n (n + 12) rfl hφ hσ
          (Or.inr ⟨p, q, r, hp, hq, hr, heq, hsq, hns', h5a⟩)
      · exact absurd hsq hns'
    · obtain ⟨p, q, hp, hq, heq⟩ :=
        pow_two_mul_of_nonsquarefree_length_three h3b hsq
      by_cases hpq : p = q
      · refine h1 n (n + 12) rfl hφ hσ (Or.inr ⟨p, hp, ?_, h5a⟩)
        rw [← hpq] at heq
        have hpow : p ^ 3 = p ^ 2 * p := by ring
        rw [hpow]
        exact heq
      · exact h2 n (n + 12) rfl hφ hσ (Or.inr ⟨p, q, hp, hq, hpq, heq, h5a⟩)

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R2
