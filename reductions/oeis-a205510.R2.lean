import OMAStatements.S_oeis_a205510
import Mathlib

/-!
# Reduction oeis-a205510.R2 of A205510

A205510 conjectures that infinitely many pairs of consecutive primes differ in exactly one
binary digit.

The elementary part is proved here. For every `m`, the numbers `4*m+1` and `4*m+3` differ
only in the second binary digit, so their Hamming distance is 1. When both are prime they are
consecutive, because the only integer between them, `4*m+2`, is even and greater than 2.

The open input `H1` is the Dickson prime-pair case `(4*m+1, 4*m+3)`: equivalently, infinitely
many twin primes `p, p+2` with `p ≡ 1 (mod 4)`. This is the classical progression of
Hamming's twin primes and it is not known. `H2` is the elementary bridge proved in
`hamming_four` below.
-/

namespace OMA.R_oeis_a205510_R2

open OMA.S_oeis_a205510

/-- Dickson's conjecture for the admissible pair `(4*m+1, 4*m+3)`: infinitely many `m` with
both values prime. Equivalently, infinitely many twin primes `p, p+2` with `p ≡ 1 (mod 4)`.
This is open. -/
def H1 : Prop := {m : ℕ | (4 * m + 1).Prime ∧ (4 * m + 3).Prime}.Infinite

/-- The elementary bridge: for every `m`, the binary Hamming distance between `4*m+1` and
`4*m+3` is one (they differ exactly in bit 1). -/
def H2 : Prop := ∀ m : ℕ, (4 * m + 1).Prime → (4 * m + 3).Prime →
  binaryHammingDistance (4 * m + 1) (4 * m + 3) = 1

/-- The two values differ exactly in the second binary digit. -/
lemma xor_four (m : ℕ) : (4 * m + 1) ^^^ (4 * m + 3) = 2 := by
  have h1 : 4 * m + 1 = Nat.bit true (2 * m) := by simp [Nat.bit]; ring
  have h3 : 4 * m + 3 = Nat.bit true (2 * m + 1) := by simp [Nat.bit]; ring
  rw [h1, h3, Nat.xor_bit]
  have he : (2 * m) ^^^ (2 * m + 1) = 1 := by
    have hodd : Even (2 * m) := ⟨m, by ring⟩
    have hx := Nat.xor_one_of_even hodd
    rw [← hx, ← Nat.xor_assoc]
    simp
  rw [he]
  simp [Nat.bit]

/-- The elementary bridge, proved. -/
lemma hamming_four (m : ℕ) :
    binaryHammingDistance (4 * m + 1) (4 * m + 3) = 1 := by
  unfold binaryHammingDistance
  rw [xor_four]
  decide

/-- `4*m+2` is not prime when `4*m+1` is. -/
lemma four_mul_add_two_not_prime {m : ℕ} (hp : (4 * m + 1).Prime) :
    ¬ (4 * m + 2).Prime := by
  intro h
  have hm : 1 ≤ m := by have := hp.two_le; omega
  have hdvd : 2 ∣ 4 * m + 2 := ⟨2 * m + 1, by ring⟩
  have hlt : 2 < 4 * m + 2 := by omega
  rcases h.eq_one_or_self_of_dvd 2 hdvd with h1 | h1 <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a205510.main := by
  intro h1 h2
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨m, ⟨hp1, hp3⟩, hmB⟩ := h1.exists_gt (Nat.nth Nat.Prime B)
  set n : ℕ := Nat.count Nat.Prime (4 * m + 1) with hn
  refine ⟨n, ?_, ?_⟩
  · -- membership in the target set
    have hnth1 : Nat.nth Nat.Prime n = 4 * m + 1 := by
      rw [hn]
      exact Nat.nth_count hp1
    have hnp : ¬ (4 * m + 2).Prime := four_mul_add_two_not_prime hp1
    have e1 : Nat.count Nat.Prime (4 * m + 2) = Nat.count Nat.Prime (4 * m + 1) + 1 := by
      have h := Nat.count_succ (p := Nat.Prime) (n := 4 * m + 1)
      rw [if_pos hp1] at h
      simpa [show 4 * m + 1 + 1 = 4 * m + 2 by ring] using h
    have e2 : Nat.count Nat.Prime (4 * m + 3) = Nat.count Nat.Prime (4 * m + 2) := by
      have h := Nat.count_succ (p := Nat.Prime) (n := 4 * m + 2)
      rw [if_neg hnp] at h
      simpa [show 4 * m + 2 + 1 = 4 * m + 3 by ring] using h
    have hc2 : Nat.count Nat.Prime (4 * m + 3) = n + 1 := by
      rw [e2, e1, ← hn]
    have hnth2 : Nat.nth Nat.Prime (n + 1) = 4 * m + 3 := by
      rw [← hc2]
      exact Nat.nth_count hp3
    simp only [Set.mem_setOf_eq]
    rw [hnth1, hnth2]
    exact h2 m hp1 hp3
  · -- the index is larger than B
    have hB : Nat.count Nat.Prime (Nat.nth Nat.Prime B) = B :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime B
    have hstep : Nat.count Nat.Prime (Nat.nth Nat.Prime B + 1) = B + 1 :=
      Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime B
    have hle : Nat.nth Nat.Prime B + 1 ≤ 4 * m + 1 := by omega
    have hmono : Nat.count Nat.Prime (Nat.nth Nat.Prime B + 1) ≤
        Nat.count Nat.Prime (4 * m + 1) := Nat.count_monotone (p := Nat.Prime) hle
    rw [← hn] at hmono
    omega

end OMA.R_oeis_a205510_R2
