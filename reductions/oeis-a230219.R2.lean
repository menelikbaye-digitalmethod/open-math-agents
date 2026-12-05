import OMAStatements.S_oeis_a230219
import Mathlib

-- Reduction oeis-a230219.R2 of A230219: Number of ways to write 2*n + 1 = p + q + r with p <= q such that p, q, r are primes in A230217 and p + q + 9 is also prime.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.


namespace OMA.R_oeis_a230219_R2

open OMA.S_oeis_a230219
open Finset ZMod

private theorem expand_integrand {M : ℕ} [NeZero M] (A B : Finset ℕ) (T k : ZMod M) :
    stdAddChar (T * k) * (∑ p ∈ A, stdAddChar (-((p : ZMod M) * k))) ^ 2 *
        (∑ r ∈ B, stdAddChar (-((r : ZMod M) * k))) =
      ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ B, stdAddChar ((T - ((p + q + r : ℕ) : ZMod M)) * k) := by
  calc
    _ = ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ B,
        stdAddChar (T * k) * stdAddChar (-((p : ZMod M) * k)) *
          stdAddChar (-((q : ZMod M) * k)) * stdAddChar (-((r : ZMod M) * k)) := by
      simp only [pow_two, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      apply Finset.sum_congr rfl
      intro r hr
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      ring

private theorem exists_congruent_triple_of_fourier_pos {M : ℕ} [NeZero M] (A B : Finset ℕ)
    (T : ZMod M)
    (h : 0 < (∑ k : ZMod M,
      stdAddChar (T * k) * (∑ p ∈ A, stdAddChar (-((p : ZMod M) * k))) ^ 2 *
        (∑ r ∈ B, stdAddChar (-((r : ZMod M) * k)))).re) :
    ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ B, ((p + q + r : ℕ) : ZMod M) = T := by
  classical
  by_contra hnone
  have hzero : (∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ B,
      ∑ k : ZMod M, stdAddChar ((T - ((p + q + r : ℕ) : ZMod M)) * k)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply Finset.sum_eq_zero
    intro q hq
    apply Finset.sum_eq_zero
    intro r hr
    let d : ZMod M := T - ((p + q + r : ℕ) : ZMod M)
    have hd : d ≠ 0 := fun he ↦ hnone ⟨p, hp, q, hq, r, hr, (sub_eq_zero.mp he).symm⟩
    simpa only [d, mul_comm, if_neg hd, Nat.cast_zero] using
      AddChar.sum_mulShift d (ZMod.isPrimitive_stdAddChar M)
  have hreorder : (∑ k : ZMod M, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ B,
      stdAddChar ((T - ((p + q + r : ℕ) : ZMod M)) * k)) =
        ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ B, ∑ k : ZMod M,
          stdAddChar ((T - ((p + q + r : ℕ) : ZMod M)) * k) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.sum_comm]
  simp only [expand_integrand, hreorder, hzero] at h
  norm_num at h

private theorem sum_eq_of_cast {p q r T M : ℕ} (hm : 2 * T < M)
    (hp : p ≤ T) (hq : q ≤ T) (hr : r ≤ T)
    (h : (p : ZMod M) + q + r = T) : p + q + r = T := by
  have hmod : (p + q + r) % M = T % M :=
    (ZMod.natCast_eq_natCast_iff' (p + q + r) T M).mp (by push_cast; exact h)
  have hT : T < M := by omega
  rw [Nat.mod_eq_of_lt hT] at hmod
  by_cases hsum : p + q + r < M
  · rwa [Nat.mod_eq_of_lt hsum] at hmod
  · have hrebuild := Nat.mod_add_div (p + q + r) M
    rw [hmod] at hrebuild
    have hdiv : 1 ≤ (p + q + r) / M := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
    have hbound := Nat.mul_le_mul_left M hdiv
    omega

/-- Exact bounded verification; the cutoff agrees with the independent
integer convolution scan. -/
def H1 : Prop := ∀ n : ℕ, 6 < n → n ≤ 4194304 →
  ∃ p q r : ℕ, p ≤ q ∧ InA230217 p ∧ InA230217 q ∧ InA230217 r ∧
    (p + q + 9).Prime ∧ p + q + r = 2 * n + 1

/-- Main contribution from rational approximants of denominator at most
the square of the binary logarithm. -/
def H2 : Prop := ∀ n : ℕ, 4194304 < n →
  let T := 2 * n + 1
  let M := 2 ^ (Nat.log 2 (2 * T) + 1)
  let Q := (Nat.log 2 T) ^ 2
  let A := (Finset.range (T + 1)).filter (fun p => p.Prime ∧ (p + 6).Prime ∧ (3 * p + 8).Prime)
  let B := A.filter (fun r => (T + 9 - r).Prime)
  let C := (Finset.univ : Finset (ZMod M)).filter (fun (k : ZMod M) =>
    0 < ((Finset.Icc 1 Q).filter fun (q : ℕ) =>
      0 < ((Finset.range (q + 1)).filter fun (b : ℕ) =>
        Int.natAbs ((q : ℤ) * k.val - (b : ℤ) * M) ≤ 4 * Q).card).card)
  let F := fun k : ZMod M =>
    ZMod.stdAddChar ((T : ZMod M) * k) *
      (∑ p ∈ A, ZMod.stdAddChar (-((p : ZMod M) * k))) ^ 2 *
      (∑ r ∈ B, ZMod.stdAddChar (-((r : ZMod M) * k)))
  0 < (∑ k ∈ C, F k).re

/-- Signed lower bound on the remaining frequencies, relative to the
main contribution. -/
def H3 : Prop := ∀ n : ℕ, 4194304 < n →
  let T := 2 * n + 1
  let M := 2 ^ (Nat.log 2 (2 * T) + 1)
  let Q := (Nat.log 2 T) ^ 2
  let A := (Finset.range (T + 1)).filter (fun p => p.Prime ∧ (p + 6).Prime ∧ (3 * p + 8).Prime)
  let B := A.filter (fun r => (T + 9 - r).Prime)
  let C := (Finset.univ : Finset (ZMod M)).filter (fun (k : ZMod M) =>
    0 < ((Finset.Icc 1 Q).filter fun (q : ℕ) =>
      0 < ((Finset.range (q + 1)).filter fun (b : ℕ) =>
        Int.natAbs ((q : ℤ) * k.val - (b : ℤ) * M) ≤ 4 * Q).card).card)
  let F := fun k : ZMod M =>
    ZMod.stdAddChar ((T : ZMod M) * k) *
      (∑ p ∈ A, ZMod.stdAddChar (-((p : ZMod M) * k))) ^ 2 *
      (∑ r ∈ B, ZMod.stdAddChar (-((r : ZMod M) * k)))
  0 ≤ (∑ k ∈ C, F k).re / 2 + (∑ k ∈ (Finset.univ \ C), F k).re

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a230219.main := by
  intro h1 h2 h3 n hn
  by_cases hsmall : n ≤ 4194304
  · exact h1 n hn hsmall
  let T := 2 * n + 1
  let M := 2 ^ (Nat.log 2 (2 * T) + 1)
  let Q := (Nat.log 2 T) ^ 2
  let A := (Finset.range (T + 1)).filter (fun p => p.Prime ∧ (p + 6).Prime ∧ (3 * p + 8).Prime)
  let B := A.filter (fun r => (T + 9 - r).Prime)
  let C := (Finset.univ : Finset (ZMod M)).filter (fun (k : ZMod M) =>
    0 < ((Finset.Icc 1 Q).filter fun (q : ℕ) =>
      0 < ((Finset.range (q + 1)).filter fun (b : ℕ) =>
        Int.natAbs ((q : ℤ) * k.val - (b : ℤ) * M) ≤ 4 * Q).card).card)
  let F := fun k : ZMod M =>
    ZMod.stdAddChar ((T : ZMod M) * k) *
      (∑ p ∈ A, ZMod.stdAddChar (-((p : ZMod M) * k))) ^ 2 *
      (∑ r ∈ B, ZMod.stdAddChar (-((r : ZMod M) * k)))
  have hm : 0 < (∑ k ∈ C, F k).re := h2 n (by omega)
  have hMinor : 0 ≤ (∑ k ∈ C, F k).re / 2 + (∑ k ∈ (Finset.univ \ C), F k).re := h3 n (by omega)
  have hpos : 0 < (∑ k, F k).re := by
    rw [← Finset.sum_sdiff (Finset.subset_univ C), Complex.add_re]
    linarith
  obtain ⟨p, hp, q, hq, r, hr, hsum⟩ := exists_congruent_triple_of_fourier_pos A B (T : ZMod M) hpos
  have hmBound : 2 * T < M := Nat.lt_pow_succ_log_self (by decide) (2 * T)
  obtain ⟨hpT, hpPrime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqT, hqPrime⟩ := Finset.mem_filter.mp hq
  obtain ⟨hrA, hrPrime⟩ := Finset.mem_filter.mp hr
  obtain ⟨hrT, hrTuple⟩ := Finset.mem_filter.mp hrA
  have hsum' : p + q + r = T := sum_eq_of_cast hmBound
    (Nat.le_of_lt_succ (Finset.mem_range.mp hpT)) (Nat.le_of_lt_succ (Finset.mem_range.mp hqT))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hrT)) (by simpa only [Nat.cast_add] using hsum)
  have hab : (p + q + 9).Prime := by
    convert hrPrime using 1
    omega
  by_cases hle : p ≤ q
  · exact ⟨p, q, r, hle, hpPrime, hqPrime, hrTuple, hab, hsum'⟩
  · exact ⟨q, p, r, by omega, hqPrime, hpPrime, hrTuple,
      by simpa only [add_comm q p] using hab, by simpa only [add_comm q p] using hsum'⟩

end OMA.R_oeis_a230219_R2
