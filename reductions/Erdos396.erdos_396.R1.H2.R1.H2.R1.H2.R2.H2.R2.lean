import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Single-Prime Quadratic-Window Reduction (`R2`) for `Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2`

We eliminate the second prime variable `r` in favor of a single prime divisor `p ∣ N`
satisfying a quadratic window `(2c - 1) * N ≤ 2c * p ^ 2` and `(2c + 1) * p ^ 2 ≤ 2c * N`
with `N / p` prime (`c = i + 1`), combined with the divisibility invariant that every prime
`q ≤ 17` divides `(2431 * 18!) / (i + 1)`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2

open Finset

/-- Coefficient divisibility invariant: for every `i < 18`, the coefficient
`(2431 * 18!) / (i + 1)` is at least `19` and divisible by every prime `q ≤ 17`. -/
def H1 : Prop :=
  ∀ i : ℕ, i < 18 →
    19 ≤ (2431 * Nat.factorial 18) / (i + 1) ∧
    ∀ q : ℕ, q.Prime → q ≤ 17 → q ∣ (2431 * Nat.factorial 18) / (i + 1)

/-- Quadratic-window sector equivalence: a prime divisor `p ∣ N` with `N / p` prime
inside the quadratic window `(2c - 1) * N ≤ 2c * p ^ 2` and `(2c + 1) * p ^ 2 ≤ 2c * N`
yields a balanced prime pair `(p, N / p)` satisfying all four sector inequalities. -/
def H2 : Prop :=
  ∀ c N p : ℕ, 0 < c → p.Prime → (N / p).Prime → p ∣ N →
    (2 * c - 1) * N ≤ 2 * c * p ^ 2 →
    (2 * c + 1) * p ^ 2 ≤ 2 * c * N →
    let r := N / p
    p * r = N ∧ p < r ∧ c * (r - p) < p ∧ p ≤ 2 * (c * (r - p)) ∧ 2 * (c * (r - p)) ≤ r

/-- Open core: simultaneous quadratic-window prime divisors for the 18 linear forms. -/
def H3 : Prop :=
  ∃ t : ℕ, ∀ i ∈ range 18,
    let N := (2431 * Nat.factorial 18) / (i + 1) * (t + 1) - 1
    ∃ p : ℕ, p.Prime ∧ (N / p).Prime ∧ p ∣ N ∧
      (2 * (i + 1) - 1) * N ≤ 2 * (i + 1) * p ^ 2 ∧
      (2 * (i + 1) + 1) * p ^ 2 ≤ 2 * (i + 1) * N

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3
  obtain ⟨t, ht⟩ := h3
  refine ⟨t, fun i hi => ?_⟩
  have hi18 : i < 18 := mem_range.mp hi
  obtain ⟨hge19, hq_dvd⟩ := h1 i hi18
  obtain ⟨p, hp, hr, hpdvd, hlo, hhi⟩ := ht i hi
  set A := (2431 * Nat.factorial 18) / (i + 1)
  set N := A * (t + 1) - 1
  have hAt_pos : 1 ≤ A * (t + 1) := by nlinarith
  have hip : i < p := by
    by_contra hle
    have hp17 : p ≤ 17 := by omega
    have hA : p ∣ A := hq_dvd p hp hp17
    have hAt : p ∣ A * (t + 1) := dvd_mul_of_dvd_left hA (t + 1)
    have h1d : p ∣ 1 := by
      have hsub := Nat.dvd_sub hAt hpdvd
      rwa [Nat.sub_sub_self hAt_pos] at hsub
    exact hp.not_dvd_one h1d
  have hsec := h2 (i + 1) N p (Nat.succ_pos i) hp hr hpdvd hlo hhi
  exact ⟨p, N / p, hp, hr, hip, hsec.2, hsec.1.symm⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2
