import OMAReductions.R_oeis_a352057_R1_H1_R1

/-!
Remove the trailing decimal zeroes from a candidate. If the remaining
core has at most seven digits, the number of trailing zeroes is unrestricted
in the first step. In the second step the modulus 5^(k+1) restricts the
possible shifts of each larger core.
-/

namespace OMA.R_oeis_a352057_R1_H1_R1_H3_R1

open OMA.S_oeis_a352057

/-- All decimal shifts of cores of at most seven digits. -/
def H1 : Prop := ∀ k u : ℕ, u < 10^7 → u % 10 = 3 → NonzeroDigitsAre u 3 →
    1000 ≤ 10^k * u → ∀ y : ℕ, y^2 ≠ 320 * (10^k * u) + 1

/-- Larger cores, restricted to shifts compatible with the 5-adic gap. -/
def H2 : Prop := ∀ k u : ℕ, 10^7 ≤ u → u % 10 = 3 → NonzeroDigitsAre u 3 →
    (5^(k+1)-1)^2 ≤ 320 * (10^k * u) + 1 →
    ∀ y : ℕ, y^2 ≠ 320 * (10^k * u) + 1

theorem strip_zeroes (v : ℕ) (hv : 0 < v) (hd : NonzeroDigitsAre v 3) :
    ∃ k u : ℕ, v = 10^k * u ∧ u % 10 = 3 ∧ NonzeroDigitsAre u 3 := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    obtain ⟨⟨b, hb⟩, hnext⟩ := OMA.R_oeis_a352057_R1.peel hd
    by_cases hz : v % 10 = 0
    · obtain ⟨k, u, he, hu, hdu⟩ :=
        ih (v/10) (Nat.div_lt_self hv (by decide)) (by omega) hnext
      refine ⟨k+1, u, ?_, hu, hdu⟩
      rw [pow_succ, Nat.mul_right_comm, ← he]
      omega
    · exact ⟨0, v, by simp, by have := b.isLt; omega, hd⟩

/-- The neighboring even numbers y-1 and y+1 cannot both be divisible by 5. -/
theorem five_gap {k u y : ℕ} (hu : 0 < u)
    (hy : y^2 = 320 * (10^k*u)+1) :
    (5^(k+1)-1)^2 ≤ 320 * (10^k*u)+1 := by
  have hv : 0 < 10^k*u := Nat.mul_pos (by positivity) hu
  have hy1 : 1 < y := by
    by_contra! h
    have h2 := Nat.pow_le_pow_left h 2
    omega
  have hcancel := Nat.sub_add_cancel (show 1 ≤ y by omega)
  have hprod : (y-1)*(y+1) = 320*(10^k*u) := by
    nlinarith only [hy, congrArg (fun t : ℕ => t*(y+1)) hcancel]
  have hd : 5^(k+1) ∣ (y-1)*(y+1) := by
    rw [hprod]
    refine ⟨64*2^k*u, ?_⟩
    rw [show (10:ℕ) = 2*5 by decide, mul_pow, pow_succ]
    ring
  have hp : Prime (5:ℕ) := Nat.prime_iff.mp (by decide)
  have bound : 5^(k+1) ≤ y+1 := by
    by_cases h : 5 ∣ y+1
    · have h' : ¬ 5 ∣ y-1 := by omega
      exact Nat.le_of_dvd (by omega) (hp.pow_dvd_of_dvd_mul_left _ h' hd)
    · exact le_trans (Nat.le_of_dvd (by omega : 0 < y-1)
        (hp.pow_dvd_of_dvd_mul_right _ h hd)) (by omega)
  rw [← hy]
  exact Nat.pow_le_pow_left (by omega) 2

theorem main : H1 → H2 → OMA.R_oeis_a352057_R1_H1_R1.H3 := by
  intro small large v hv hd y hy
  obtain ⟨k, u, rfl, hu, hdu⟩ := strip_zeroes v (by omega) hd
  by_cases h : u < 10^7
  · exact small k u h hu hdu hv y hy
  · exact large k u (by omega) hu hdu (five_gap (by omega) hy) y hy

end OMA.R_oeis_a352057_R1_H1_R1_H3_R1
