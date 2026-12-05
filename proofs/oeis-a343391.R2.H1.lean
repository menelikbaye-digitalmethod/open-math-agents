import OMAReductions.R_oeis_a343391_R2
import Mathlib

/-!
A finite certificate for the odd branch of OEIS A343391. An integer bitset records
sums of a positive square, a term `b * (b + 1)`, and a quartic shift. Adding the
exceptional positions fills every bit below one million.
-/

namespace OMA.OddQuarticCertificate

/-- The union of the first `count` translates of the positions in `mask`. -/
private def unionShifts (mask : ℕ) (shift : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (mask <<< shift k) ||| unionShifts mask shift k

private theorem unionShifts_sound {mask count n : ℕ} {shift : ℕ → ℕ}
    (h : (unionShifts mask shift count).testBit n = true) :
    ∃ i j : ℕ, n = shift i + j ∧ mask.testBit j = true := by
  induction count with
  | zero => simp [unionShifts] at h
  | succ k ih =>
    simp only [unionShifts, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hle, hbit⟩ | hprev
    · exact ⟨k, n - shift k, by omega, hbit⟩
    · exact ih hprev

private def squareMask : ℕ := unionShifts 1 (fun i => (i + 1)^2) 1000

private def residualMask : ℕ := unionShifts squareMask (fun b => b * (b + 1)) 1000

private def quarticMask : ℕ := unionShifts residualMask (fun i => (i + 1)^4 / 6) 49

private def exceptionMask : ℕ :=
  2^0 ||| 2^2 ||| 2^32 ||| 2^54 ||| 2^145 ||| 2^670 ||| 2^2142 ||| 2^2700

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverage : (quarticMask ||| exceptionMask) % 2^1000000 = 2^1000000 - 1 := by
  decide +kernel

private theorem covered {n : ℕ} (hpos : 0 < n) (hlt : n < 1000000)
    (hex : n ∉ ({2,32,54,145,670,2142,2700} : Finset ℕ)) :
    quarticMask.testBit n = true := by
  have hclear : exceptionMask.testBit n = false := by
    apply Bool.eq_false_iff.mpr
    intro hset
    simp only [exceptionMask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at hset
    simp only [Finset.mem_insert, Finset.mem_singleton] at hex
    omega
  have hbit := congrArg (fun m : ℕ => m.testBit n) coverage
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    decide_eq_true hlt, hclear, Bool.or_false, Bool.true_and] using hbit

end OMA.OddQuarticCertificate

open OMA.OddQuarticCertificate in
theorem OMA.solution : OMA.R_oeis_a343391_R2.H1 := by
  intro n hn hlt hex
  have hquartic := covered hn hlt hex
  unfold quarticMask at hquartic
  obtain ⟨z, t, hnt, ht⟩ := unionShifts_sound hquartic
  unfold residualMask at ht
  obtain ⟨b, s, hts, hs⟩ := unionShifts_sound ht
  unfold squareMask at hs
  obtain ⟨x, r, hsr, hr⟩ := unionShifts_sound hs
  have hr0 : r = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hr
  have hsum : t = (x + 1)^2 + b * (b + 1) := by omega
  have hpos : 0 < (x + 1)^2 := by positivity
  have hdiff : n - (z + 1)^4 / 6 = t := by omega
  refine ⟨z + 1, by omega, by omega, 2 * (x + 1), 2 * b + 1, by omega, by omega, ?_⟩
  rw [hdiff, hsum]
  ring
