import OMAReductions.R_oeis_a056921_R1
import Mathlib

/-!
# Reduction of step H2 of R1 for OEIS A056921: odd composites with a small odd divisor are settled

Target: for `n ≥ 2`, `n ∣ a (n - 1)` iff `n = 5`.

R1 (merged) proved the even case and left `H1` (odd primes) and `H2` (odd composites).
This reduction proves, for every odd `m` with `3 ≤ m ≤ 999`, `m ≠ 5`, and every odd multiple
`n` of `m`, that `m ∤ a (n - 1)`; hence no such `n` divides `a (n - 1)`.

The input is R1's antiperiod `a (k + 4 m) ≡ -a k (mod m)` for odd `m`.  If `m ∣ n` and `n` is
odd, then `n = m * t` with `t` odd, and `n - 1` is congruent modulo `4 m` to one of
`m - 1` and `3 m - 1`.  The kernel checks the 499 cases `m ∈ {3, 5, …, 999}` that
`m ∤ a (m - 1)` and `m ∤ a (3 m - 1)` (only `m = 5` fails, since `a 4 = 5`).

This file reduces `OMA.R_oeis_a056921_R1.H2` (no odd composite divides `a (n - 1)`) to two
remaining cases: `5 ∣ n` and `¬ 5 ∣ n`, both with the extra condition that `n` has no odd
divisor in `[3, 999]` other than 5.
-/

open Matrix OMA.S_oeis_a056921

namespace OMA.R_oeis_a056921_R1_H2_R1

/-- The remaining composite case with `5 ∣ n`: no odd divisor in `[3, 999]` other than 5. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 1 < n → ¬ n.Prime → 5 ∣ n →
    (∀ m : ℕ, Odd m → 3 ≤ m → m ≤ 999 → m ≠ 5 → ¬ m ∣ n) → ¬ n ∣ a (n - 1)

/-- The remaining composite case with `¬ 5 ∣ n`: no odd divisor in `[3, 999]` other than 5. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 1 < n → ¬ n.Prime → ¬ 5 ∣ n →
    (∀ m : ℕ, Odd m → 3 ≤ m → m ≤ 999 → m ≠ 5 → ¬ m ∣ n) → ¬ n ∣ a (n - 1)

/-- Iterated antiperiod: `a (k + 4 m s) ≡ (-1)^s a k (mod m)` for odd `m`. -/
lemma shift (m s k : ℕ) (hm : Odd m) :
    (a (k + 4 * m * s) : ZMod m) = (-1 : ZMod m) ^ s * (a k : ZMod m) := by
  obtain ⟨f, hf0, hf1, hf2⟩ := OMA.R_oeis_a056921_R1.exists_f
  obtain ⟨D, hD0, hDs⟩ := OMA.R_oeis_a056921_R1.exists_D (ZMod m)
  induction s generalizing k with
  | zero => rw [Nat.mul_zero, Nat.add_zero, pow_zero, one_mul]
  | succ s ih =>
      have hidx : k + 4 * m * (s + 1) = (k + 4 * m * s) + 4 * m := by ring
      rw [hidx, OMA.R_oeis_a056921_R1.a_antiperiod f hf0 hf1 hf2 D hD0 hDs hm (k + 4 * m * s),
        ih, pow_succ]
      ring

/-- A vanishing shifted value forces the unshifted value to vanish modulo an odd `m`. -/
lemma cast_zero (m s k : ℕ) (hm : Odd m)
    (h : (a (k + 4 * m * s) : ZMod m) = 0) : (a k : ZMod m) = 0 := by
  have hs := shift m s k hm
  rw [hs] at h
  rcases Nat.even_or_odd s with hse | hso
  · rw [hse.neg_one_pow, one_mul] at h; exact h
  · rw [hso.neg_one_pow] at h; simpa using h

-- Kernel check of the two base congruences for every odd `m ∈ [3, 999]`, `m ≠ 5`.
set_option maxRecDepth 6000 in
lemma tbl : ∀ m ∈ Finset.Icc 3 999, Odd m → m ≠ 5 →
    ¬ m ∣ a (m - 1) ∧ ¬ m ∣ a (3 * m - 1) := by
  decide

/-- No odd multiple of a checked `m` is divisible by `m`. -/
lemma key (m : ℕ) (hm : Odd m) (h3 : 3 ≤ m) (h999 : m ≤ 999) (hm5 : m ≠ 5)
    {n : ℕ} (hn : Odd n) (hmn : m ∣ n) : ¬ m ∣ a (n - 1) := by
  have htbl := tbl m (Finset.mem_Icc.mpr ⟨h3, h999⟩) hm hm5
  intro hdvd
  obtain ⟨t, rfl⟩ := hmn
  have ht : Odd t := by
    rw [Nat.odd_iff]
    have h2 : (m * t) % 2 = 1 := Nat.odd_iff.mp hn
    have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
    have h := Nat.mul_mod m t 2
    rw [hm2, one_mul, Nat.mod_mod_of_dvd t (by norm_num : 2 ∣ 2)] at h
    omega
  obtain ⟨u, rfl⟩ := ht
  rcases Nat.even_or_odd u with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hidx : m * (2 * (r + r) + 1) - 1 = (m - 1) + 4 * m * r := by
      have h : m * (2 * (r + r) + 1) = 4 * m * r + m := by ring_nf
      omega
    have hz : (a ((m - 1) + 4 * m * r) : ZMod m) = 0 := by
      rw [← hidx]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    exact htbl.1 ((ZMod.natCast_eq_zero_iff _ _).mp (cast_zero m r (m - 1) hm hz))
  · have hidx : m * (2 * (2 * r + 1) + 1) - 1 = (3 * m - 1) + 4 * m * r := by
      have h : m * (2 * (2 * r + 1) + 1) = 4 * m * r + 3 * m := by ring_nf
      omega
    have hz : (a ((3 * m - 1) + 4 * m * r) : ZMod m) = 0 := by
      rw [← hidx]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    exact htbl.2 ((ZMod.natCast_eq_zero_iff _ _).mp (cast_zero m r (3 * m - 1) hm hz))

theorem main : H1 → H2 → OMA.R_oeis_a056921_R1.H2 := by
  intro h1 h2 n ho hn1 hp hdvd
  by_cases hex : ∃ m : ℕ, Odd m ∧ 3 ≤ m ∧ m ≤ 999 ∧ m ≠ 5 ∧ m ∣ n
  · obtain ⟨m, hmo, h3, h999, hm5, hmn⟩ := hex
    exact (key m hmo h3 h999 hm5 ho hmn) (hmn.trans hdvd)
  · have hside : ∀ m : ℕ, Odd m → 3 ≤ m → m ≤ 999 → m ≠ 5 → ¬ m ∣ n :=
      fun m hmo h3 h999 hm5 hmn => hex ⟨m, hmo, h3, h999, hm5, hmn⟩
    by_cases h5 : 5 ∣ n
    · exact h1 n ho hn1 hp h5 hside hdvd
    · exact h2 n ho hn1 hp h5 hside hdvd

end OMA.R_oeis_a056921_R1_H2_R1
