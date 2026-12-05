import OMAReductions.R_Erdos396_erdos_396_R8_H2_R3
import Mathlib

/-!
# Erdős 396, step `R8.H2.R3.H1`: base-`p` digit-carry lower bound

Kummer's theorem in the shape Mathlib already carries (`Nat.factorization_choose`,
Mathlib/Data/Nat/Choose/Factorization.lean) counts the exponent of `p` in the central binomial
coefficient `Nat.centralBinom n = (2 * n).choose n` as the number of indices `i ∈ Ico 1 b`
(`b > log p (2 * n)`) at which `p ^ i ≤ 2 * (n % p ^ i)`.

The step's index set is the set of base-`p` digits of `n`,
`d r = (n / p ^ r) % p`, over `range (Nat.log p n + 1)`, restricted to those digits with
`p ≤ 2 * d r` (i.e. `d r ≥ p / 2`).  The file proves that `r ↦ r + 1` injects this smaller set into
Kummer's carry set:

* `d r ≥ p / 2` forces `p ^ (r + 1) ≤ 2 * n`, so `r + 1` lies in the truncated index range;
* `n % p ^ (r + 1) = p ^ r * d r + (lower digits) ≥ p ^ r * d r`, so `d r ≥ p / 2` gives
  `p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1))`, i.e. a carry at position `r + 1`.

Hence the cardinality bound, for every prime `p` and every `n` (including `n = 0` and `p = 2`).
-/

open Finset

namespace Erdos396DigitCarry

/-- Kummer's carry count for the central binomial coefficient, in the exact normal form used below:
`(Nat.centralBinom n).factorization p` is the number of carry positions `i ∈ Ico 1 (log p (2n) + 1)`
with `p ^ i ≤ 2 * (n % p ^ i)`. -/
theorem kummer_centralBinom (p n : ℕ) (hp : p.Prime) :
    (Nat.centralBinom n).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card := by
  rw [Nat.centralBinom_eq_two_mul_choose,
    Nat.factorization_choose hp (show n ≤ 2 * n by omega) (Nat.lt_succ_self _)]
  rw [show 2 * n - n = n by omega]
  congr 1
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩

/-- The `r`-th base-`p` digit of `n` is `(n % p ^ (r + 1)) / p ^ r`. -/
theorem digit_eq (n p r : ℕ) : (n % p ^ (r + 1)) / p ^ r = (n / p ^ r) % p := by
  rw [show p ^ (r + 1) = p ^ r * p from pow_succ p r, Nat.mod_mul_right_div_self]

/-- A base-`p` digit with `d r ≥ p / 2` forces the truncated lower part `n % p ^ (r + 1)` to be at
least half of `p ^ (r + 1)`, i.e. a carry out of position `r` in `n + n`. -/
theorem carry_of_half_digit (n p r : ℕ) (h : p ≤ 2 * ((n / p ^ r) % p)) :
    p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
  have h1 : p ^ r * ((n / p ^ r) % p) ≤ n % p ^ (r + 1) := by
    calc p ^ r * ((n / p ^ r) % p) = p ^ r * ((n % p ^ (r + 1)) / p ^ r) := by
          rw [digit_eq]
      _ = (n % p ^ (r + 1)) / p ^ r * p ^ r := by ring
      _ ≤ n % p ^ (r + 1) := Nat.div_mul_le_self _ _
  calc p ^ (r + 1) = p ^ r * p := pow_succ ..
    _ ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ h
    _ = 2 * (p ^ r * ((n / p ^ r) % p)) := by ring
    _ ≤ 2 * (n % p ^ (r + 1)) := Nat.mul_le_mul_left _ h1

/-- A digit with `d r ≥ p / 2 > 0` forces `p ^ (r + 1) ≤ 2 * n`, so the carry index `r + 1` is below
`log p (2 * n) + 1`. -/
theorem carry_index_le_log (n p r : ℕ) (h : p ≤ 2 * ((n / p ^ r) % p)) :
    p ^ (r + 1) ≤ 2 * n := by
  have hle : (n / p ^ r) % p ≤ n / p ^ r := Nat.mod_le _ _
  have h1 : p ^ r * ((n / p ^ r) % p) ≤ n := by
    refine (Nat.mul_le_mul_left _ hle).trans ?_
    calc p ^ r * (n / p ^ r) = n / p ^ r * p ^ r := by ring
      _ ≤ n := Nat.div_mul_le_self n (p ^ r)
  calc p ^ (r + 1) = p ^ r * p := pow_succ ..
    _ ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ h
    _ = 2 * (p ^ r * ((n / p ^ r) % p)) := by ring
    _ ≤ 2 * n := Nat.mul_le_mul_left _ h1

/-- The step: the digit-carry set injects into Kummer's carry set via `r ↦ r + 1`. -/
theorem solution : OMA.R_Erdos396_erdos_396_R8_H2_R3.H1 := by
  intro p n hp
  rw [kummer_centralBinom p n hp]
  have hone : 1 < p := hp.one_lt
  set S := (Finset.range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p)) with hS
  set T := (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
    (fun i => p ^ i ≤ 2 * (n % p ^ i)) with hT
  have hmem : ∀ r ∈ S, r + 1 ∈ T := by
    intro r hr
    rw [hS] at hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨-, hcond⟩ := hr
    have hcarry := carry_of_half_digit n p r hcond
    have hlog : r + 1 ≤ Nat.log p (2 * n) :=
      Nat.le_log_of_pow_le hone (carry_index_le_log n p r hcond)
    rw [hT]
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨Nat.succ_pos r, Nat.lt_succ_iff.mpr hlog⟩, hcarry⟩
  have hinj : Set.InjOn (fun r => r + 1) (S : Set ℕ) := by
    intro a _ b _ hab
    simp only at hab
    omega
  calc S.card = (S.image (fun r => r + 1)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ T.card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_image] at hi
        obtain ⟨r, hr, rfl⟩ := hi
        exact hmem r hr

end Erdos396DigitCarry

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R8_H2_R3.H1 :=
  Erdos396DigitCarry.solution
