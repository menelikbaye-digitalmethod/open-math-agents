import OMAReductions.R_oeis_a212320_R1
import Mathlib

open OMA.S_oeis_a212320

/-- For a prime `p ≥ 7` congruent to `3` modulo `4`, the midpoint factorial has the same
residue as one of the last two factorials below `p`. -/
theorem OMA.solution : OMA.R_oeis_a212320_R1.H1 := by
  intro n hn hmod hinj
  let p := pr n
  change p % 4 = 3 at hmod
  have hp : p.Prime := Nat.prime_nth_prime _
  let : Fact p.Prime := ⟨hp⟩
  have hp7 : 7 ≤ p := by
    change 7 ≤ Nat.nth Nat.Prime (n - 1)
    rw [← Nat.nth_prime_three_eq_seven]
    exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  let m := (p - 1) / 2
  have hm : p - 1 - m = m := by dsimp [m]; omega
  have hmle : m ≤ p - 1 := by dsimp [m]; omega
  have hmOdd : Odd m := by rw [Nat.odd_iff]; dsimp [m]; omega
  have hWilson : ((p - 1).factorial : ZMod p) = -1 := ZMod.wilsons_lemma p
  -- The upper half of the Wilson product is the product of the negatives of the lower half.
  have hprod : (m.factorial : ZMod p) * ((p - 1).descFactorial m : ZMod p) =
      ((p - 1).factorial : ZMod p) := by
    rw [← Nat.cast_mul, ← Nat.factorial_mul_descFactorial hmle, hm]
  have hsq : (m.factorial : ZMod p) * (m.factorial : ZMod p) = 1 := by
    rw [ZMod.cast_descFactorial (show m ≤ p by omega), hmOdd.neg_one_pow,
      neg_one_mul, mul_neg, hWilson] at hprod
    exact neg_injective hprod
  have hmMem : m ∈ Set.Ioo 1 p := by
    constructor <;> dsimp [m] <;> omega
  have collision (k : ℕ) (hmk : m < k) (hkp : k < p)
      (heq : (m.factorial : ZMod p) = (k.factorial : ZMod p)) : False := by
    exact hmk.ne (hinj hmMem ⟨hmMem.1.trans hmk, hkp⟩
      ((ZMod.natCast_eq_natCast_iff' _ _ _).mp heq))
  rcases mul_self_eq_one_iff.mp hsq with h | h
  · have hlast : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one, zero_sub]
    have hstep : p - 1 = (p - 2) + 1 := by omega
    have hfactorial : (p - 1).factorial = (p - 1) * (p - 2).factorial := by
      calc
        (p - 1).factorial = ((p - 2) + 1).factorial := congrArg Nat.factorial hstep
        _ = (p - 1) * (p - 2).factorial := by rw [Nat.factorial_succ, ← hstep]
    rw [hfactorial, Nat.cast_mul, hlast, neg_one_mul] at hWilson
    exact collision (p - 2) (by dsimp [m]; omega) (by omega)
      (h.trans (neg_injective hWilson).symm)
  · exact collision (p - 1) (by dsimp [m]; omega) (by omega) (h.trans hWilson.symm)
