import Mathlib

/-!
Source: https://mathoverflow.net/questions/313079

Count positive integers at most N that are divisible by every decimal suffix.
A suffix with leading zeros has its usual numerical value. For a bound below
10^(k+1), group the integers by their last k digits r. For each r, compute
one least common multiple of its suffixes and test the ten possible leading
digits against that modulus.
-/

namespace OMA.S_mo_313079

def SuffixDivisible (x : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → x % (10 ^ j) ∣ x

noncomputable def count (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter SuffixDivisible).card

def suffixLCM (k r : ℕ) : ℕ :=
  (Finset.Icc 1 k).lcm fun j => r % (10 ^ j)

theorem main :
    ∀ N k : ℕ, N < 10 ^ (k + 1) →
      count N =
        ∑ r ∈ Finset.range (10 ^ k),
          ((Finset.range 10).filter fun a =>
            0 < a * 10 ^ k + r ∧ a * 10 ^ k + r ≤ N ∧
              suffixLCM k r ∣ a * 10 ^ k + r).card := by sorry

end OMA.S_mo_313079
