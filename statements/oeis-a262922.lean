import Mathlib

/-!
# OEIS A262922: Absence of quasi-periodicity in the gcd recurrence

Source: https://oeis.org/A262922

The initial value is placed at index zero, corresponding to source
index one. An eventual affine formula on each residue class is expressed
by vanishing second differences with the same positive period.
-/

namespace OMA.S_oeis_a262922

def sequence (R initial : ℕ) : ℕ → ℕ
  | 0 => initial
  | n + 1 =>
      let previous := sequence R initial n
      let d := Nat.gcd previous (n + 2)
      if d = 1 then previous + (n + 2) + R else previous / d

def IsQuasiPeriodic (a : ℕ → ℕ) : Prop :=
  ∃ T N : ℕ, 0 < T ∧
    ∀ n ≥ N, a (n + 2 * T) + a n = 2 * a (n + T)

theorem main :
    ∀ R initial : ℕ, 4 ≤ R → 0 < initial → ¬ IsQuasiPeriodic (sequence R initial) := by
  sorry

end OMA.S_oeis_a262922
