import Mathlib

/-!
# Repeated least primes at consecutive congruence speeds

Source: https://oeis.org/A387664. The definition of decimal congruence
speed is from https://doi.org/10.7546/nntdm.2022.28.3.441-457.
The number of agreeing last digits of adjacent power towers grows by
the constant speed once the height is large enough.
-/

namespace OMA.S_oeis_a387664

def tower (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => a ^ tower a h

def agreeingDigits (a h : ℕ) : ℕ :=
  let difference := tower a (h + 1) - tower a h
  min (difference.factorization 2) (difference.factorization 5)

def SpeedAtLeast (a n : ℕ) : Prop :=
  ∃ s h₀ : ℕ, n ≤ s ∧ ∀ h : ℕ, h₀ ≤ h →
    agreeingDigits a (h + 1) = agreeingDigits a h + s

def Eligible (n : ℕ) : Set ℕ :=
  {p | p.Prime ∧ SpeedAtLeast p n}

theorem main :
    {n : ℕ | 1 ≤ n ∧ ∃ p : ℕ, IsLeast (Eligible n) p ∧
      IsLeast (Eligible (n + 1)) p}.Infinite := by
  sorry

end OMA.S_oeis_a387664
