import Mathlib.Data.Nat.Digits.Defs

/-!
# OEIS A336035: Duplication of the leading digit to the left

Source: https://oeis.org/A336035

The terms are concatenated in decimal. Each leading digit after the first
term must occur again to its left, with exactly that many intervening digits.
The sequence starts at 10 and is lexicographically earliest among the
infinite sequences of distinct positive integers satisfying the rule.
-/

namespace OMA.S_oeis_a336035

/-- Digits before term n, starting at the most recent digit. -/
def history (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => Nat.digits 10 (f n) ++ history f n

def Admissible (f : ℕ → ℕ) : Prop :=
  f 0 = 10 ∧ (∀ n, 0 < f n) ∧ Function.Injective f ∧
    ∀ n, 0 < n →
      let d := (Nat.digits 10 (f n)).getLastD 0
      0 < d ∧ d < 10 ∧ (history f n)[d]? = some d

def LexLess (f g : ℕ → ℕ) : Prop :=
  ∃ n, (∀ i < n, f i = g i) ∧ f n < g n

def IsA336035 (f : ℕ → ℕ) : Prop :=
  Admissible f ∧ ∀ g, Admissible g → ¬ LexLess g f

theorem main : ∃ f, IsA336035 f ∧ ∀ x : ℕ, 0 < x → ∃ i, f i = x := by
  sorry

end OMA.S_oeis_a336035
