import Mathlib

/-!
# Largest subset with no balanced signing

Source: https://oeis.org/A399793
Conjecture: Yifan Xie

Only the values of the signing on the chosen subset matter. The two
branches are the lower bounds in the source, conjectured to be exact.
-/

namespace OMA.S_oeis_a399793

def Bad (s : Finset ℕ) : Prop :=
  ¬ ∃ f : ℕ → ℤ, (∀ x ∈ s, f x = -1 ∨ f x = 1) ∧
    |s.sum (fun x => (x : ℤ) * f x)| ≤ 1

theorem main : ∀ n : ℕ, 13 ≤ n →
    IsGreatest {k : ℕ | ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 n ∧ Bad s ∧ s.card = k}
      (if n % 8 ∈ ({2, 3, 4, 5} : Finset ℕ) then n / 2 else n / 2 - 1) := by
  sorry

end OMA.S_oeis_a399793
