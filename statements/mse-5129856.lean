import Mathlib

/-!
# Exact collision count for a one-column random Toeplitz matrix

Source: https://math.stackexchange.com/questions/5129856
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question chooses all Toeplitz diagonals and both input vectors uniformly
from bits. In the one-column case there is one independent bit per row and
one bit in each input. Among the 2^(h+2) equally likely choices, we count the
ones giving the same product over the integers. This is an exact finite case
of the collision problem.
-/

namespace OMA.S_mse_5129856

abbrev Config (h : ℕ) := (Fin h → Bool) × Bool × Bool

def bit (b : Bool) : ℤ := if b then 1 else 0

def collides {h : ℕ} (c : Config h) : Prop :=
  ∀ i : Fin h, bit (c.1 i) * bit c.2.1 = bit (c.1 i) * bit c.2.2

instance {h : ℕ} : DecidablePred (@collides h) :=
  fun c => inferInstanceAs (Decidable (∀ i : Fin h,
    bit (c.1 i) * bit c.2.1 = bit (c.1 i) * bit c.2.2))

def count (h : ℕ) : ℕ := ((Finset.univ : Finset (Config h)).filter collides).card

theorem main : ∀ h : ℕ, count h = 2^h * 2 + 2 := by
  sorry

end OMA.S_mse_5129856