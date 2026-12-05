import Mathlib

/-! Anton, MathOverflow 264161 (9 March 2017), https://mathoverflow.net/q/264161.
For the alternative ratio-avoidance formulation (+), give a packing bound in terms
of the modulus and cutoff (valid for every coprime base), and the proposed uniform
o(n) bound at the specified cutoff. This is not the stronger polylogarithmic bound.
-/
namespace OMA.S_mo_264161

def Avoids (n t : ℕ) (B : Finset (ZMod n)ˣ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ r : ℕ, 2 ≤ r → r ≤ t →
    (a : ZMod n) ≠ (r : ZMod n) * (b : ZMod n)

theorem main :
    (∀ n t : ℕ, 13 ≤ n → 1 ≤ t → t ≤ n / 2 → ∀ B : Finset (ZMod n)ˣ,
      Avoids n t B → ∀ q L : ℕ, 2 ≤ q → q.Coprime n → q ^ L ≤ t →
        (L + 1) * B.card ≤ n.totient) ∧
    (∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 13 ≤ n → ∀ B : Finset (ZMod n)ˣ,
      1 ≤ n.totient / 2 - 2 → Avoids n (n.totient / 2 - 2) B → K * B.card ≤ n) := by sorry

end OMA.S_mo_264161
