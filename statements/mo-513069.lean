import Mathlib

/-!
# The proposed scaling criterion for three-cycles of ab modulo a+b

Source: https://mathoverflow.net/questions/513069
Credit: @marcusbuffett

This formalizes the source's separately stated three-cycle assertion. It says that each
primitive triple satisfying the strict triangle inequalities yields a family of closed
three-step orbits with scaling factors in a specified residue class. The three closing
equations also allow orbits of smaller period, so failure of these equations rules out
a three-cycle in either sense.
-/

namespace OMA.S_mo_513069

def advance (a b : ℕ) : ℕ := (a * b) % (a + b)

def closesInThree (a b c : ℕ) : Prop :=
  advance a b = c ∧ advance b c = a ∧ advance c a = b

def scaleModulus (a b c : ℕ) : ℕ := Nat.lcm (a + b) (Nat.lcm (b + c) (a + c))

theorem main : ∀ a b c : ℕ, a.gcd (b.gcd c) = 1 →
    a < b + c → b < a + c → c < a + b →
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧ s₀ ≤ scaleModulus a b c ∧
      ∀ s : ℕ, 0 < s → Nat.ModEq (scaleModulus a b c) s s₀ →
        closesInThree (s * a) (s * b) (s * c) := by
  sorry

end OMA.S_mo_513069
