import Mathlib

/-!
# A parity obstruction to collision

For the two synchronous nearest-neighbor walks in the question, if the
initial displacement (a,b) has a+b odd, the walkers can never collide. Thus
in that case the collision time is infinite for every path, independently of
any probability distribution on steps. The even-parity case is not addressed.

Source: https://mathoverflow.net/questions/411878
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_411878

def step (x y : ℤ × ℤ) : Prop :=
  y = (x.1+1,x.2) ∨ y = (x.1-1,x.2) ∨
  y = (x.1,x.2+1) ∨ y = (x.1,x.2-1)

theorem main : ∀ (a b : ℤ) (A B : ℕ → ℤ × ℤ),
  (a+b) % 2 = 1 → A 0 = (0,0) → B 0 = (a,b) →
  (∀ n, step (A n) (A (n+1))) → (∀ n, step (B n) (B (n+1))) →
  ∀ n, A n ≠ B n := by sorry

end OMA.S_mo_411878