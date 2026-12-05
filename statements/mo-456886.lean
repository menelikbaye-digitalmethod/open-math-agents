import Mathlib

/-! Source: https://mathoverflow.net/questions/456886 -/

namespace OMA.S_mo_456886

open scoped BigOperators

/-- A candidate shift is compatible with every observed value if every residual is a scaled square. -/
def compatible {p n : ℕ} (C : Fin n → ZMod p) (x : Fin n → ZMod p)
    (m a : ZMod p) : Prop :=
  ∀ i, ∃ y : ZMod p, a + C i * y ^ 2 = m + C i * x i ^ 2

/-- Exhaustive consistency recovers a shifted square from independent uniform samples, with an exponential bound on false candidates. -/
theorem main : ∀ (p n : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (C : Fin n → ZMod p), ∃ recover : (Fin n → ZMod p) → ZMod p,
    ∀ m : ZMod p,
      (∀ x, (∀ a, compatible C x m a → a = m) →
        recover (fun i => m + C i * x i ^ 2) = m) ∧
      Nat.card {x : Fin n → ZMod p // ∃ a, a ≠ m ∧ compatible C x m a} ≤
        (p - 1) * ((p + 1) / 2) ^ n := by sorry

end OMA.S_mo_456886
