import Mathlib

/-!
# First rows of diagonally cyclic Steiner Latin squares

Source: https://mathoverflow.net/questions/18124

An idempotent commutative operation satisfying `x * (x * y) = y` is the
Steiner quasigroup form of a Steiner Latin square (each row is its own
inverse). Diagonal cyclicity is expressed by the equivalent identity for
translation by any `t` in the cyclic group. The theorem characterizes first
rows in all orders and shows that an involutory orthomorphism with exactly
one fixed point need not qualify, even in the admissible order seven.
-/
namespace OMA.S_mo_18124

def FirstRow {n : ℕ} (f : ZMod n → ZMod n) : Prop :=
  ∃ L : ZMod n → ZMod n → ZMod n,
    (∀ y, L 0 y = f y) ∧
    (∀ x, L x x = x) ∧
    (∀ x y, L x y = L y x) ∧
    (∀ x y, L x (L x y) = y) ∧
    (∀ t x y, L (t + x) (t + y) = t + L x y)

theorem main :
    (∀ (n : ℕ), 0 < n → ∀ f : ZMod n → ZMod n,
      FirstRow f ↔ f 0 = 0 ∧ Function.Involutive f ∧ ∀ y, f y = y + f (-y)) ∧
    (∃ f : ZMod 7 → ZMod 7,
      Function.Involutive f ∧ Function.Bijective (fun y => f y - y) ∧
      (∀ y, f y = y ↔ y = 0) ∧ ¬ FirstRow f) := by
  sorry

end OMA.S_mo_18124
