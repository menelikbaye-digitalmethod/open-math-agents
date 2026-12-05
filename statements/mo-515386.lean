import Mathlib

/-!
# Least positive gap for hyperoperations from pentation onward

Source: https://mathoverflow.net/questions/515386.
Index zero denotes exponentiation. At each higher rank the right input
iterates the preceding operation with the same left input, starting at 1.
Thus ranks one and two denote tetration and pentation.
-/

namespace OMA.S_mo_515386

def hyper (a : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun b => a ^ b
  | r + 1 => fun b => Nat.rec 1 (fun _ x => hyper a r x) b

theorem main :
    ∀ r : ℕ, 2 ≤ r →
      ∀ a b c d : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ d →
        let x := hyper a r b
        let y := hyper c r d
        let u := hyper 2 r 3
        x ≠ y →
        u - 4 ≤ Nat.dist x y ∧
          (Nat.dist x y = u - 4 ↔ (x = 4 ∧ y = u) ∨ (x = u ∧ y = 4)) := by
  sorry

end OMA.S_mo_515386
