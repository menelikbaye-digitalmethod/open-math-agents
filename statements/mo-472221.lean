import Mathlib

/-! # Divisibility of Gromov-Witten invariants
https://mathoverflow.net/questions/472221

We use the degree-zero three-point axiom: the value on three insertions
is evaluation of their cup product on the fundamental class. In particular,
the integral point insertion and two units have value one. The abstract
invariant family permits arbitrary other curve classes and markings.
-/
namespace OMA.S_mo_472221

theorem main : ¬ ∃ (A : Type) (_ : Ring A) (B : Type) (zeroClass : B)
    (integrate : A → ℤ) (point : A) (gw : (k : ℕ) → B → (Fin k → A) → ℤ)
    (p : ℕ), Nat.Prime p ∧ integrate point = 1 ∧
    (∀ a b c : A, gw 3 zeroClass ![a,b,c] = integrate (a * b * c)) ∧
    (∀ k β ins, (p : ℤ) ∣ gw k β ins) := by sorry

end OMA.S_mo_472221
