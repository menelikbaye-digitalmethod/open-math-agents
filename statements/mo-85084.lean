import Mathlib

/-! # Non-Computational classical subterms
Source: https://mathoverflow.net/questions/85084

A concrete instance is decidable unbounded search: classical reasoning supplies
its erased termination premise from negative information. The final assertions
record the open-set obstruction to eliminating double negation and the failure
of a continuous total extension of the extracted least-witness algorithm.
-/
namespace OMA.S_mo_85084

def search (a : ℕ → Bool) (h : ∃ n, a n = true) : ℕ := Nat.find h

theorem main :
    (∀ a : ℕ → Bool, (¬ ∀ n, a n = false) → ∃ n, a n = true) ∧
    (∀ (a : ℕ → Bool) (h : ∃ n, a n = true),
      a (search a h) = true ∧ ∀ m, a m = true → search a h ≤ m) ∧
    (let U : ℕ → Set (ℕ → Bool) := fun n => {a | a n = true}
     (∀ n, IsOpen (U n)) ∧ Dense (⋃ n, U n) ∧ (⋃ n, U n) ≠ Set.univ) ∧
    ¬ ∃ F : (ℕ → Bool) → ℕ, Continuous F ∧
      ∀ (a : ℕ → Bool) (h : ∃ n, a n = true), F a = search a h := by sorry

end OMA.S_mo_85084
