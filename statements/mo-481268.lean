import Mathlib

/-!
# Unique representation as an element of A plus a square

Source: https://mathoverflow.net/questions/481268
Credit: @jarrettbranch

The question: *Is there a set A ⊆ ℤ and a function f : A → ℕ such that every integer can be uniquely
represented as a + n^2 for some a ∈ A and some n ≥ f(a)? (Here 0 ∉ ℕ.)* (For positive integers the
answer is yes.)

Conventions:
* `f` is given as a function on all of `ℤ`; only its values on `A` matter, and they are `≥ 1`
  (`0 ∉ ℕ`), so `n ≥ f(a) ≥ 1`.
* `main` states existence. A disproof shows no such `A, f` exist.
-/

namespace OMA.S_mo_481268

/-- The question of mo-481268, stated as existence. -/
theorem main : ∃ (A : Set ℤ) (f : ℤ → ℕ), (∀ a ∈ A, 1 ≤ f a) ∧
    ∀ z : ℤ, ∃! r : ℤ × ℕ, r.1 ∈ A ∧ f r.1 ≤ r.2 ∧ z = r.1 + (r.2 : ℤ) ^ 2 := by
  sorry

end OMA.S_mo_481268
