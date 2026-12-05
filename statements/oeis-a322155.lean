import Mathlib

/-!
# A322155: Repeated consecutive terms of A014237

Source: https://oeis.org/A322155
-- Credit: @julianibarz

Statement:
Conjecture: the sequence is infinite.

Conventions:
- Both OEIS sequences have offset 1. A014237(n) is the nth prime minus
  the nth positive nonprime, including 1 among the nonprimes.
- Subtraction takes place in the integers, so the initial repeated value is -1.
- A322155 lists the value of each run of at least two equal consecutive
  terms of A014237, in order of occurrence, once per run. This follows the
  examples and PARI program: the run at indices 2, 3, 4 contributes one -1.
- Nat.nth uses zero-based ranks; n - 1 converts the OEIS indices.
  a322155 returns some value at an existing positive index, and none at
  index 0 or beyond a finite sequence. Thus infinitude asserts that every
  positive index has a term, without assuming infinitude in the definitions.
- The live page and b-file returned 403; the supplied full OEIS entry was used.
-/

namespace OMA.S_oeis_a322155

def positiveNonprime (m : ℕ) : Prop := 0 < m ∧ ¬ Nat.Prime m

noncomputable def a014237 (n : ℕ) : ℤ :=
  (Nat.nth Nat.Prime (n - 1) : ℤ) - (Nat.nth positiveNonprime (n - 1) : ℤ)

def repeatedRunStart (n : ℕ) : Prop :=
  1 ≤ n ∧ a014237 n = a014237 (n + 1) ∧
    (n = 1 ∨ a014237 (n - 1) ≠ a014237 n)

noncomputable def a322155 (n : ℕ) : Option ℤ :=
  let r := Nat.nth repeatedRunStart (n - 1)
  if n = 0 ∨ r = 0 then none else some (a014237 r)

theorem main : ∀ n : ℕ, 1 ≤ n → (a322155 n).isSome := by
  sorry

end OMA.S_oeis_a322155
