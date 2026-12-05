import Mathlib

/-!
# Four consecutive integers with squarefree part below √n

Source: https://mathoverflow.net/questions/270661
Credit: @jarrettbranch

The question: *Let sfp(n) = core(n) be the squarefree part of n. Are there infinitely many integers
with sfp(n), sfp(n+1), sfp(n+2), sfp(n+3) < n^{1/2}?*

Conventions:
* `sfp n` is the squarefree `m` with `n = m k^2`, i.e. `∏_p p^(v_p(n) mod 2)`.
* `sfp(n+i) < √n` is stated as `sfp(n+i)^2 < n`, which is equivalent for natural numbers.
* `main` states the affirmative answer: there are infinitely many such `n`.
-/

namespace OMA.S_mo_270661

/-- The squarefree part (core) of `n`. -/
def sfp (n : ℕ) : ℕ := n.factorization.prod fun p e => p ^ (e % 2)

/-- The question of mo-270661, in the affirmative. -/
theorem main : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ i < 4, sfp (n + i) ^ 2 < n := by
  sorry

end OMA.S_mo_270661
