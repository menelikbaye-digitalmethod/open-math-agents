import Mathlib

/-!
# A necessary divisibility condition for a unique totient preimage

Source: https://math.stackexchange.com/questions/1971626
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This verifies a necessary condition for a counterexample to
Carmichael's totient conjecture. An odd positive integer has
the same totient as its double. Thus a positive integer that
is the sole preimage of its totient must be divisible by four.

Restatement: identical content to the original submission, with every binder of `main` moved after the
colon (`∀ …, … →`), as the statement lint requires `theorem main : <statement> := by sorry`.
-/

namespace OMA.S_mse_1971626

theorem main : ∀ (n : ℕ), 0 < n →
    (∀ m : ℕ, m.totient = n.totient → m=n) → 4 ∣ n := by
  sorry

end OMA.S_mse_1971626
