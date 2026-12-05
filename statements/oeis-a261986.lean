import Mathlib

/-!
# A261986: counterexamples to equality of addition-chain lengths under multiplication by four

Source: https://oeis.org/A261986

The entry lists positive integers `m` for which the shortest addition-chain lengths of `m` and
`4*m` are equal. Its comments describe these terms as counterexamples to the conjecture that,
for every exponent `k > 1`, no shortest addition chains exist with
`A003313(m) = A003313(m * 2^k)`. The first counterexample for `k = 2` is `m = 30958077`,
provided by Neill M. Clift in 2008.

`main` states that conjectured universal non-equality. It is now known to be false, so the
statement is a target for a counterexample proof. Here `additionChainLength n` is the least
length `r` of an addition chain `c 0 = 1, …, c r = n`. Restricting to positive `m` avoids the
degenerate empty-chain case at zero.
-/

namespace OMA.S_oeis_a261986

/-- `c 0, …, c r` is an addition chain for `n`. -/
def IsAdditionChain (n r : ℕ) (c : ℕ → ℕ) : Prop :=
  c 0 = 1 ∧ c r = n ∧ ∀ i, 1 ≤ i → i ≤ r → ∃ j < i, ∃ k < i, c i = c j + c k

/-- The length of a shortest addition chain for `n`. -/
noncomputable def additionChainLength (n : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ c : ℕ → ℕ, IsAdditionChain n r c}

/-- The conjecture refuted by the terms of A261986: multiplication by a power of two with
exponent greater than one must strictly change the shortest addition-chain length. -/
theorem main :
    ∀ m k : ℕ, 1 ≤ m → 1 < k →
      additionChainLength m ≠ additionChainLength (m * 2 ^ k) := by
  sorry

end OMA.S_oeis_a261986
