import Mathlib

/-!
# Can π(x) mod 3 be computed in time O(x^(1/2-c))?

Source: https://mathoverflow.net/questions/515583
-- Credit: @max-otc

Tao, Croot and Helfgott (Polymath4) showed that the parity of `π(x)` can be computed in time
`O(x^(1/2-c))` for some `c > 0`. The question asks whether there is an algorithm that computes
`π(x) mod 3` (or `π(x) mod m` for some fixed `m ≥ 3`) in time `O(x^(1/2-c))`.

The statement below is the affirmative answer for the modulus `3`, the case in the title:
there are a constant `c > 0` and an algorithm computing `π(x) mod 3` in time `O(x^(1/2-c))`.
The variant "for some fixed `m ≥ 3`" is not stated separately. The follow-up request for
heuristic or conditional reasons why parity is special is not a precise claim and is not
formalised.

Conventions:
* `π(x)` is `Nat.primeCounting x`, the number of primes `≤ x`, for natural numbers `x`.
* The source does not fix a machine model. Here an algorithm is a deterministic multi-stack
  Turing machine in Mathlib's sense (`Turing.FinTM2`), with input and output alphabets
  identified with `Bool` (`Turing.TM2ComputableAux Bool Bool`).
* The input `x` and the output `π(x) mod 3` are written in binary using `Nat.bits`
  (least significant bit first; `0` is the empty list).
* Time is the number of machine steps. The `O` bound is in terms of the value `x`, not its
  bit length. It is stated as a bound `C * x^(1/2-c)` for all `x ≥ 1`. The point `x = 0` is
  excluded from the requirement, since the bound vanishes there.
-/

namespace OMA.S_mo_515583

/-- There is a Turing machine computing `π(x) mod 3` in time `O(x^(1/2-c))` for some `c > 0`. -/
theorem main :
    ∃ c : ℝ, 0 < c ∧ ∃ M : Turing.TM2ComputableAux Bool Bool, ∃ C : ℝ,
      ∀ x : ℕ, 1 ≤ x →
        ∃ t : ℕ, (t : ℝ) ≤ C * (x : ℝ) ^ ((1 : ℝ) / 2 - c) ∧
          Nonempty (Turing.TM2OutputsInTime M.tm
            ((Nat.bits x).map M.inputAlphabet.symm)
            (some ((Nat.bits (Nat.primeCounting x % 3)).map M.outputAlphabet.symm))
            t) := by
  sorry

end OMA.S_mo_515583
