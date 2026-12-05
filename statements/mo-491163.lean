import Mathlib

/-!
# Is the complement of the rational points in the Hilbert space of square-summable sequences contractible?

Source: https://mathoverflow.net/questions/491163
Credit: @Aryan-Poonacha

The question: Let ℓ²(ℝ) be the Hilbert space of square-summable sequences of real numbers, and let
ℓ²(ℚ) denote the dense subspace of square-summable sequences of rational numbers. Let X denote the
complement ℓ²(ℝ) \ ℓ²(ℚ). Question: Is X contractible?

Answer stated: yes.

How the question is encoded:
- ℓ²(ℝ) is `lp (fun _ : ℕ => ℝ) 2`, the real square-summable sequences with the ℓ² norm.
- A sequence lies in ℓ²(ℚ) when all its coordinates are rational, so X is the set of sequences with
  at least one irrational coordinate, with the subspace topology.
- Contractible is Mathlib's `ContractibleSpace`: homotopy equivalent to a one-point space.

There are no asks left out.

There was no posted answer. The comments were read on 2026-11-29. No comment gives
the answer or the argument. The answer and proof given for this statement are this
submission's own.
-/

namespace OMA.S_mo_491163

theorem main :
    ContractibleSpace {x : lp (fun _ : ℕ => ℝ) 2 // ∃ n : ℕ, Irrational (x n)} := by
  sorry

end OMA.S_mo_491163
