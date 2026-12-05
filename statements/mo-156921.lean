import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic

/-!
# Private Randomness extractor

Source: https://mathoverflow.net/questions/156921.
Credit: @yhay81

The question asks, for random variables `X` and `Y` with a given joint distribution, for
`sup_f H(Z)` over the transformations `Z = f(Y)` such that `Z` and `X` are independent. To show
that the bound `H(Y | X)` is loose, it remarks: "if `X` and `Y` are dependent binary random
variables with some joint distribution, independence of `Z` and `X` yields independence of `Z`
and `Y`".

Stated here: that remark. A pair of binary random variables is given by its joint distribution
`p a b = P(X = a, Y = b)` on `Fin 2 × Fin 2` (nonnegative, total mass `1`), with marginals
`pX a = ∑_b p a b` and `pY b = ∑_a p a b`; `X` and `Y` are dependent when `p a b ≠ pX a * pY b`
for some `a, b`. For `Z = f(Y)` with `f : Fin 2 → β`, `P(X = a, Z = z) = ∑_{b : f b = z} p a b`
and `P(Z = z) = ∑_{b : f b = z} pY b`, while `P(Y = b, Z = z)` is `pY b` if `f b = z` and `0`
otherwise. The claim: if `Z` and `X` are independent, then `Z` and `Y` are independent.

Not stated here: the actual question (the supremum of `H(f(Y))` in general) and its relaxation
to `ε`-independence.
-/

namespace OMA.S_mo_156921

open Finset

/-- The marginal distribution of `X`. -/
def pX (p : Fin 2 → Fin 2 → ℝ) (a : Fin 2) : ℝ := ∑ b, p a b

/-- The marginal distribution of `Y`. -/
def pY (p : Fin 2 → Fin 2 → ℝ) (b : Fin 2) : ℝ := ∑ a, p a b

/-- For dependent binary `X`, `Y`: if `Z = f(Y)` is independent of `X`, it is independent of `Y`. -/
theorem main :
    ∀ (β : Type) [DecidableEq β] (p : Fin 2 → Fin 2 → ℝ) (f : Fin 2 → β),
      (∀ a b, 0 ≤ p a b) → ∑ a, ∑ b, p a b = 1 →
      (∃ a b, p a b ≠ pX p a * pY p b) →
      (∀ a z, ∑ b ∈ univ.filter (fun b => f b = z), p a b =
          pX p a * ∑ b ∈ univ.filter (fun b => f b = z), pY p b) →
      ∀ b z, (if f b = z then pY p b else 0) =
          pY p b * ∑ b' ∈ univ.filter (fun b' => f b' = z), pY p b' := by
  sorry

end OMA.S_mo_156921
