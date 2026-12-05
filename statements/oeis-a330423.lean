import Mathlib

/-!
# A330423: least nonsquare `k` that is a quadratic residue modulo `n` and is coprime to `n`

Source: https://oeis.org/A330423
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A330423(n) (offset 1) is the least nonsquare `k` that is a quadratic residue modulo `n` and is
coprime to `n`: 2, 3, 7, 5, 6, 7, 2, 17, 7, 11, 3, 13, 3, 11, 19, 17, ... For instance
`a(24) = 73`, because the coprime quadratic residues modulo 24 are the `k == 1 (mod 24)` and
1, 25, 49 are squares.

Conjecture (OEIS comment): it seems that `lim_{n->oo} a(n)/n = 0`.

Formalization notes:
* `k` is a quadratic residue modulo `n` when `x^2 ≡ k (mod n)` for some `x`; `k` is a
  nonsquare when it is not the square of an integer. The set of such `k` is never empty
  (it contains `1 + c n` for a suitable `c`), and `a n` is its least element.
-/

namespace OMA.S_oeis_a330423

/-- A330423(n): the least nonsquare `k`, coprime to `n`, that is a square modulo `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ¬ IsSquare k ∧ Nat.Coprime k n ∧ ∃ x : ℕ, x ^ 2 ≡ k [MOD n]}

/-- `a(n)/n` tends to 0. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a330423
