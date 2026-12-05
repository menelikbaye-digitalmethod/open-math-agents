import Mathlib

/-!
# A quadratic form

Source: https://mathoverflow.net/questions/11596
Credit: @marcusbuffett

Question (MathOverflow 11596). Let `q` be a power of `2` and let `P` be the set of polynomials
in `F_q[x]` of degree `d` or less. For `f ∈ P` let `ψ(f)` be the number of distinct roots of `f`
in `F_q` (so `ψ(0) = q`). For a map `A : P → ℤ` consider
`∑_{f, g ∈ P} A(f) A(g) ψ(f + g)`. What is the minimum positive value of this sum? For
`d = 0, 1` the minimum is `q`. What happens if `d` is bigger?

`main` answers the last question for large degrees: once `d ≥ q - 1`, the minimum positive value
is `2`.

Conventions:
* A finite field `K` of characteristic `2` is exactly `F_q` with `q = |K|` a power of `2`.
* `A` is an integer-valued function on `P`; it is given as a finitely supported function on
  `K[X]` whose support consists of polynomials of degree at most `d` (all of `P` is finite, so
  this is the same as an arbitrary map `P → ℤ`).
* `ψ f` counts the `x ∈ K` with `f(x) = 0`; in particular `ψ 0 = q`.
-/

namespace OMA.S_mo_11596

open Polynomial

open Classical in
/-- The number of distinct roots of `f` in `K` (equal to `|K|` for `f = 0`). -/
noncomputable def ψ {K : Type} [Field K] [Fintype K] (f : K[X]) : ℕ :=
  (Finset.univ.filter fun x : K => f.eval x = 0).card

/-- The value `∑_{f, g} A(f) A(g) ψ(f + g)` of the quadratic form at `A`. -/
noncomputable def form {K : Type} [Field K] [Fintype K] (A : K[X] →₀ ℤ) : ℤ :=
  A.sum fun f a => A.sum fun g b => a * b * (ψ (f + g) : ℤ)

/-- Over `F_q` with `q` a power of `2`, for every `d ≥ q - 1` the minimum positive value of the
form over integer-valued maps on the polynomials of degree at most `d` is `2`. -/
theorem main : ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (d : ℕ),
    Fintype.card K - 1 ≤ d →
    IsLeast {v : ℤ | 0 < v ∧ ∃ A : K[X] →₀ ℤ,
      (∀ f ∈ A.support, f.natDegree ≤ d) ∧ form A = v} 2 := by
  sorry

end OMA.S_mo_11596
