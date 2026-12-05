import Mathlib

/-!
# A109089: Decimal expansion of a = f(1) = f(2) with function f(x) from A109087.

Source: https://oeis.org/A109089
Credit: @jsnider3

Formalizes the conjecture recorded in OEIS A109089 (Nikolaus Meyberg, Jun 20 2005):
Conjecture: a is transcendental.

Conventions:
* The constant is a = 2.8155726498893784774595677676731... (offset 1).
* Following the formula and PARI code in A109089 (`A(x, y) = (x + y/x, y/x)`, starting from
  `(1, 1)`), `step (x, y) = (x + y / x, y / x)` and `a` is the limit as `n -> infinity` of the
  first coordinate of `step^[n] (1, 1)`. (Notice `step (1, 1) = (2, 1)`, matching `f(1) = f(2)`;
  in A109087 the prose formula omits the updated `g` in `f_(n+1)`, whereas the PARI programs in
  both A109087 and A109089 and the formula in A109089 all iterate `(x, y) -> (x + y/x, y/x)`.)
* `a` is defined via `limUnder Filter.atTop` in `ℝ`; since the first coordinate increases
  monotonically and is bounded above (the second coordinate decays super-exponentially), the limit
  exists and equals `a`.
* `Transcendental ℚ a` is Mathlib's predicate that `a : ℝ` is transcendental over `ℚ`.
-/

namespace OMA.S_oeis_a109089

/-- One iteration step A(x, y) = (x + y/x, y/x) from A109089. -/
noncomputable def step (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2 / p.1, p.2 / p.1)

/-- The constant a = lim_{n -> infinity} (A^n(1, 1)).1 = 2.8155726498893784... -/
noncomputable def a : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ => (step^[n] (1, 1)).1)

/-- The conjecture recorded in A109089: a is transcendental. -/
theorem main : Transcendental ℚ a := by
  sorry

end OMA.S_oeis_a109089
