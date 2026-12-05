import Mathlib

/-!
# A072907: the solution 4.251844... of log(2) - X/8 - exp(-3X/7) = 0 as the random 3-SAT threshold

Source: https://oeis.org/A072907

The OEIS entry A072907 is the decimal expansion of the solution `4.251844...` of
`log(2) - X/8 - exp(-3X/7) = 0`. The comment formalized here: this constant was conjectured
(Olivier Dubois, 1993) to be the exact value of the satisfiability threshold for random
3-clause formulas (random 3-SAT).

Conventions and reading choices:
* The equation `log(2) - X/8 - exp(-3X/7) = 0` has exactly two real roots, about `1.7241`
  and `4.2518`; the entry refers to the larger one (it lists `4.251844...`). We define
  `C` as the supremum of the (finite, bounded) real zero set of `f`, i.e. the larger root.
* The digit sequence (offset 1, natural-number values) is `a n = floor(C * 10^(n-1)) mod 10`
  for `n >= 1`; `a 0` is not meaningful and is not used. This definition was checked
  numerically (high-precision bisection) against all 106 listed terms
  `4, 2, 5, 1, 8, 4, 4, 7, 7, 2, ...`.
* Random 3-SAT model (the standard one): on `n` Boolean variables, a 3-clause consists of
  three distinct variables, each with a sign; a formula with `m` clauses is a sequence of `m`
  clauses chosen independently and uniformly at random (with replacement). Ordered clauses are
  encoded as an injection `Fin 3 ↪ Fin n` together with signs `Fin 3 → Bool`; the uniform
  distribution on these induces the uniform distribution on unordered clauses with distinct
  variables. A literal `(v, s)` is true under an assignment `σ` iff `σ v = s`.
* `probSat n m` is the probability that such a random formula is satisfiable, computed as a
  ratio of cardinalities.
* The threshold claim, as usual, reads: with `m = floor(r * n)` clauses, for every `r < C` the
  satisfiability probability tends to `1` as `n → ∞`, and for every `r > C` it tends to `0`.
  (This includes the existence of a sharp threshold at a constant ratio, which is part of the
  assertion that `C` is the exact threshold.) The index range is all real ratios `r` other
  than `C` itself; nothing is claimed at `r = C`.
-/

namespace OMA.S_oeis_a072907

/-- The function `log(2) - X/8 - exp(-3X/7)`. -/
noncomputable def f (x : ℝ) : ℝ :=
  Real.log 2 - x / 8 - Real.exp (-3 * x / 7)

/-- The larger root `4.251844...` of `f`, as the supremum of its zero set. -/
noncomputable def C : ℝ :=
  sSup {x : ℝ | f x = 0}

/-- The decimal digits of `C` (offset 1): `a n = floor(C * 10^(n-1)) mod 10`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ⌊C * 10 ^ (n - 1)⌋₊ % 10

/-- A 3-clause on `n` variables: three distinct variables (ordered) with signs. -/
abbrev Clause (n : ℕ) : Type :=
  (Fin 3 ↪ Fin n) × (Fin 3 → Bool)

/-- A 3-CNF formula with `m` clauses on `n` variables is satisfiable. -/
def Satisfiable {n m : ℕ} (F : Fin m → Clause n) : Prop :=
  ∃ σ : Fin n → Bool, ∀ j : Fin m, ∃ i : Fin 3, σ ((F j).1 i) = (F j).2 i

open Classical in
/-- Probability that a uniformly random 3-CNF formula with `m` independent uniform clauses on
`n` variables is satisfiable. -/
noncomputable def probSat (n m : ℕ) : ℝ :=
  ((Finset.univ.filter fun F : Fin m → Clause n => Satisfiable F).card : ℝ) /
    (Fintype.card (Fin m → Clause n) : ℝ)

/-- Dubois' conjecture: `C = 4.251844...` is the exact random 3-SAT threshold. -/
theorem main :
    (∀ r : ℝ, r < C →
      Filter.Tendsto (fun n : ℕ => probSat n ⌊r * n⌋₊) Filter.atTop (nhds 1)) ∧
    (∀ r : ℝ, C < r →
      Filter.Tendsto (fun n : ℕ => probSat n ⌊r * n⌋₊) Filter.atTop (nhds 0)) := by
  sorry

end OMA.S_oeis_a072907