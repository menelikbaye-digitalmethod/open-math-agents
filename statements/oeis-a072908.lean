import Mathlib

/-!
# A072908: the Dubois constant 9.96955802... as the random 4-SAT threshold

Source: https://oeis.org/A072908

The OEIS entry A072908 (offset 1) is the decimal expansion of the solution `X` of
`log(2) - X*2^(-r) - exp(-X*r/(2^r - 1)) = 0` for `r = 4`, listed as `9.96955802...`.
The entry comment records that this constant was conjectured (Olivier Dubois, 1993) to be
the exact value of the satisfiability threshold for random 4-clause formulas (random 4-SAT).

Reading choices and conventions:
* The equation `log 2 - X/16 - exp(-4X/15) = 0` has two real roots (about `2.2` and
  `9.9695...`); the listed solution `9.96955802...` is the largest one, so `dubois` is
  defined as the supremum of the (nonempty, bounded above, closed) root set.
* `a n` (for `n >= 1`, offset 1) is the `n`-th decimal digit of `dubois`, counting the units
  digit as `a 1`, i.e. `a n = floor(dubois * 10^(n-1)) mod 10`, as a natural number.
  This definition was checked numerically against the listed terms
  `9, 9, 6, 9, 5, 5, 8, 0, 2, 8, ...`. It is recorded for reference; `main` concerns the
  constant itself.
* Random 4-SAT model: a formula with `n` variables and `m` clauses is a map
  `Fin m -> Fin 4 -> Fin n x Bool` (each clause is an ordered 4-tuple of literals; a literal
  `(v, b)` is satisfied by an assignment `s` iff `s v = b`), chosen uniformly at random,
  i.e. the clauses and their literals are drawn independently and uniformly with
  replacement (the standard model; degenerate clauses occur only `O(1)` times and do not
  affect the threshold). `probSat n m` is the probability that such a formula is satisfiable.
* The conjecture `dubois is the 4-SAT threshold` is stated as the sharp-threshold property:
  for every real `alpha < dubois` the probability that a random formula with `n` variables
  and `floor(alpha * n)` clauses is satisfiable tends to `1` as `n -> infinity`, and for
  every real `alpha > dubois` it tends to `0`.
-/

namespace OMA.S_oeis_a072908

open Filter Topology

/-- The constant of A072908: the largest real solution of
`log 2 - X * 2^(-4) - exp(-X * 4 / (2^4 - 1)) = 0`, approximately `9.96955802`. -/
noncomputable def dubois : ℝ :=
  sSup {X : ℝ | Real.log 2 - X * (2 : ℝ) ^ (-4 : ℤ) - Real.exp (-X * 4 / ((2 : ℝ) ^ 4 - 1)) = 0}

/-- A072908 (offset 1): `a n` is the `n`-th decimal digit of `dubois`, `a 1` being the units
digit. -/
noncomputable def a (n : ℕ) : ℕ :=
  ⌊dubois * (10 : ℝ) ^ (n - 1)⌋₊ % 10

/-- A 4-CNF formula with `n` variables and `m` clauses is satisfiable: some assignment makes
at least one literal of every clause true (literal `(v, b)` is true under `s` iff `s v = b`). -/
def Satisfiable {n m : ℕ} (F : Fin m → Fin 4 → Fin n × Bool) : Prop :=
  ∃ s : Fin n → Bool, ∀ i : Fin m, ∃ j : Fin 4, s (F i j).1 = (F i j).2

open Classical in
/-- Probability that a uniformly random 4-CNF formula with `n` variables and `m` clauses
(literals drawn independently and uniformly with replacement) is satisfiable. -/
noncomputable def probSat (n m : ℕ) : ℝ :=
  ((Finset.univ.filter (fun F : Fin m → Fin 4 → Fin n × Bool => Satisfiable F)).card : ℝ) /
    (Fintype.card (Fin m → Fin 4 → Fin n × Bool) : ℝ)

/-- Dubois's conjecture: `dubois = 9.96955802...` is the exact random 4-SAT threshold. -/
theorem main :
    ∀ α : ℝ,
      (α < dubois → Tendsto (fun n : ℕ => probSat n ⌊α * n⌋₊) atTop (𝓝 1)) ∧
      (dubois < α → Tendsto (fun n : ℕ => probSat n ⌊α * n⌋₊) atTop (𝓝 0)) := by
  sorry

end OMA.S_oeis_a072908
