import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Option

/-!
# Economic equilibrium and tropical geometry

Source: https://mathoverflow.net/questions/460685
Credit: @yhay81

The question opens with an example market with two firms `f₁, f₂` and two workers `w₁, w₂`:
firm `f₁` derives `6` from hiring both workers and does not want to hire only one; firm `f₂`
values each worker at `4` in the absence of the other but does not want to hire both; the
workers care only about their wages. The source asserts: "There is no equilibrium in this
market", with an informal argument. That claim is stated here, with the standard notion of a
competitive (Walrasian) equilibrium made explicit:

* wages `p w ≥ 0`, and an assignment `a w` of each worker to a firm or to unemployment;
* every firm's assigned set of workers maximizes its profit `v_f(S) - ∑_{w ∈ S} p w` over all
  sets `S` of workers (at the given wages);
* an unemployed worker has wage `0`.

Firms and workers are indexed by `Fin 2` (`0` is `f₁` resp. `w₁`). The valuations are
`v₁(S) = 6` if `S = {w₁, w₂}` and `0` otherwise, and `v₂(∅) = 0`, `v₂({wᵢ}) = 4`,
`v₂({w₁, w₂}) = c`. "Does not want to hire both" is read as `c ≤ 4`, and the claim is stated
for every such `c` (for example `c = 4`, or `c = 0`).

Not stated here: the source's actual question, about criteria from tropical geometry for the
existence of equilibria.
-/

namespace OMA.S_mo_460685

/-- The valuation of firm `f` (`0` is `f₁`, `1` is `f₂`) for a set `S` of workers. -/
noncomputable def val (c : ℝ) (f : Fin 2) (S : Finset (Fin 2)) : ℝ :=
  if f = 0 then (if S = Finset.univ then 6 else 0)
  else (if S = ∅ then 0 else if S = Finset.univ then c else 4)

/-- The set of workers that the assignment `a` gives to firm `f`. -/
def hired (a : Fin 2 → Option (Fin 2)) (f : Fin 2) : Finset (Fin 2) :=
  Finset.univ.filter fun w => a w = some f

/-- `(p, a)` is a competitive equilibrium: nonnegative wages, each firm's set of workers
maximizes its profit at these wages, and unemployed workers have wage `0`. -/
def IsEquilibrium (c : ℝ) (p : Fin 2 → ℝ) (a : Fin 2 → Option (Fin 2)) : Prop :=
  (∀ w, 0 ≤ p w) ∧ (∀ w, a w = none → p w = 0) ∧
    ∀ f S, val c f S - ∑ w ∈ S, p w ≤ val c f (hired a f) - ∑ w ∈ hired a f, p w

/-- The example market has no competitive equilibrium. -/
theorem main : ∀ c : ℝ, c ≤ 4 → ∀ p a, ¬ IsEquilibrium c p a := by
  sorry

end OMA.S_mo_460685
