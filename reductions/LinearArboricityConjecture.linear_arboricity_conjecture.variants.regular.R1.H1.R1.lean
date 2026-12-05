import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1
import Mathlib

-- Reduction LinearArboricityConjecture.linear_arboricity_conjecture.variants.regular.R1.H1.R1
-- of step LinearArboricityConjecture.linear_arboricity_conjecture.variants.regular.R1.H1
-- Credit: @PetrouilFan

/-!
# Neighbour-set-cardinality form of the even-degree regular step

The step asks for a linear-forest decomposition of every finite simple graph
whose degrees are all `2*k` (with `2 ≤ k`), the degree written as `G.degree v`.
The parent reduction proves and exports the top-level bridge `degree_eq_ncard`,
which identifies `G.degree v` with the cardinality `(G.neighborSet v).ncard`
of the neighbour set.

`H1` states the same open problem in neighbour-set-cardinality form: every
finite simple graph whose neighbour sets all have cardinality `2*k` admits a
decomposition into `k+1` linear forests. That is the genuine separable open
core and asks for no answer. `H2` is the upstream-proved cardinality bridge.
The glue converts the neighbour-set-cardinality premise to the degree premise
with a single rewrite by `H2`, carrying the `2 ≤ k` bound through unchanged.
-/

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1

open LinearArboricityConjecture

/-- Open core: the even-degree regular step in neighbour-set-cardinality form. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ),
    2 ≤ k → (∀ w, (H.neighborSet w).ncard = 2 * k) →
      HasLinearForestDecomposition H (k + 1)

/-- Upstream-proved bridge (parent `degree_eq_ncard`): degree equals
neighbour-set ncard. -/
def H2 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)],
    G.degree v = (G.neighborSet v).ncard

theorem main : H1 → H2 → OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1.H1 := by
  classical
  intro hOpen hBridge W _ _ H _ k hk hreg
  exact hOpen W H k hk (fun w => by rw [← hBridge H w]; exact hreg w)

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1
