import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2
import Mathlib

-- Reduction LinearArboricityConjecture.linear_arboricity_conjecture.R2.H2.R1
-- of step LinearArboricityConjecture.linear_arboricity_conjecture.R2.H2
-- Credit: @PetrouilFan

/-!
# Neighbour-set-cardinality form of the odd-degree step

The step asks for a linear-forest decomposition of every finite simple graph
whose degrees are all `2*k+1`, with the degree written as `H.degree w`. The
parent reduction proves and exports the top-level bridge `ncard_eq_degree`,
which identifies `H.degree w` with the cardinality `(H.neighborSet w).ncard`
of the neighbour set.

`H1` states the same open problem in neighbour-set-cardinality form: every
finite simple graph whose neighbour sets all have cardinality `2*k+1` admits a
decomposition into `k+1` linear forests. That is the genuine separable open
core and asks for no answer. `H2` is the upstream-proved cardinality bridge.
The glue converts the neighbour-set-cardinality premise to the degree premise
with a single rewrite by `H2`.
-/

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H2_R1

open LinearArboricityConjecture

/-- Open core: the odd-degree step in neighbour-set-cardinality form. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ),
    (∀ w, (H.neighborSet w).ncard = 2 * k + 1) →
      HasLinearForestDecomposition H (k + 1)

/-- Upstream-proved bridge (parent `ncard_eq_degree`): neighbour-set ncard
equal to the degree. -/
def H2 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)],
    (G.neighborSet v).ncard = G.degree v

theorem main : H1 → H2 → OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2.H2 := by
  classical
  intro hOpen hBridge W _ H _ k hreg
  exact hOpen W H k (fun w => by rw [hBridge H w]; exact hreg w)

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H2_R1
