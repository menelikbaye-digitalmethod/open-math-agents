import OMAStatements.S_opg_matchings_extends_to_hamilton_cycles_in_hypercubes
import Mathlib

/-!
# Matchings in hypercubes: the perfectly extendable case and the open remainder

Credit: @mht77

The target (Ruskey–Savage) says that every matching `M` of the hypercube `Q_d`, `d ≥ 2`,
extends to a Hamiltonian cycle. This file splits it according to whether `M` is contained in
a perfect matching of `Q_d`.

* `H1` (known theorem): matchings contained in some perfect matching of `Q_d` extend;
* `H2` (open): matchings contained in no perfect matching of `Q_d` extend.

Literature. `H1` follows from J. Fink, Perfect matchings extend to Hamilton cycles in
hypercubes, J. Combin. Theory Ser. B 97 (2007), which proves Kreweras' conjecture: every
perfect matching of `Q_d`, `d ≥ 2`, extends to a Hamiltonian cycle (indeed every perfect
matching of the complete graph on the vertices of `Q_d` is completed to a Hamiltonian cycle by
a perfect matching of `Q_d`). A matching inside a perfect matching `P` then extends to the
cycle through `P`. `H2` is the part of the Ruskey–Savage question that Fink's theorem does not
cover, and it remains open; nothing about it is claimed here.
-/

namespace OMA.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1

open OMA.S_opg_matchings_extends_to_hamilton_cycles_in_hypercubes

/-- Fink (2007): a matching of `Q_d` contained in a perfect matching of `Q_d` extends to a
Hamiltonian cycle. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ M : (hypercube d).Subgraph, M.IsMatching →
    (∃ P : (hypercube d).Subgraph, P.IsPerfectMatching ∧ M ≤ P) →
    ∃ (a : Fin d → Bool) (p : (hypercube d).Walk a a), p.IsHamiltonianCycle ∧
      ∀ e ∈ M.edgeSet, e ∈ p.edges

/-- The open remainder: a matching of `Q_d` contained in no perfect matching of `Q_d` extends
to a Hamiltonian cycle. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ M : (hypercube d).Subgraph, M.IsMatching →
    ¬ (∃ P : (hypercube d).Subgraph, P.IsPerfectMatching ∧ M ≤ P) →
    ∃ (a : Fin d → Bool) (p : (hypercube d).Walk a a), p.IsHamiltonianCycle ∧
      ∀ e ∈ M.edgeSet, e ∈ p.edges

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_matchings_extends_to_hamilton_cycles_in_hypercubes.main := by
  intro h1 h2 d hd M hM
  by_cases hP : ∃ P : (hypercube d).Subgraph, P.IsPerfectMatching ∧ M ≤ P
  · exact h1 d hd M hM hP
  · exact h2 d hd M hM hP

end OMA.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1
