import Mathlib

/-!
# Maximum number of perfect matchings in `r`-uniform hypergraphs on `2r` vertices with only
# disjoint perfect matchings
The question defines `M(n, r)` as the maximum number of perfect matchings of an `r`-uniform
hypergraph on `n` vertices in which every hyperedge lies in at most one perfect matching, and
reports for the case `n = 2r` (`r = 2, ..., 7`) the values `3, 10, 35, 126, 462, 1716, 6435`
(OEIS A001700). This file formalizes the case `n = 2r` for every `r ≥ 1`: the maximum of the
number of perfect matchings over all `r`-uniform hypergraphs `H` on `Fin (2 * r)` such that any two
distinct perfect matchings have no hyperedge in common exists and equals `(2r choose r) / 2`
(which is the reported value for `r = 2, ..., 7`). A perfect matching is a set of pairwise
disjoint hyperedges of `H` whose union is the whole vertex set. It does not address `n = k * r`
with `k ≥ 3`.

Source: https://mathoverflow.net/questions/347793

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_347793

/-- `S` is a perfect matching of the hypergraph `H`: a set of pairwise disjoint hyperedges of `H`
whose union is the whole vertex set. -/
def IsPM {V : Type} [DecidableEq V] [Fintype V] (H S : Finset (Finset V)) : Prop :=
  S ⊆ H ∧ (S : Set (Finset V)).PairwiseDisjoint id ∧ S.sup id = Finset.univ

/-- `H` is an `r`-uniform hypergraph on `2 * r` vertices in which distinct perfect matchings
share no hyperedge. -/
def OnlyDisjointPM (r : ℕ) (H : Finset (Finset (Fin (2 * r)))) : Prop :=
  (∀ e ∈ H, e.card = r) ∧ ∀ S T : Finset (Finset (Fin (2 * r))),
    IsPM H S → IsPM H T → S ≠ T → Disjoint S T

open Classical in
/-- The number of perfect matchings of `H`. -/
noncomputable def pmCount (r : ℕ) (H : Finset (Finset (Fin (2 * r)))) : ℕ :=
  ((H.powerset).filter (fun S => IsPM H S)).card

theorem main : ∀ r : ℕ, 1 ≤ r →
    IsGreatest {m : ℕ | ∃ H : Finset (Finset (Fin (2 * r))), OnlyDisjointPM r H ∧ pmCount r H = m}
      (Nat.choose (2 * r) r / 2) := by sorry

end OMA.S_mo_347793
