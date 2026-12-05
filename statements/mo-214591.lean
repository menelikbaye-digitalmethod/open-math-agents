import Mathlib

/-!
# Topological subset take-away on a three-point space

Source: https://mathoverflow.net/questions/214591
Credit: @t1c1

Two players alternately choose a proper nonempty open subset of a finite space, never a subset
of a set chosen earlier; the first player with no legal move loses. The question asks for which
nontrivial topologies the second player wins. `main` answers this for a three-point set: for a
topology on `Fin 3` with at least one legal move, the second player wins exactly when the space
is not connected. A position is the finset of sets still legal, and `MoverWins A` says that the
player about to move in position `A` has a winning strategy.
-/

namespace OMA.S_mo_214591

/-- The legal first moves for the topology `t`: the proper nonempty open subsets of `Fin 3`. -/
noncomputable def legal (t : TopologicalSpace (Fin 3)) : Finset (Finset (Fin 3)) := by
  classical
  exact Finset.univ.filter
    (fun U => U.Nonempty ∧ U ≠ Finset.univ ∧ @IsOpen (Fin 3) t (U : Set (Fin 3)))

/-- The sets still legal after `U` is chosen in position `A`: those not contained in `U`. -/
def after (A : Finset (Finset (Fin 3))) (U : Finset (Fin 3)) : Finset (Finset (Fin 3)) :=
  A.filter (fun V => ¬ V ⊆ U)

/-- The player about to move in position `A` wins: some legal choice `U` leaves a position in
which the player then to move does not win. -/
def MoverWins (A : Finset (Finset (Fin 3))) : Prop :=
  ∃ U, ∃ _ : U ∈ A, ¬ MoverWins (after A U)
termination_by A.card
decreasing_by
  exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨U, by assumption, by simp⟩)

theorem main : ∀ t : TopologicalSpace (Fin 3), (legal t).Nonempty →
    (¬ MoverWins (legal t) ↔ ¬ @ConnectedSpace (Fin 3) t) := by
  sorry

end OMA.S_mo_214591
