import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Shannon capacity of the six-vertex wheel and two spanning subgraphs

Source question by GeoffDS: https://mathoverflow.net/questions/116110
Credit: @Ocin12345

Label the rim of the wheel in cyclic order `0, 1, 2, 3, 4`. Rotating the rim
lets us represent a single deleted spoke by `{0}` and two neighboring
deleted spokes by `{0, 1}`.

The three equalities express the requested capacities in terms of the
five-cycle, whose capacity the question gives as `Real.sqrt 5`.
See L. Lovász, On the Shannon Capacity of a Graph, https://doi.org/10.1109/TIT.1979.1055985.
-/

namespace OMA.S_mo_116110

open SimpleGraph

/-- In the strong power, two distinct words are adjacent when their letters
are equal or adjacent at every position. -/
def strongPower {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph (Fin k → V) where
  Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i)
  symm := ⟨by
    intro _ _ h
    exact ⟨Ne.symm h.1, fun i => (h.2 i).elim
      (fun hEq => Or.inl hEq.symm) (fun hAdj => Or.inr hAdj.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The supremum of the `k`-th roots of the independence numbers of the
strong powers, with `n + 1` ranging over positive word lengths. -/
noncomputable def shannonCapacity {V : Type*} (G : SimpleGraph V) : ℝ :=
  ⨆ n : ℕ, ((strongPower G (n + 1)).indepNum : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))

/-- The hub is `none` and the rim vertices are `some i`. Each entry in
`removed` specifies a single hub-to-rim edge to omit. -/
def wheel (removed : Finset (Fin 5)) : SimpleGraph (Option (Fin 5)) where
  Adj := fun u v => match u, v with
    | none, none => False
    | none, some i | some i, none => i ∉ removed
    | some i, some j => (cycleGraph 5).Adj i j
  symm := ⟨by
    intro u v h
    cases u <;> cases v
    all_goals first | exact h | exact (cycleGraph 5).adj_symm h⟩
  loopless := ⟨by
    intro u h
    cases u with
    | none => exact h
    | some i => exact (cycleGraph 5).loopless.irrefl i h⟩

theorem main :
    shannonCapacity (wheel ∅) = shannonCapacity (cycleGraph 5) ∧
    shannonCapacity (wheel {0}) = shannonCapacity (cycleGraph 5) ∧
    shannonCapacity (wheel {0, 1}) = shannonCapacity (cycleGraph 5) := by
  sorry

end OMA.S_mo_116110
