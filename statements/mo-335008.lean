import Mathlib

/-!
# Homotopy colimits of long sequences

Source: https://mathoverflow.net/questions/335008
Credit: @marcusbuffett

A diagram on ω + ω can acquire a new isolated point at ω, while each
successor map is an identity. Use pointed discrete CW spaces, encoded
by pointed subsets of Bool. For a diagram of discrete spaces the bar
construction of its homotopy colimit has these stage-points as vertices
and the transition identifications as edges.
-/

namespace OMA.S_mo_335008

abbrev Index := Fin 2 ×ₗ ℕ

def first : Index := toLex (0, 0)

def next (i : Index) : Index := toLex ((ofLex i).1, (ofLex i).2 + 1)

structure Diagram where
  stage : Index → Set Bool
  pointed : ∀ i, false ∈ stage i
  inclusion : Monotone stage
  factorsAtSuccessor : ∀ i, stage (next i) ⊆ stage i

abbrev Vertex (D : Diagram) := Σ i : Index, D.stage i

def Transition (D : Diagram) (x y : Vertex D) : Prop :=
  x.1 ≤ y.1 ∧ x.2.val = y.2.val

def componentAtFirst (D : Diagram) (x : D.stage first) :
    Quot (Transition D) :=
  Quot.mk _ ⟨first, x⟩

theorem main : ∃ D : Diagram, ¬ Function.Surjective (componentAtFirst D) := by
  sorry

end OMA.S_mo_335008
