import Mathlib

/-!
# The sharp minimum-degree multiplier for common neighbors

Source: https://mathoverflow.net/questions/137652 (Anand).

The two vertices are distinct. We ask for the largest real multiplier
`c` for which `c * δ > n` suffices, for all finite graphs and separately
for triangle-free and 5-cycle-free graphs. The minimum-degree hypothesis
is stated with an arbitrary lower bound `δ`.
-/

namespace OMA.S_mo_137652

def DegreeAtLeast {V : Type} (G : SimpleGraph V) (delta : ℕ) : Prop :=
  ∀ v, delta ≤ Nat.card {w // G.Adj v w}

def CommonNeighbors {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w

def NoCycleOfLength {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ u, ∀ p : G.Walk u u, p.IsCycle → p.length ≠ k

def ForcesCommonNeighbors (c : ℝ) (family : (V : Type) → SimpleGraph V → Prop) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (delta : ℕ),
    family V G → DegreeAtLeast G delta →
      (Fintype.card V : ℝ) < c * delta → CommonNeighbors G

theorem main :
    ∀ c : ℝ,
      (ForcesCommonNeighbors c (fun _ _ => True) ↔ c ≤ 2) ∧
      (ForcesCommonNeighbors c (fun _ G => NoCycleOfLength G 3) ↔ c ≤ 2) ∧
      (ForcesCommonNeighbors c (fun _ G => NoCycleOfLength G 5) ↔ c ≤ 2) := by
  sorry

end OMA.S_mo_137652
