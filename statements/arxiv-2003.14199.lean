import Mathlib

/-!
# Equivalence of the centralized and consensus lane-change problems

Alexander Katriniok, *Nonconvex Consensus ADMM for Cooperative Lane Change
Maneuvers of Connected Automated Vehicles*, Section 4.1, equations (14)–(15).
https://arxiv.org/abs/2003.14199

Introducing one auxiliary path coordinate per agent and prediction step
preserves the extended objective and gives a correspondence of minimizers.
Position is the first component of each augmented state and control vector.
The local costs include the constraint indicators in (12).
-/

namespace OMA.S_arxiv_2003_14199

abbrev Trajectory (agents horizon : ℕ) := Fin agents → Fin horizon → Fin 6 → ℝ

abbrev Positions (agents horizon : ℕ) := Fin agents → Fin horizon → ℝ

def positions {A N : ℕ} (x : Trajectory A N) : Positions A N := fun i j => x i j 0

noncomputable def headwayCost {A N : ℕ} (pred : Fin A → Finset (Fin A))
    (distance : ℝ) (z : Positions A N) : ENNReal := by
  classical
  exact ∑ j : Fin N, ∑ i : Fin A, ∑ l ∈ pred i,
    if distance ≤ z l j - z i j then 0 else ⊤

theorem main :
    ∀ {A N : ℕ} (box : Set (Trajectory A N)) (pred : Fin A → Finset (Fin A))
      (distance : ℝ) (localCost : Fin A → (Fin N → Fin 6 → ℝ) → ENNReal),
    let central := fun x : Trajectory A N =>
      headwayCost pred distance (positions x) + ∑ i, localCost i (x i)
    let consensus := fun p : Trajectory A N × Positions A N =>
      headwayCost pred distance p.2 + ∑ i, localCost i (p.1 i)
    let feasible := {p : Trajectory A N × Positions A N | p.1 ∈ box ∧ positions p.1 = p.2}
    ∀ x : Trajectory A N,
      central x = consensus (x, positions x) ∧
      (x ∈ box ∧ IsMinOn central box x ↔
        (x, positions x) ∈ feasible ∧ IsMinOn consensus feasible (x, positions x)) := by
  sorry

end OMA.S_arxiv_2003_14199
