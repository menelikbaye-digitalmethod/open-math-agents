import OMAReductions.R_Erdos910_erdos_910_parts_ii_R1
import Mathlib

/-! Reduction Erdos910.erdos_910.parts.ii.R1.H2.R1 of step Erdos910.erdos_910.parts.ii.R1.H2.

H2 has two cases: `n ≤ 1`, where the hypothesis `1 < smallInductiveDimension X` is
mathematically impossible but the vacuity is not yet available in Mathlib (no dimension
bound for subsets of Euclidean spaces was proved there), and `2 ≤ n` with empty interior,
which is exactly Erdős's open question for connected sets of dimension greater than one.

H1 isolates the first case as a genuine, provable lemma: every subset of a Euclidean space
of dimension at most one has small inductive dimension at most one (balls of the ambient
space cut out a basis whose frontiers lie in a two-point sphere, hence finite discrete
subspaces with a clopen basis). H2 states the open core without the vacuous branch, so the
remaining step says exactly Erdős's question. -/

namespace OMA.R_Erdos910_erdos_910_parts_ii_R1_H2_R1

open scoped Cardinal

/-- The vacuity of the `n ≤ 1` branch: every subset of a Euclidean space of dimension
at most one has small inductive dimension at most one. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), n ≤ 1 →
    smallInductiveDimension X ≤ 1

/-- The open core: connected sets of dimension greater than one with empty interior,
Erdős's original question. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X →
    1 < smallInductiveDimension X → 2 ≤ n → ¬ (interior X).Nonempty →
      𝔠 < Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) |
        Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial}

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_ii_R1.H2 := by
  intro h1 h2 n X hX hd hni
  by_cases h2n : 2 ≤ n
  · exact h2 n X hX hd h2n (fun hi => absurd ⟨h2n, hi⟩ hni)
  · exact absurd hd (not_lt.mpr (h1 n X (by omega)))

end OMA.R_Erdos910_erdos_910_parts_ii_R1_H2_R1
