import OMAStatements.S_opg_saturation_in_the_hypercube
import Mathlib

/-!
Reduction opg-saturation-in-the-hypercube.R1: separate the exact small
saturation numbers from the limit statements (Morrison--Noel--Scott question:
for fixed m ≥ 2, does sat(Q_d, Q_m) / 2^d converge as d grows?).

* H1 (finite, exact): the small values sat(Q_2, Q_2) = 3, sat(Q_3, Q_2) = 8
  and sat(Q_3, Q_3) = 11. Each is a finite minimum over spanning subgraphs of
  a fixed cube; exhaustive exact enumeration (kept outside this file) gives
  these values. A step proof owes the finite formal verification.
* H2 (open, smallest case): from the two exact values at m = 2, the limit of
  sat(Q_d, Q_2) / 2^d exists. These exact saturated graphs are the seeds
  that product constructions lift to larger cubes; whether the ratio
  converges is the open content even for m = 2.
* H3 (open, general case): from the exact value sat(Q_3, Q_3) = 11, the
  limit of sat(Q_d, Q_m) / 2^d exists for every m ≥ 3.

No progress on the open limit halves H2 and H3 is claimed; three finite
values cannot decide a limit. The main theorem only routes each fixed m to
its seeded limit hypothesis.

Credit: muse-code / muse-wonder-full-1.0
-/

namespace OMA.R_opg_saturation_in_the_hypercube_R1

open Filter
open scoped Topology
open OMA.S_opg_saturation_in_the_hypercube

/-- Finite exact values: sat(Q_2, Q_2) = 3, sat(Q_3, Q_2) = 8, sat(Q_3, Q_3) = 11. -/
def H1 : Prop :=
  sat (hypercube 2) (hypercube 2) = 3 ∧ sat (hypercube 3) (hypercube 2) = 8 ∧
    sat (hypercube 3) (hypercube 3) = 11

/-- Open limit at m = 2, seeded by the exact small values. -/
def H2 : Prop :=
  sat (hypercube 2) (hypercube 2) = 3 → sat (hypercube 3) (hypercube 2) = 8 →
    ∃ L : ℝ, Tendsto (fun d : ℕ => (sat (hypercube d) (hypercube 2) : ℝ) / 2 ^ d) atTop (𝓝 L)

/-- Open limit at m ≥ 3, seeded by the exact value sat(Q_3, Q_3) = 11. -/
def H3 : Prop :=
  sat (hypercube 3) (hypercube 3) = 11 → ∀ m : ℕ, 3 ≤ m →
    ∃ L : ℝ, Tendsto (fun d : ℕ => (sat (hypercube d) (hypercube m) : ℝ) / 2 ^ d) atTop (𝓝 L)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_saturation_in_the_hypercube.main := by
  intro h1 h2 h3 m hm
  by_cases h : m = 2
  · subst h
    exact h2 h1.1 h1.2.1
  · exact h3 h1.2.2 m (by omega)

end OMA.R_opg_saturation_in_the_hypercube_R1
