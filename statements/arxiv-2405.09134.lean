import Mathlib

/-!
# Contractibility of the integer-lattice Rips complex at scale at least n

Source: https://arxiv.org/html/2405.09134, Sections 1 and 6.
The lattice metric is the Manhattan distance. The closed Rips complex
realization uses nonnegative barycentric coordinates of finite support
with sum one on a simplex of diameter at most r. Its weak topology is the
final topology of the inclusions of the finite simplices, each with its
ordinary finite-dimensional topology.
-/

namespace OMA.S_arxiv_2405_09134

open scoped BigOperators

abbrev Lattice (n : ℕ) := Fin n → ℤ

def l1Distance {n : ℕ} (x y : Lattice n) : ℕ :=
  ∑ i, (x i - y i).natAbs

def Small {n : ℕ} (r : ℝ) (s : Finset (Lattice n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, (l1Distance x y : ℝ) ≤ r

abbrev Realization (n : ℕ) (r : ℝ) :=
  {p : Lattice n → ℝ // ∃ s : Finset (Lattice n), Small r s ∧
    (∀ x ∉ s, p x = 0) ∧ (∀ x ∈ s, 0 ≤ p x) ∧ ∑ x ∈ s, p x = 1}

abbrev FaceRealization {n : ℕ} {r : ℝ} (s : Finset (Lattice n)) :=
  {p : Realization n r // ∀ x ∉ s, p.val x = 0}

abbrev weakTopology (n : ℕ) (r : ℝ) : TopologicalSpace (Realization n r) :=
  ⨆ s : {s : Finset (Lattice n) // Small r s},
    TopologicalSpace.coinduced (Subtype.val : FaceRealization (r := r) s.val → Realization n r)
      inferInstance

theorem main :
    ∀ (n : ℕ) (r : ℝ), 0 < n → (n : ℝ) ≤ r →
      @ContractibleSpace (Realization n r) (weakTopology n r) := by
  sorry

end OMA.S_arxiv_2405_09134
