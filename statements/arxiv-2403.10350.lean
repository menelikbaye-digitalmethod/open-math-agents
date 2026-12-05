import Mathlib

/-!
# Lattice points in translated cones

Aksentijević, Aleksić and Pilipović, "On the product of periodic distributions.
Product in shift-invariant spaces", Remark 2 after Theorem 7.
https://arxiv.org/abs/2403.10350

The conjectured exponent in Theorem 7(a) is the ambient dimension. A cone
consists of nonzero vectors and is invariant under positive dilation.
The finite set in the conclusion represents the lattice intersection whose
cardinality is bounded in Theorem 7(a).
-/

namespace OMA.S_arxiv_2403_10350

def IsCone {d : ℕ} (K : Set (Fin d → ℝ)) : Prop :=
  (0 : Fin d → ℝ) ∉ K ∧ ∀ x ∈ K, ∀ r : ℝ, 0 < r → r • x ∈ K

def latticeVector {d : ℕ} (n : Fin d → ℤ) : Fin d → ℝ :=
  fun i => (n i : ℝ)

noncomputable def euclideanLength {d : ℕ} (n : Fin d → ℤ) : ℝ :=
  Real.sqrt (∑ i, (n i : ℝ) ^ 2)

theorem main :
    ∀ (d : ℕ), 3 ≤ d →
      ∀ (K L : Set (Fin d → ℝ)), IsCone K → IsCone L →
        (∀ x ∈ K, -x ∉ L) →
        ∃ C : ℝ, 0 < C ∧ ∀ n : Fin d → ℤ,
          ∃ s : Finset (Fin d → ℤ),
            (∀ k, k ∈ s ↔ latticeVector (n - k) ∈ K ∧ latticeVector k ∈ L) ∧
            (s.card : ℝ) ≤ C * euclideanLength n ^ d := by
  sorry

end OMA.S_arxiv_2403_10350
