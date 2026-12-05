import Mathlib

namespace OMA.S_arxiv_1809_10938

open scoped BigOperators

/-- Coordinates of the tensor product in the standard basis. -/
abbrev Tensor {d : ℕ} (n : Fin d → ℕ) :=
  (∀ i : Fin d, Fin (n i)) → ZMod 2

abbrev Factors {d : ℕ} (n : Fin d → ℕ) :=
  ∀ i : Fin d, Fin (n i) → ZMod 2

/-- The coordinates of a pure tensor of the given vectors. -/
def pureTensor {d : ℕ} {n : Fin d → ℕ} (u : Factors n) : Tensor n :=
  fun j => ∏ i, u i (j i)

/-- The conditional probability is expressed by counting successful
pairs of a point of `A` and a tuple of nonzero vectors. -/
def ClosedAt {d : ℕ} {n : Fin d → ℕ} (A : Set (Tensor n)) (η : ℝ) : Prop :=
  let U : Set (Factors n) := {u | ∀ i, u i ≠ 0}
  A.Nonempty ∧
    η * (A.ncard : ℝ) * (U.ncard : ℝ) ≤
      ({p : Tensor n × Factors n |
        p.1 ∈ A ∧ p.2 ∈ U ∧ p.1 + pureTensor p.2 ∈ A}.ncard : ℝ)

abbrev PartialIndex {d : ℕ} (n : Fin d → ℕ) (I : Finset (Fin d)) :=
  ∀ i : {i : Fin d // i ∈ I}, Fin (n i)

abbrev PartialTensor {d : ℕ} (n : Fin d → ℕ) (I : Finset (Fin d)) :=
  PartialIndex n I → ZMod 2

/-- Fix the complementary coordinates to obtain a tensor on `I`. -/
def slice {d : ℕ} {n : Fin d → ℕ} (I : Finset (Fin d))
    (a : Tensor n) (b : PartialIndex n Iᶜ) : PartialTensor n I :=
  fun j => a (fun i =>
    if h : i ∈ I then j ⟨i, h⟩ else b ⟨i, Finset.mem_compl.mpr h⟩)

/-- The condition that every slice on `I` lies in `H I` describes
`H I ⊗ F₂^(Iᶜ)` in the standard basis. -/
def IsSimple {d : ℕ} {n : Fin d → ℕ} (C : Set (Tensor n)) (k : ℕ) : Prop :=
  ∃ (t : Tensor n) (H : ∀ I : Finset (Fin d), Submodule (ZMod 2) (PartialTensor n I)),
    (∀ I, I.Nonempty → Module.finrank (ZMod 2) (PartialTensor n I ⧸ H I) ≤ k) ∧
    C = {a | ∀ I, I.Nonempty → ∀ b, slice I (a - t) b ∈ H I}

/-- Conjecture 1.4 of Gowers and Janzer.
Source: https://arxiv.org/html/1809.10938 -/
theorem main :
    ∀ (η : ℝ), 0 < η → ∀ (d : ℕ), 0 < d →
      ∃ (k : ℕ) (ρ : ℝ), 0 < ρ ∧
        ∀ (n : Fin d → ℕ), (∀ i, 0 < n i) →
          ∀ A : Set (Tensor n), ClosedAt A η →
            ∃ C : Set (Tensor n), IsSimple C k ∧
              ρ * (C.ncard : ℝ) ≤ ((A ∩ C).ncard : ℝ) := by
  sorry

end OMA.S_arxiv_1809_10938
