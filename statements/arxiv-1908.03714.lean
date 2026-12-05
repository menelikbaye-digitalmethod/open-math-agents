import Mathlib

/-!
# Eventual range projection for graph dimension data

Søren Eilers and Efren Ruiz, *Refined moves for structure-preserving isomorphism of
graph C*-algebras*, Lemma 3.4.2.
https://arxiv.org/abs/1908.03714

The projection onto the eventual range of a nonnegative integral matrix commutes
with right multiplication by every power, and its kernel component vanishes by
the power given by the matrix size. The projection sends integer rows into the
dimension group and nonnegative integer rows into its positive cone.
-/

namespace OMA.S_arxiv_1908_03714

open Matrix

abbrev Row (n : ℕ) := Fin n → ℚ

def rationalMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℚ := (Int.castRingHom ℚ).mapMatrix A

def eventualRange {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Submodule ℚ (Row n) :=
  ⨅ m : ℕ, LinearMap.range ((rationalMatrix A).vecMulLinear ^ m)

def eventualKernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Submodule ℚ (Row n) :=
  ⨆ m : ℕ, LinearMap.ker ((rationalMatrix A).vecMulLinear ^ m)

noncomputable def rangeProjection {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    Row n →ₗ[ℚ] Row n :=
  (eventualRange A).projection (eventualKernel A)
    (rationalMatrix A).vecMulLinear.isCompl_iSup_ker_pow_iInf_range_pow.symm

def dimensionGroup {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Set (Row n) :=
  {v | v ∈ eventualRange A ∧ ∃ (m : ℕ) (z : Fin n → ℤ),
    v ᵥ* rationalMatrix A ^ m = fun i => (z i : ℚ)}

def positiveCone {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Set (Row n) :=
  {v | v ∈ eventualRange A ∧ ∃ (m : ℕ) (z : Fin n → ℤ),
    (∀ i, 0 ≤ z i) ∧ v ᵥ* rationalMatrix A ^ m = fun i => (z i : ℚ)}

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), (∀ i j, 0 ≤ A i j) →
    let B := rationalMatrix A
    let π := rangeProjection A
    (∀ (v : Row n) (m : ℕ), π (v ᵥ* B ^ m) = π v ᵥ* B ^ m ∧
      (n ≤ m → v ᵥ* B ^ m = π v ᵥ* B ^ m)) ∧
    (∀ z : Fin n → ℤ, π (fun i => (z i : ℚ)) ∈ dimensionGroup A ∧
      ((∀ i, 0 ≤ z i) → π (fun i => (z i : ℚ)) ∈ positiveCone A)) := by
  sorry

end OMA.S_arxiv_1908_03714
