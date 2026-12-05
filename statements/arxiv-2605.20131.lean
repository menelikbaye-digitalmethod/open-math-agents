import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2605_20131

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
abbrev PolynomialFamily (n : ℕ) := Perm n → Perm n → Polynomial ℤ

noncomputable def inversionCount {n : ℕ} (w : Perm n) : ℕ :=
  (Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ w ij.2 < w ij.1).card

noncomputable def upperPrefixCount {n : ℕ} (w : Perm n) (i j : Fin n) : ℕ :=
  (Finset.univ.filter fun k : Fin n => k ≤ i ∧ j ≤ w k).card

def BruhatLE {n : ℕ} (u v : Perm n) : Prop :=
  ∀ i j : Fin n, upperPrefixCount u i j ≤ upperPrefixCount v i j

def RPolynomials {n : ℕ} (R : PolynomialFamily n) : Prop :=
  (∀ u, R u u = 1) ∧ (∀ u v, ¬ BruhatLE u v → R u v = 0) ∧
    ∀ (u v : Perm n) (i j : Fin n), j.val = i.val + 1 →
      let s : Perm n := Equiv.swap i j
      inversionCount (v * s) < inversionCount v →
        R u v = if inversionCount (u * s) < inversionCount u then R (u * s) (v * s)
          else Polynomial.X * R (u * s) (v * s) + (Polynomial.X - 1) * R u (v * s)

noncomputable def reverseAt (d : ℕ) (f : Polynomial ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (f.coeff i) * Polynomial.X ^ (d - i)

def KLPolynomials {n : ℕ} (R K : PolynomialFamily n) : Prop := by
  classical
  exact (∀ u, K u u = 1) ∧ (∀ u v, ¬ BruhatLE u v → K u v = 0) ∧
    ∀ u v, BruhatLE u v → u ≠ v →
      let d := inversionCount v - inversionCount u
      2 * (K u v).natDegree < d ∧
        reverseAt d (K u v) =
          ∑ z : Perm n, R u z * K z v

abbrev AdjacentWord (n : ℕ) := List (Fin n × Fin n)
abbrev ColorWord (n : ℕ) := Fin n → Fin n

def ReducedExpression {n : ℕ} (w : Perm n) (steps : AdjacentWord n) : Prop :=
  (∀ step ∈ steps, step.2.val = step.1.val + 1) ∧
    (steps.map fun step => Equiv.swap step.1 step.2).prod = w ∧
      steps.length = inversionCount w

noncomputable def heckeStep {n : ℕ} (step : Fin n × Fin n) :
    Matrix (ColorWord n) (ColorWord n) (Polynomial ℤ) := by
  classical
  exact fun target source =>
    let swapped := source ∘ Equiv.swap step.1 step.2
    if source step.1 = source step.2 then
      if target = source then Polynomial.X else 0
    else if source step.1 < source step.2 then
      if target = swapped then 1 else 0
    else
      (if target = swapped then Polynomial.X else 0) +
        (if target = source then Polynomial.X - 1 else 0)

def HasWeight {n : ℕ} (shape : Nat.Partition n) (word : ColorWord n) : Prop :=
  ∀ i : Fin n,
    (Finset.univ.filter fun j => word j = i).card =
      ((shape.parts.sort (· ≥ ·))[i.val]?.getD 0)

noncomputable def inducedTrivialTrace {n : ℕ} (shape : Nat.Partition n)
    (steps : AdjacentWord n) : Polynomial ℤ := by
  classical
  let action := (steps.map heckeStep).prod
  exact ∑ word : ColorWord n, if HasWeight shape word then action word word else 0

noncomputable def completeHomogeneous (alphabetSize degree : ℕ) :
    MvPolynomial (Fin alphabetSize) ℤ := by
  classical
  exact ∑ word : Fin degree → Fin alphabetSize,
    if Monotone word then ∏ i : Fin degree, MvPolynomial.X (word i) else 0

def MonomialWeights {n : ℕ} (shape : Nat.Partition n)
    (weights : Nat.Partition n →₀ ℤ) : Prop :=
  ∀ alphabetSize : ℕ,
    MvPolynomial.msymm (Fin alphabetSize) ℤ shape =
      weights.sum (fun part a =>
        MvPolynomial.C a * (part.parts.map (completeHomogeneous alphabetSize)).prod)

noncomputable def monomialEvaluation {n : ℕ} (K : PolynomialFamily n)
    (reduced : Perm n → AdjacentWord n) (weights : Nat.Partition n →₀ ℤ)
    (w : Perm n) : Polynomial ℤ :=
  ∑ u : Perm n, K u w *
    weights.sum (fun part a => Polynomial.C a * inducedTrivialTrace part (reduced u))

def PositiveUnimodalSupport (f : Polynomial ℤ) : Prop :=
  (∀ i : ℕ, 0 ≤ f.coeff i) ∧
    ∀ i j k : ℕ, i < j → j < k →
      f.coeff i ≠ 0 → f.coeff j ≠ 0 → f.coeff k ≠ 0 →
        min (f.coeff i) (f.coeff k) ≤ f.coeff j

/-- Haiman's Conjecture A for monomial characters of the full type A Hecke algebra. -/
theorem main :
    ∀ n : ℕ, ∃ (R K : PolynomialFamily n) (reduced : Perm n → AdjacentWord n),
      RPolynomials R ∧ KLPolynomials R K ∧ (∀ w, ReducedExpression w (reduced w)) ∧
        ∀ shape : Nat.Partition n, ∃ weights : Nat.Partition n →₀ ℤ,
          MonomialWeights shape weights ∧
            ∀ w : Perm n, PositiveUnimodalSupport (monomialEvaluation K reduced weights w) := by
  sorry

end OMA.S_arxiv_2605_20131
