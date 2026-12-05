import Mathlib

namespace OMA.S_mo_320947

abbrev Point (n : ℕ) := Fin n → ℝ

def radiusSq {n : ℕ} (p : Point n) : ℝ := ∑ j, (p j) ^ 2

def disk (n : ℕ) : Set (Point n) := {p | radiusSq p ≤ 1}

noncomputable def partialAt {n : ℕ} (u : Point n → ℝ) (j : Fin n) (p : Point n) : ℝ :=
  deriv (fun t => u (Function.update p j t)) (p j)

noncomputable def jac {n : ℕ} (f : Point n → Point n) (p : Point n) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => partialAt (fun q => f q i) j p

noncomputable def diskJac {n : ℕ} (w : Point n → Point n) (p : Point n) :
    Matrix (Fin n) (Fin n) ℝ := fun i j =>
  (fderivWithin ℝ (fun q => w q i) (disk n) p) (Pi.single j 1)

def DirichletData {n : ℕ} (f w : Point n → Point n) : Prop :=
  (∀ p ∈ disk n, ∀ i, AnalyticAt ℝ (fun q => f q i) p) ∧
  (∀ p ∈ disk n, 0 < (jac f p).det) ∧
  ContinuousOn w (disk n) ∧
  (∀ p, radiusSq p < 1 → ∀ i, ContDiffAt ℝ 2 (fun q => w q i) p ∧
    ∑ j, partialAt (partialAt (fun q => w q i) j) j p = 0) ∧
  ∀ p, radiusSq p = 1 → w p = f p

theorem main : ∀ (n : ℕ) (f w : Point n → Point n), DirichletData f w →
    (∀ p ∈ disk n, n - 1 ≤ (diskJac w p).rank) ∧
    (∀ p ∈ disk n, (diskJac w p).det = 0 →
      p ∈ closure {q | q ∈ disk n ∧ 0 < (diskJac w q).det} →
      n - 1 ≤ (diskJac w p).rank) := by sorry

end OMA.S_mo_320947
