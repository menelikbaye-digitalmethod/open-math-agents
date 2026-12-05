import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2609_27836

abbrev StateKernel (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
abbrev Path (m n : ℕ) := Fin (n + 1) → Fin m
abbrev Counts (m : ℕ) := Fin m → ℕ

def ReversibleKernel {m : ℕ} (P : StateKernel m) (π : Fin m → ℝ) : Prop :=
  (∀ i, 0 < π i) ∧ (∑ i, π i) = 1 ∧
    (∀ i j, 0 ≤ P i j) ∧
    (∀ i, (∑ j, P i j) = 1) ∧
    (∀ i j, π i * P i j = π j * P j i) ∧
    (∀ i j, ∃ k : ℕ, 0 < (P ^ k) i j)

def variance {α : Type*} [Fintype α] (p f : α → ℝ) : ℝ :=
  let mean := ∑ i, p i * f i
  ∑ i, p i * (f i - mean) ^ 2

noncomputable def baseGap {m : ℕ} (P : StateKernel m) (π : Fin m → ℝ) : ℝ :=
  sInf {a : ℝ | ∃ f : Fin m → ℝ, 0 < variance π f ∧
    a = (∑ i, ∑ j, π i * P i j * (f i - f j) ^ 2) / (2 * variance π f)}

def pathWeight {m n : ℕ} (P : StateKernel m) (π : Fin m → ℝ) (w : Path m n) : ℝ :=
  π (w 0) * ∏ i : Fin n, P (w i.castSucc) (w i.succ)

def occupation {m n : ℕ} (window : Fin n → Fin m) : Counts m :=
  fun i => (Finset.univ.filter fun j => window j = i).card

def windowVariance {m : ℕ} (n : ℕ) (P : StateKernel m) (π : Fin m → ℝ)
    (f : Counts m → ℝ) : ℝ :=
  variance (fun w : Path m n => pathWeight P π w)
    (fun w => f (occupation (fun i : Fin n => w i.castSucc)))

noncomputable def windowEnergy {m : ℕ} (n : ℕ) (P : StateKernel m) (π : Fin m → ℝ)
    (f : Counts m → ℝ) : ℝ :=
  (∑ w : Path m n, pathWeight P π w *
    (f (occupation (fun i : Fin n => w i.castSucc)) -
      f (occupation (fun i : Fin n => w i.succ))) ^ 2) / 2

noncomputable def projectedGap {m : ℕ} (n : ℕ) (P : StateKernel m) (π : Fin m → ℝ) : ℝ := by
  classical
  exact if ∃ f : Counts m → ℝ, 0 < windowVariance n P π f then
    sInf {a : ℝ | ∃ f : Counts m → ℝ, 0 < windowVariance n P π f ∧
      a = windowEnergy n P π f / windowVariance n P π f}
  else 1

def normalizedRatios (m : ℕ) : Set ℝ :=
  {a | ∃ (n : ℕ) (P : StateKernel m) (π : Fin m → ℝ), 2 ≤ n ∧
    ReversibleKernel P π ∧ a = (n : ℝ) * projectedGap n P π / baseGap P π}

noncomputable def upperBound : ℕ → ℝ
  | 0 => 1 / 4
  | r + 1 =>
    let a := upperBound r
    a * (1 - a)

/-- Optimal state-space order of the sliding-window normalized spectral gap. -/
theorem main :
    (∀ m : ℕ, 2 ≤ m → ∃ c : ℝ, IsGLB (normalizedRatios m) c ∧
      1 / (1080 * (m : ℝ)) ≤ c ∧ c ≤ upperBound (m - 2) ∧
      upperBound (m - 2) ≤ 1 / ((m : ℝ) + 2)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
      |(upperBound (m - 2))⁻¹ - (m : ℝ) - Real.log (m : ℝ)| ≤ C) ∧
    IsGLB (normalizedRatios 2) (1 / 4 : ℝ) := by
  sorry

end OMA.S_arxiv_2609_27836
