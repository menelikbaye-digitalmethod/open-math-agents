import Mathlib
/-! # LASSO rate under a restricted eigenvalue condition
https://mathoverflow.net/questions/448571

The noise scale is for the score of the unhalved squared loss: we assume a two-sided sub-Gaussian tail for each coordinate of `2 Xᵀ ε / n`.
-/
namespace OMA.S_mo_448571
open MeasureTheory
open scoped BigOperators
abbrev V (d : ℕ) := Fin d → ℝ
def fit {n d} (X : Matrix (Fin n) (Fin d) ℝ) (b : V d) (i : Fin n) := ∑ j, X i j * b j
noncomputable def score {n d} (X : Matrix (Fin n) (Fin d) ℝ) (e : V n) (j : Fin d) := (2 / n) * ∑ i, X i j * e i
def sumSq {d} (b : V d) := ∑ i, b i ^ 2
def mass {d} (s : Finset (Fin d)) (b : V d) := ∑ j ∈ s, |b j|
noncomputable def loss {n d} (X : Matrix (Fin n) (Fin d) ℝ) (y : V n) (l : ℝ) (b : V d) := sumSq (y - fit X b) / n + l * mass Finset.univ b

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (X : Matrix (Fin n) (Fin d) ℝ) (b : V d) (e : Ω → V n) (hat : Ω → V d) (σ δ γ : ℝ), 0 < σ → 0 < δ → δ < 1 → 0 < γ → Measurable hat →
 (∀ j, Measurable (fun w => score X (e w) j)) →
 (∀ j (u : ℝ), 0 < u → P.real {w | σ * Real.sqrt (2*u/n) < |score X (e w) j|} ≤ 2 * Real.exp (-u)) →
 let A := Finset.univ.filter (fun j => b j ≠ 0)
 let L := Real.log (2*d/δ)
 let lam := 2*σ*Real.sqrt (2*L/n)
 (∀ v : V d, mass Aᶜ v ≤ 3 * mass A v → γ * sumSq v ≤ sumSq (fit X v) / n) →
 (∀ w z, loss X (fit X b + e w) lam (hat w) ≤ loss X (fit X b + e w) lam z) →
 1-δ ≤ P.real {w | Real.sqrt (sumSq (hat w - b)) ≤ 6/γ * Real.sqrt (2*L) * σ * Real.sqrt (A.card/n : ℝ)} := by sorry
end OMA.S_mo_448571
