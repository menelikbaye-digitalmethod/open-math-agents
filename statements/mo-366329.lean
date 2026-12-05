import Mathlib
/-! # Computing the infinite dimensional Lebesgue measure of cubes
https://mathoverflow.net/questions/366329 -/
namespace OMA.S_mo_366329
open Set MeasureTheory
abbrev Seq := ℕ → ℝ
def I := Icc (-(1/2 : ℝ)) (1/2)
def box (J : ℕ → Set ℝ) : Set Seq := {x | ∀ k, x k ∈ J k}
def cyl (m : ℕ) (A : ℕ → Set ℝ) := box (fun k => if k < m then A k else I)
def bound (n k : ℕ) : Set ℝ := if k < n then Icc (-(n : ℝ)) n else I
noncomputable def stage (J : ℕ → Set ℝ) (n m : ℕ) := cyl (n+m) (fun k => J k ∩ bound n k)
theorem main : ∀ (μ : Measure Seq) (J : ℕ → Set ℝ), (∀ k, MeasurableSet (J k)) →
    μ (⋃ n, cyl n (fun _ => univ))ᶜ = 0 →
    (∀ m (A : ℕ → Set ℝ), (∀ k, MeasurableSet (A k)) → μ (cyl m A) = ∏ k ∈ Finset.range m, volume (A k)) →
    μ (box J) = ⨆ n : ℕ, ⨅ m : ℕ, ∏ k ∈ Finset.range (n+m), volume (J k ∩ bound n k) := by sorry
end OMA.S_mo_366329
