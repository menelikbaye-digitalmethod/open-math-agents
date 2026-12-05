import Mathlib
/-! # Random walk on ℝ with sticky origin
https://mathoverflow.net/questions/313378

Compute both tails and the mass at zero by integration against finite products of the specified input densities. The three coordinates refer to Z,N,P respectively. -/
namespace OMA.S_mo_313378
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
abbrev I (n : ℕ) := Fin n × Fin 3
def step (x z m p : ℝ) := if x = 0 then z else if x < 0 then min (x+m) 0 else max (x+p) 0
def pos : (n : ℕ) → (I n → ℝ) → ℝ
| 0, _ => 0
| n+1, u => step (pos n (fun i => u (i.1.castSucc,i.2))) (u (Fin.last n,0)) (u (Fin.last n,1)) (u (Fin.last n,2))
def walk {Ω : Type} (X : ℕ × Fin 3 → Ω → ℝ) : ℕ → Ω → ℝ
| 0, _ => 0
| n+1, w => step (walk X n w) (X (n,0) w) (X (n,1) w) (X (n,2) w)
def paths (f : Fin 3 → ℝ → ℝ≥0∞) (n : ℕ) : Measure (I n → ℝ) := Measure.pi fun i => volume.withDensity (f i.2)
theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
 (X : ℕ × Fin 3 → Ω → ℝ) (f : Fin 3 → ℝ → ℝ≥0∞), (∀ j, Measurable (f j)) → (∀ i, Measurable (X i)) → iIndepFun X μ → (∀ i, μ.map (X i) = volume.withDensity (f i.2)) → ∀ n,
 let x := fun u : I (n+1) → ℝ => pos n (fun i => u (i.1.castSucc,i.2))
 let a := fun (u : I (n+1) → ℝ) (j : Fin 3) => u (Fin.last n,j)
 (∀ t : ℝ, 0 < t → μ {w | t < walk X (n+1) w} = paths f (n+1) {u | (x u = 0 ∧ t < a u 0) ∨ (0 < x u ∧ t < x u + a u 2)}) ∧
 (∀ t : ℝ, t < 0 → μ {w | walk X (n+1) w < t} = paths f (n+1) {u | (x u = 0 ∧ a u 0 < t) ∨ (x u < 0 ∧ x u + a u 1 < t)}) ∧
 μ {w | walk X (n+1) w = 0} = paths f (n+1) {u | (x u = 0 ∧ a u 0 = 0) ∨ (x u < 0 ∧ 0 ≤ x u + a u 1) ∨ (0 < x u ∧ x u + a u 2 ≤ 0)} := by sorry
end
end OMA.S_mo_313378
