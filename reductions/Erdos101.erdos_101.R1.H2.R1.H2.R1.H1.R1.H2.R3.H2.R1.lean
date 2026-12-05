import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R3
import Mathlib

/-!
# Counting triples with distinct first lines (`R1.H2.R1.H2.R1.H1.R1.H2.R3.H2.R1`)

`H1` is a counting lemma: if a family `T` of triples of points of `S` is injective under
`t ↦ line[t.1, t.2.1]`, then it is injective under `t ↦ (t.1, t.2.1)`, so `T.card ≤ S.card ^ 2`.

`H2` is the step `R1.H2.R1.H2.R1.H1.R1.H2.R3.H2` with the statement of `H1` as an additional leading premise; this is the
counting fact the step's line and point families need. `main` applies `H2` to the proof of `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical Polynomial

/-- A family of triples with pairwise distinct first lines has at most `S.card ^ 2` members. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),
    (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
    T.card ≤ S.card ^ 2

/-- The step with the counting fact of `H1` as a leading premise. -/
def H2 : Prop :=
  (∀ (S : Finset ℝ²) (T : Finset (S × S × S)),
      (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
      T.card ≤ S.card ^ 2) →
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset ℝ², S.card ≤ n →
  ∀ F G H : MvPolynomial (Fin 2) ℝ, Irreducible F → Irreducible G → Irreducible H →
  2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
  F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
  ∀ T : Finset (S × S × S), δ * (n : ℝ)^2 ≤ T.card →
  (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
  (∀ t ∈ T, eval (fun i => (t.1 : ℝ²) i) F = 0 ∧ eval (fun i => (t.2.1 : ℝ²) i) G = 0 ∧
    eval (fun i => (t.2.2 : ℝ²) i) H = 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧
    (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
    (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 1 ∧
    (t.1 : ℝ²) 0 - (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 0 - (t.2.1 : ℝ²) 1 ∧
    Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
  ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (r : ℝ) (α β γ f₁ f₂ f₃ : ℝ → ℝ), 0 < r ∧
  let I := Set.Ioo (-r) r
  ContinuousOn α I ∧ ContinuousOn β I ∧ ContinuousOn γ I ∧
  ContinuousOn f₁ I ∧ ContinuousOn f₂ I ∧ ContinuousOn f₃ I ∧
  Set.InjOn f₁ I ∧ Set.InjOn f₂ I ∧ Set.InjOn f₃ I ∧ (∀ x ∈ I, α x < β x ∧ β x < γ x) ∧
  (∀ x ∈ I, eval (fun i => e.symm !₂[x, α x] i) F = 0 ∧
    eval (fun i => e.symm !₂[x, β x] i) G = 0 ∧ eval (fun i => e.symm !₂[x, γ x] i) H = 0) ∧
  (∀ L : AffineSubspace ℝ ℝ², ∀ p₁ p₂ q : ℝ², p₁ ≠ p₂ → p₁ ∈ L → p₂ ∈ L → q ∈ L →
    ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ y ∈ I,
      ¬ ((p₁ = !₂[x₁, α x₁] ∧ p₂ = !₂[x₂, α x₂] ∧ (q = !₂[y, β y] ∨ q = !₂[y, γ y])) ∨
         (p₁ = !₂[x₁, β x₁] ∧ p₂ = !₂[x₂, β x₂] ∧ (q = !₂[y, α y] ∨ q = !₂[y, γ y])) ∨
         (p₁ = !₂[x₁, γ x₁] ∧ p₂ = !₂[x₂, γ x₂] ∧ (q = !₂[y, α y] ∨ q = !₂[y, β y])))) ∧
  (∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ x₃ ∈ I,
    Collinear ℝ ({!₂[x₁, α x₁], !₂[x₂, β x₂], !₂[x₃, γ x₃]} : Set ℝ²) ↔ f₁ x₁ + f₂ x₂ + f₃ x₃ = 0)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R3.H2 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R3.H2
  exact h2 h1

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1
