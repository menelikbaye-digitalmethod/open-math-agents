import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Counting triples with distinct first lines (`Erdos101.R1.H2.R1.H1.R1.H1.R1.H2.R2`)

`H1` is a counting lemma: if a family `T` of triples of points of `S` is injective under
`t ↦ line[t.1, t.2.1]`, then it is injective under `t ↦ (t.1, t.2.1)`, so `T.card ≤ S.card ^ 2`.

`H2` is the step with this bound for the family `T'` as an additional premise (together with
`δ * n ^ 2 ≤ T'.card` it says the triple family is genuinely quadratic in `S.card`, and forces
`δ * n ^ 2 ≤ S.card ^ 2`). The glue discharges the premise from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical Polynomial

/-- A family of triples with pairwise distinct first lines has at most `S.card ^ 2` members. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),
    (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
    T.card ≤ S.card ^ 2

/-- The step with the quadratic bound on the triple family as a premise. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∀ T' : Finset (S × S × S), δ * (n : ℝ) ^ 2 ≤ T'.card →
          (T' : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
          T'.card ≤ S.card ^ 2 →
          (∀ t ∈ T', (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
            (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
            Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²) ∧
            eval (fun i => (t.1 : ℝ²) i) (pderiv 1 F) ≠ 0 ∧
            eval (fun i => (t.2.1 : ℝ²) i) (pderiv 1 F) ≠ 0 ∧
            eval (fun i => (t.2.2 : ℝ²) i) (pderiv 1 F) ≠ 0) →
          ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (r : ℝ) (α β γ f₁ f₂ f₃ : ℝ → ℝ),
            0 < r ∧
            let I := Set.Ioo (-r) r
            ContinuousOn α I ∧ ContinuousOn β I ∧ ContinuousOn γ I ∧
            ContinuousOn f₁ I ∧ ContinuousOn f₂ I ∧ ContinuousOn f₃ I ∧
            Set.InjOn f₁ I ∧ Set.InjOn f₂ I ∧ Set.InjOn f₃ I ∧
            (∀ x ∈ I, α x < β x ∧ β x < γ x) ∧
            (∀ x ∈ I,
              eval (fun i => e.symm !₂[x, α x] i) F = 0 ∧
              eval (fun i => e.symm !₂[x, β x] i) F = 0 ∧
              eval (fun i => e.symm !₂[x, γ x] i) F = 0) ∧
            (∀ L : AffineSubspace ℝ ℝ², ∀ p₁ p₂ q : ℝ², p₁ ≠ p₂ → p₁ ∈ L → p₂ ∈ L → q ∈ L →
              ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ y ∈ I,
                ¬ ((p₁ = !₂[x₁, α x₁] ∧ p₂ = !₂[x₂, α x₂] ∧ (q = !₂[y, β y] ∨ q = !₂[y, γ y])) ∨
                   (p₁ = !₂[x₁, β x₁] ∧ p₂ = !₂[x₂, β x₂] ∧ (q = !₂[y, α y] ∨ q = !₂[y, γ y])) ∨
                   (p₁ = !₂[x₁, γ x₁] ∧ p₂ = !₂[x₂, γ x₂] ∧ (q = !₂[y, α y] ∨ q = !₂[y, β y])))) ∧
            (∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ x₃ ∈ I,
              Collinear ℝ ({!₂[x₁, α x₁], !₂[x₂, β x₂], !₂[x₃, γ x₃]} : Set ℝ²) ↔
                f₁ x₁ + f₂ x₂ + f₃ x₃ = 0)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 d δ hδ
  obtain ⟨N, hN⟩ := h2 d δ hδ
  exact ⟨N, fun n hn S hSn F hFi hF2 hFd hFS T' hT hinj hprop =>
    hN n hn S hSn F hFi hF2 hFd hFS T' hT hinj (h1 S T' hinj) hprop⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R2
