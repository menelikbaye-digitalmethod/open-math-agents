import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℝ²,
    ∀ T' : Finset (S × S × S), δ * (n : ℝ) ^ 2 ≤ T'.card →
    T'.Nonempty ∧ 1 ≤ S.card

def H2 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree →
    F ≠ 0 ∧ 1 ≤ F.totalDegree

def H3 : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℝ, (pderiv 1 F).totalDegree ≤ F.totalDegree

def H4 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S : Finset ℝ², S.card ≤ n → 1 ≤ S.card →
  ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree → F.totalDegree ≤ d →
  F ≠ 0 → (pderiv 1 F).totalDegree ≤ F.totalDegree →
  (∀ p ∈ S, eval (fun i => p i) F = 0) →
  ∀ T : Finset (S × S × S), δ * (n : ℝ) ^ 2 ≤ T.card → T.Nonempty →
  (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
  (∀ t ∈ T, (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
    (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
  ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (r : ℝ) (α β γ f₁ f₂ f₃ : ℝ → ℝ), 0 < r ∧
  let I := Set.Ioo (-r) r
  ContinuousOn α I ∧ ContinuousOn β I ∧ ContinuousOn γ I ∧
  ContinuousOn f₁ I ∧ ContinuousOn f₂ I ∧ ContinuousOn f₃ I ∧
  Set.InjOn f₁ I ∧ Set.InjOn f₂ I ∧ Set.InjOn f₃ I ∧
  (∀ x ∈ I, α x < β x ∧ β x < γ x) ∧
  (∀ x ∈ I, eval (fun i => e.symm !₂[x, α x] i) F = 0 ∧
    eval (fun i => e.symm !₂[x, β x] i) F = 0 ∧ eval (fun i => e.symm !₂[x, γ x] i) F = 0) ∧
  (∀ L : AffineSubspace ℝ ℝ², ∀ a b q : ℝ², a ≠ b → a ∈ L → b ∈ L → q ∈ L →
    ∀ u ∈ I, ∀ v ∈ I, ∀ y ∈ I,
    ¬ ((a = !₂[u, α u] ∧ b = !₂[v, α v] ∧ (q = !₂[y, β y] ∨ q = !₂[y, γ y])) ∨
       (a = !₂[u, β u] ∧ b = !₂[v, β v] ∧ (q = !₂[y, α y] ∨ q = !₂[y, γ y])) ∨
       (a = !₂[u, γ u] ∧ b = !₂[v, γ v] ∧ (q = !₂[y, α y] ∨ q = !₂[y, β y])))) ∧
  (∀ u ∈ I, ∀ v ∈ I, ∀ w ∈ I,
    Collinear ℝ ({!₂[u, α u], !₂[v, β v], !₂[w, γ w]} : Set ℝ²) ↔ f₁ u + f₂ v + f₃ w = 0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2.H3 := by
  intro h1 h2 h3 h4 d δ hδ
  obtain ⟨N, hN⟩ := h4 d δ hδ
  refine ⟨max N 1, fun n hn S hSn F hFi hF2 hFd hFS hBez T hTcard hinj hT _ _ => ?_⟩
  obtain ⟨hTne, hS1⟩ := h1 δ hδ n (le_trans (le_max_right N 1) hn) S T hTcard
  obtain ⟨hF0, _⟩ := h2 F hFi hF2
  exact hN n (le_trans (le_max_left N 1) hn) S hSn hS1 F hFi hF2 hFd hF0 (h3 F) hFS T hTcard hTne hinj hT

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R3
