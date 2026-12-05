import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3
import Mathlib

/-!
# Counting triples with distinct first lines (`R1.H2.R1.H1.R1.H1.R3.H3.R1`)

`H1` is a counting lemma: if a family `T` of triples of points of `S` is injective under
`t ↦ line[t.1, t.2.1]`, then it is injective under `t ↦ (t.1, t.2.1)`, so `T.card ≤ S.card ^ 2`.

`H2` is the step with this bound for its triple family `T` as an additional premise
(together with the density assumption it forces the family to be genuinely quadratic in
`S.card`). The glue discharges the premise from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

/-- A family of triples with pairwise distinct first lines has at most `S.card ^ 2` members. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),
    (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
    T.card ≤ S.card ^ 2

/-- The step with the counting bound as a premise. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S : Finset ℝ², S.card ≤ n →
  ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree → F.totalDegree ≤ d →
  (∀ p ∈ S, eval (fun i => p i) F = 0) →
  ∀ T : Finset (S × S × S), δ * (n : ℝ) ^ 2 ≤ T.card →
  (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
  T.card ≤ S.card ^ 2 →
  (∀ t ∈ T, (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
    (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
  (∃ y₀ : S, δ * S.card ≤ (T.filter (fun e => e.2.1 = y₀)).card ∧
    ((T.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card = (T.filter (fun e => e.2.1 = y₀)).card) →
  (∀ y : S, (T.filter (fun e => e.2.1 = y)).card ≤ S.card) →
  δ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) ^ 2 →
  ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (r : ℝ) (α β γ f₁ f₂ f₃ : ℝ → ℝ), 0 < r ∧
  let I := Set.Ioo (-r) r
  ContinuousOn α I ∧ ContinuousOn β I ∧ ContinuousOn γ I ∧
  ContinuousOn f₁ I ∧ ContinuousOn f₂ I ∧ ContinuousOn f₃ I ∧
  Set.InjOn f₁ I ∧ Set.InjOn f₂ I ∧ Set.InjOn f₃ I ∧ (∀ x ∈ I, α x < β x ∧ β x < γ x) ∧
  (∀ x ∈ I, eval (fun i => e.symm !₂[x, α x] i) F = 0 ∧
    eval (fun i => e.symm !₂[x, β x] i) F = 0 ∧ eval (fun i => e.symm !₂[x, γ x] i) F = 0) ∧
  (∀ L : AffineSubspace ℝ ℝ², ∀ a b q : ℝ², a ≠ b → a ∈ L → b ∈ L → q ∈ L →
    ∀ u ∈ I, ∀ v ∈ I, ∀ y ∈ I,
    ¬ ((a = !₂[u, α u] ∧ b = !₂[v, α v] ∧ (q = !₂[y, β y] ∨ q = !₂[y, γ y])) ∨
       (a = !₂[u, β u] ∧ b = !₂[v, β v] ∧ (q = !₂[y, α y] ∨ q = !₂[y, γ y])) ∨
       (a = !₂[u, γ u] ∧ b = !₂[v, γ v] ∧ (q = !₂[y, α y] ∨ q = !₂[y, β y])))) ∧
  (∀ u ∈ I, ∀ v ∈ I, ∀ w ∈ I,
    Collinear ℝ ({!₂[u, α u], !₂[v, β v], !₂[w, γ w]} : Set ℝ²) ↔ f₁ u + f₂ v + f₃ w = 0)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3.H3 := by
  intro h1 h2 d δ hδ
  obtain ⟨N, hN⟩ := h2 d δ hδ
  exact ⟨N, fun n hn S hSn F hFi hF2 hFd hFS T hT hinj hprop hy0 hyS hsum =>
    hN n hn S hSn F hFi hF2 hFd hFS T hT hinj (h1 S T hinj) hprop hy0 hyS hsum⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R1
