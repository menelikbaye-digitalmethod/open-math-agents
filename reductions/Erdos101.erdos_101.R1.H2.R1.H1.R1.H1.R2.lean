import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1

/-!
# First-Coordinate Cherry Energy and Univariate Bézout Restriction for `Erdos101.R1.H2.R1.H1.R1.H1`

We decompose the surface-theorem extraction step `OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1.H1`
via two unconditional algebraic-geometric and combinatorial invariants:

1. `H1`: line-injectivity caps every first-coordinate fiber at `|S|` and yields
   at least `δ² |S|³` squared first-coordinate degrees.
2. `H2`: univariate Bézout restriction bounds roots along any parameterized line
   not contained in `F = 0` by `d`.
3. `H3`: surface-theorem chart extraction equipped with `H1` and `H2`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

/-- First-coordinate fiber cap and Cauchy–Schwarz cubic cherry energy on line-injective `T`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      δ * (S.card : ℝ) ^ 2 ≤ T.card →
      (∀ x : S, (T.filter (fun e => e.1 = x)).card ≤ S.card) ∧
      δ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2

/-- Univariate Bézout root bound along any parameterized line not contained in `F = 0`. -/
def H2 : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
    ∀ (p₀ v : ℝ²) (t₀ : ℝ),
      MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
      ∀ R : Finset ℝ,
        (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d

/-- Surface-theorem extraction equipped with first-coordinate cherry energy and univariate Bézout. -/
def H3 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S : Finset ℝ², S.card ≤ n →
  ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree → F.totalDegree ≤ d →
  (∀ p ∈ S, eval (fun i => p i) F = 0) →
  (∀ (p₀ v : ℝ²) (t₀ : ℝ), eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
    ∀ R : Finset ℝ, (R.filter (fun t : ℝ => eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ∀ T : Finset (S × S × S), δ * (n : ℝ) ^ 2 ≤ T.card →
  (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
  (∀ t ∈ T, (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
    (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
  (∀ x : S, (T.filter (fun e => e.1 = x)).card ≤ S.card) →
  δ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2 →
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

lemma card_sq_bound {δ : ℝ} (hδ : 0 < δ) {s n t : ℕ} (hsn : s ≤ n)
    (ht : δ * (n : ℝ) ^ 2 ≤ t) : δ * (s : ℝ) ^ 2 ≤ t := by
  have hsnR : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
  have hsq : (s : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg s) hsnR 2
  exact (mul_le_mul_of_nonneg_left hsq hδ.le).trans ht

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 d δ hδ
  obtain ⟨N, hN⟩ := h3 d δ hδ
  refine ⟨N, fun n hn S hSn F hF h2deg hd hvan T hT hinj hcol => ?_⟩
  obtain ⟨hcap, hch⟩ := h1 δ hδ S T hinj (card_sq_bound hδ hSn hT)
  exact hN n hn S hSn F hF h2deg hd hvan (h2 d F hd) T hT hinj hcol hcap hch

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2
