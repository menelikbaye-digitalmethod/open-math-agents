import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1

/-!
# Middle-Pivot Star Bijection and Second-Coordinate Cherry Energy for `Erdos101.R1.H2.R1.H1.R1.H1`

We decompose `OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1.H1` via two unconditional
middle-coordinate invariants on line-injective collinear triples `T`:

1. `H1`: existence of a middle pivot `y₀ ∈ S` of degree `≥ δ |S|` whose
   first-coordinate projection is cardinality-preserving.
2. `H2`: middle-coordinate fiber cap `≤ |S|` and Cauchy–Schwarz cubic energy `≥ δ² |S|³`.
3. `H3`: surface-theorem chart extraction equipped with `H1` and `H2`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

/-- Middle-pivot linear star with bijective first-coordinate shadow. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),
      1 ≤ S.card →
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      δ * (S.card : ℝ) ^ 2 ≤ T.card →
      ∃ y₀ : S,
        δ * S.card ≤ (T.filter (fun e => e.2.1 = y₀)).card ∧
        ((T.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
          (T.filter (fun e => e.2.1 = y₀)).card

/-- Second-coordinate fiber cap and Cauchy–Schwarz cubic cherry energy on `T`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      δ * (S.card : ℝ) ^ 2 ≤ T.card →
      (∀ y : S, (T.filter (fun e => e.2.1 = y)).card ≤ S.card) ∧
      δ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) ^ 2

/-- Surface-theorem extraction equipped with middle-pivot star bijection and second-coordinate energy. -/
def H3 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S : Finset ℝ², S.card ≤ n →
  ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree → F.totalDegree ≤ d →
  (∀ p ∈ S, eval (fun i => p i) F = 0) →
  ∀ T : Finset (S × S × S), δ * (n : ℝ) ^ 2 ≤ T.card →
  (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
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

lemma nonempty_S_of_dense_T {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn1 : 1 ≤ n)
    {S : Finset ℝ²} {T : Finset (S × S × S)} (hT : δ * (n : ℝ) ^ 2 ≤ T.card) :
    1 ≤ S.card := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le (by positivity) hT
  obtain ⟨e₀, _⟩ := Finset.card_pos.mp (by exact_mod_cast hT_pos)
  exact Finset.card_pos.mpr ⟨e₀.1.1, e₀.1.2⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 d δ hδ
  obtain ⟨N₀, hN₀⟩ := h3 d δ hδ
  refine ⟨max 1 N₀, fun n hn S hSn F hF h2deg hd hvan T hT hinj hcol => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
  have hnN₀ : N₀ ≤ n := (le_max_right 1 N₀).trans hn
  have hS1 : 1 ≤ S.card := nonempty_S_of_dense_T hδ hn1 hT
  have hsnR : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
  have hTS : δ * (S.card : ℝ) ^ 2 ≤ T.card :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hsnR 2) hδ.le).trans hT
  have hpiv := h1 δ hδ S T hS1 hinj hTS
  obtain ⟨hcap, hch⟩ := h2 δ hδ S T hinj hTS
  exact hN₀ n hnN₀ S hSn F hF h2deg hd hvan T hT hinj hcol hpiv hcap hch

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3
