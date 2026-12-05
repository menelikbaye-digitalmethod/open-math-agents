import OMAReductions.R_Erdos588_erdos_588_R1

-- Reduction Erdos588.erdos_588.R1.H1.R1 of step Erdos588.erdos_588.R1.H1 (Erdős Problem 588)
-- Credit: @MykhailoDmytriakha

/-!
# Extraction of a barycentric triple system, and the bounded-ratio core, for k-point lines

For a fixed `k ≥ 4`, the step asks, for a planar point set `S` with no `k + 1` points on a line
and at least `δ |S|²` lines through exactly `k` of its points, for a family `T` of at least
`η |S|²` collinear triples with barycentric coefficient functions `a`, `b`, `d` whose triangle
ratios `a x z * d x y / b y z` take at most `m` values.

* `H1` (the extraction, a lemma): such an `S` carries a family `T₀` of at least `η₀ |S|²`
  collinear triples of distinct points, one on each of that many `k`-point lines, in which
  every triple is determined by any two of its entries, together with coefficient functions
  with `a + b = 1`, `a • x + b • y = z` and `d = b / a` on every triple `(x, y, z)` of `T₀`.
  (Pick three of the `k` points on each line; the coefficients are the barycentric coordinates
  of the third point, and they are units because the three points are distinct.)
* `H2` (the open core): every such family `T₀` has a subfamily `T` of at least `η |S|²` triples
  whose triangle ratios lie in a set of at most `m` values, with `m` and `η` depending only on
  `k` and the density `η₀`.

k-point version of Erdos101.erdos_101.R2.H1.R3 (reductions/Erdos101.erdos_101.R2.H1.R3.lean, Apache-2.0,
credited there to its author; about 54% of the long lines are shared with it). Changes: four-point lines
become k-point lines (k ≥ 4); main follows the quantifier order of Erdos588.erdos_588.R1.H1.
-/

namespace OMA.R_Erdos588_erdos_588_R1_H1_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Filter Asymptotics
open scoped Classical

/-- Extraction of a linear-density triple system with barycentric coefficient functions. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ N₀ : ℕ,
    ∀ S : Finset ℝ², N₀ ≤ S.card → NonCollinearFor (k + 1) (S : Set ℝ²) →
    δ*(S.card : ℝ)^2 ≤ (linesWithPointsFor k (S : Set ℝ²)).ncard →
    ∃ T : Finset (S × S × S), ExplicitDisjoint T ∧ η₀*(S.card : ℝ)^2 ≤ T.card ∧
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) ∧
      (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor k (S : Set ℝ²)) ∧
    ∃ a b d : S → S → ℝˣ,
      ∀ e ∈ T, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2

/-- The open core: a dense barycentric triple system has a dense subsystem with boundedly many
triangle ratios. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ η₀ : ℝ, 0 < η₀ → ∃ m : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor (k + 1) (S : Set ℝ²) →
    ∀ T₀ : Finset (S × S × S), ExplicitDisjoint T₀ → η₀*(S.card : ℝ)^2 ≤ T₀.card →
      (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) →
      (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor k (S : Set ℝ²)) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T : Finset (S × S × S), T ⊆ T₀ ∧ η*(S.card : ℝ)^2 ≤ T.card ∧
      ∃ K : Finset ℝˣ, K.card ≤ m ∧ ∀ x y z, (∃ w, (x,y,w) ∈ T) →
        (∃ w, (x,w,z) ∈ T) → (∃ w, (w,y,z) ∈ T) → a x z * d x y / b y z ∈ K

theorem main : H1 → H2 → OMA.R_Erdos588_erdos_588_R1.H1 := by
  intro h1 h2 k hk δ hδ
  obtain ⟨η₀, hη₀, N₀, hH1⟩ := h1 k hk δ hδ
  obtain ⟨m, η, hη, N, hH2⟩ := h2 k hk η₀ hη₀
  refine ⟨m, η, hη, max N₀ N, fun S hS hNC hL => ?_⟩
  obtain ⟨T₀, hED, hcard, hinj, hel, a, b, d, habd⟩ :=
    hH1 S (le_trans (le_max_left _ _) hS) hNC hL
  obtain ⟨T, hsub, hTcard, K, hK, hKr⟩ :=
    hH2 S (le_trans (le_max_right _ _) hS) hNC T₀ hED hcard hinj hel a b d habd
  have hED' : ExplicitDisjoint T :=
    ⟨fun _ _ _ _ h h' => hED.inj₀ (hsub h) (hsub h'),
     fun _ _ _ _ h h' => hED.inj₁ (hsub h) (hsub h'),
     fun _ _ _ _ h h' => hED.inj₂ (hsub h) (hsub h')⟩
  exact ⟨T, hED', hTcard, hinj.mono (fun e he => hsub he), fun e he => hel e (hsub he),
    a, b, d, K, fun e he => habd e (hsub he), hK, hKr⟩

end OMA.R_Erdos588_erdos_588_R1_H1_R1
