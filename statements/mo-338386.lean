import Mathlib

/-!
# Vietoris-Rips complexes of a uniformly discrete coarsely dense subset of Euclidean space

Source: https://mathoverflow.net/questions/338386
-- Credit: @max-otc

Claim (the asker's conjectural hope): let `K` be an infinite countable subset of a Euclidean
space `E` such that every point of `E` is within distance 1 of some point of `K`, and such that
`K` is uniformly discrete (distinct points of `K` are at distance at least some `r > 0`).
Then the homology of the Vietoris-Rips complex of `K` stabilizes for large `δ`, and the limit is
the homology of `E`: `ℤ` in degree 0 and trivial in every degree greater than 0.

Conventions: `E = EuclideanSpace ℝ (Fin d)`. The Vietoris-Rips complex `Rips_δ(K)` has as
simplices the finite sets of points of `K` with pairwise distances `≤ δ`. Its homology is computed
by the ordered chain complex: `Simp K δ n` is the set of ordered `(n+1)`-tuples of points of `K`
with pairwise distances `≤ δ`, `bd` is the alternating sum of faces, and chains are finitely
supported `ℤ`-valued functions on `Simp K δ n`. Homology in degree `n ≥ 1` is trivial iff every
cycle is a boundary; `H_0 ≅ ℤ` iff every chain of augmentation 0 is a boundary. The conclusion
asserts this for every `δ ≥ δ₀`, which in particular gives stabilization.
-/

namespace OMA.S_mo_338386

/-- Ordered `n`-simplices of the Vietoris-Rips complex of `K` at scale `δ`. -/
def Simp {E : Type} [MetricSpace E] (K : Set E) (δ : ℝ) (n : ℕ) : Type :=
  {f : Fin (n + 1) → K // ∀ i j, dist (f i : E) (f j : E) ≤ δ}

/-- The `i`-th face of an ordered simplex. -/
def face {E : Type} [MetricSpace E] {K : Set E} {δ : ℝ} {n : ℕ}
    (σ : Simp K δ (n + 1)) (i : Fin (n + 2)) : Simp K δ n :=
  ⟨fun k => σ.1 (i.succAbove k), fun a b => σ.2 _ _⟩

/-- The simplicial boundary map on finitely supported integer chains. -/
noncomputable def bd {E : Type} [MetricSpace E] (K : Set E) (δ : ℝ) (n : ℕ)
    (c : Simp K δ (n + 1) →₀ ℤ) : Simp K δ n →₀ ℤ :=
  c.sum (fun σ a => a • ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (face σ i) (1 : ℤ))

/-- The augmentation of a 0-chain: the sum of its coefficients. -/
noncomputable def aug {E : Type} [MetricSpace E] (K : Set E) (δ : ℝ)
    (c : Simp K δ 0 →₀ ℤ) : ℤ :=
  c.sum (fun _ a => a)

theorem main :
    ∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))),
      K.Countable → K.Infinite →
      (∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1) →
      (∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → r ≤ dist x y) →
      ∃ δ₀ : ℝ, ∀ δ : ℝ, δ₀ ≤ δ →
        (∀ c : Simp K δ 0 →₀ ℤ, aug K δ c = 0 → ∃ b : Simp K δ 1 →₀ ℤ, bd K δ 0 b = c) ∧
        (∀ n : ℕ, ∀ c : Simp K δ (n + 1) →₀ ℤ, bd K δ n c = 0 →
          ∃ b : Simp K δ (n + 2) →₀ ℤ, bd K δ (n + 1) b = c) := by
  sorry

end OMA.S_mo_338386
