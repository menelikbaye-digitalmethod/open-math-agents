import Mathlib

/-!
# Are all δ-hyperbolic groups CAT(0)?

Source: https://math.stackexchange.com/questions/1141526

The question asks whether every (Gromov) hyperbolic group is a CAT(0) group. This is a
well-known open question; most experts expect the answer to be negative. This statement
records the affirmative claim: every hyperbolic group is a CAT(0) group.

Conventions (standard, following Bridson-Haefliger):
* A group `G` is hyperbolic if it has a finite generating set `S` whose word metric is
  `δ`-hyperbolic for some `δ` in the sense of Gromov's four-point condition on Gromov
  products: `(x|y)_w ≥ min ((x|z)_w, (y|z)_w) - δ`.
* The word length of `g` with respect to `S` is the least length of a word in `S ∪ S⁻¹`
  with product `g`, and the word distance is `d(g, h) = |g⁻¹ h|_S`.
* A CAT(0) space is a complete metric space satisfying the Bruhat-Tits CN inequality: for
  all `x, y` there is `m` with
  `d(z, m)² ≤ (d(z, x)² + d(z, y)²) / 2 - d(x, y)² / 4` for every `z`. For complete
  metric spaces this is equivalent to the CAT(0) condition (Bridson-Haefliger, II.1.9).
* `G` is a CAT(0) group if it acts by isometries on a CAT(0) space `X`, properly (every
  point has a ball `B` such that only finitely many `g` have `g • B` meeting `B`) and
  cocompactly (some compact `K ⊆ X` meets every orbit).
-/

namespace OMA.S_mse_1141526

/-- Word length of `g` with respect to the finite set `S`. -/
noncomputable def wordLength {G : Type} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {n : ℕ | ∃ l : List G, l.length = n ∧ (∀ s ∈ l, s ∈ S ∨ s⁻¹ ∈ S) ∧ l.prod = g}

/-- The word metric `d(g, h) = |g⁻¹ h|_S`, as a real number. -/
noncomputable def wordDist {G : Type} [Group G] (S : Finset G) (g h : G) : ℝ :=
  (wordLength S (g⁻¹ * h) : ℝ)

/-- The Gromov product `(x|y)_w` for the word metric. -/
noncomputable def gromovProduct {G : Type} [Group G] (S : Finset G) (w x y : G) : ℝ :=
  (wordDist S x w + wordDist S y w - wordDist S x y) / 2

/-- `G` is a (Gromov) hyperbolic group. -/
def IsHyperbolicGroup (G : Type) [Group G] : Prop :=
  ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ ∃ δ : ℝ, ∀ w x y z : G,
    min (gromovProduct S w x z) (gromovProduct S w y z) - δ ≤ gromovProduct S w x y

/-- `X` is a CAT(0) space: complete and satisfying the CN inequality. -/
def IsCAT0Space (X : Type) [MetricSpace X] : Prop :=
  CompleteSpace X ∧ ∀ x y : X, ∃ m : X, ∀ z : X,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4

/-- `G` acts properly and cocompactly by isometries on some CAT(0) space. -/
def IsCAT0Group (G : Type) [Group G] : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : MulAction G X), IsCAT0Space X ∧
    (∀ g : G, Isometry (fun x : X => g • x)) ∧
    (∀ x : X, ∃ r > 0,
      {g : G | ∃ y ∈ Metric.ball x r, g • y ∈ Metric.ball x r}.Finite) ∧
    ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, g • x ∈ K

theorem main : ∀ (G : Type) [Group G], IsHyperbolicGroup G → IsCAT0Group G := by
  sorry

end OMA.S_mse_1141526
