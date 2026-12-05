import Mathlib

namespace OMA.S_arxiv_2608_11726

open scoped Matrix.Norms.Frobenius NNReal

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- A compact Lie group can be represented faithfully by real orthogonal matrices. -/
def matrices {n : ℕ} (G : Subgroup (Matrix.unitaryGroup (Fin n) ℝ)) : Set (Mat n) :=
  Subtype.val '' (G : Set (Matrix.unitaryGroup (Fin n) ℝ))

/-- The Lie algebra of a closed matrix group, defined by one-parameter subgroups. -/
def lieAlgebra {n : ℕ} (G : Set (Mat n)) : Set (Mat n) :=
  {X | ∀ t : ℝ, NormedSpace.exp (t • X) ∈ G}

/-- The dimension is the largest size of an independent family in the Lie algebra. -/
def hasDimension {n : ℕ} (L : Set (Mat n)) (d : ℕ) : Prop :=
  (∃ X : Fin d → Mat n, LinearIndependent ℝ X ∧ ∀ i, X i ∈ L) ∧
  ∀ (m : ℕ) (X : Fin m → Mat n), LinearIndependent ℝ X → (∀ i, X i ∈ L) → m ≤ d

/-- For a compact Lie algebra, the rank is the largest size of an independent
commuting family. -/
def hasRank {n : ℕ} (L : Set (Mat n)) (r : ℕ) : Prop :=
  let commutingFamily := fun (m : ℕ) (X : Fin m → Mat n) =>
    LinearIndependent ℝ X ∧ (∀ i, X i ∈ L) ∧ ∀ i j, Commute (X i) (X j)
  (∃ X : Fin r → Mat n, commutingFamily r X) ∧
  ∀ (m : ℕ) (X : Fin m → Mat n), commutingFamily m X → m ≤ r

def isArcKakeya {n : ℕ} (G A : Set (Mat n)) (ρ : ℝ) : Prop :=
  ∀ X ∈ lieAlgebra G, ‖X‖ = 1 → ∃ g ∈ G,
    ∀ t ∈ Set.Icc (-(ρ / 2)) (ρ / 2), g * NormedSpace.exp (t • X) ∈ A

/-- Covering-number characterization of a lower Minkowski dimension bound.
Ambient Frobenius distance and the induced Riemannian distance on the compact
matrix group give the same Minkowski dimension. -/
def lowerMinkowskiAtLeast {n : ℕ} (A : Set (Mat n)) (s : ℝ) : Prop :=
  ∀ q : ℝ, q < s → ∃ η : ℝ, 0 < η ∧
    ∀ δ : ℝ≥0, 0 < δ → (δ : ℝ) < η →
      q * Real.log ((δ : ℝ)⁻¹) ≤
        Real.log ((Metric.externalCoveringNumber δ A).toNat : ℝ)

/-- The sharp lower bound conjectured after Proposition 1.4 of Jing and Wu,
https://arxiv.org/abs/2608.11726. Triviality of the Lie algebra center expresses
semisimplicity for a compact Lie group. Longer arcs contain shorter ones, so
the bound for lengths below the injectivity radius gives the bound for all
positive lengths. -/
theorem main : ∀ (n : ℕ) (H : Subgroup (Matrix.unitaryGroup (Fin n) ℝ))
    (d r : ℕ) (A : Set (Mat n)) (ρ : ℝ),
    let G := matrices H
    let L := lieAlgebra G
    IsCompact G → IsConnected G →
    (∀ X ∈ L, (∀ Y ∈ L, Commute X Y) → X = 0) →
    hasDimension L d → hasRank L r → 3 ≤ r →
    A ⊆ G → 0 < ρ → isArcKakeya G A ρ →
    lowerMinkowskiAtLeast A (((d : ℝ) + r) / 2) := by
  sorry

end OMA.S_arxiv_2608_11726
