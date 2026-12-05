import Mathlib

/-! Source: https://mathoverflow.net/questions/509270 -/

namespace OMA.S_mo_509270

open scoped Manifold ContDiff Topology

/-- For smooth functions the degree bound and the order of the remainder
characterize the indicated Taylor polynomial. -/
def TaylorTruncation {n : ℕ} (d : ℕ) (f : (Fin n → ℝ) → ℝ)
    (p : MvPolynomial (Fin n) ℝ) : Prop :=
  p.totalDegree ≤ d ∧
    Asymptotics.IsBigO (𝓝 (0 : Fin n → ℝ)) (fun x => f x - p.eval x)
      (fun x => ‖x‖ ^ (d + 1))

def SmoothPiece {n : ℕ} (k : ℕ) (s : Set (Fin n → ℝ)) : Prop :=
  ∃ c : ChartedSpace (Fin k → ℝ) s, letI := c
    IsManifold (𝓘(ℝ, Fin k → ℝ)) ∞ s ∧
      Manifold.IsSmoothEmbedding (𝓘(ℝ, Fin k → ℝ)) (𝓘(ℝ, Fin n → ℝ)) ∞
        (Subtype.val : s → Fin n → ℝ)

def CountablyManyPieces {n : ℕ} (k : ℕ) (s : Set (Fin n → ℝ)) : Prop :=
  ∃ (pieces : ℕ → Set (Fin n → ℝ)) (dims : ℕ → ℕ),
    s = ⋃ i, pieces i ∧ ∀ i, dims i ≤ k ∧ SmoothPiece (dims i) (pieces i)

/-- Does the Krull dimension bound on the ideal of Taylor truncations give
the stated local dimension bound for the zero set? -/
theorem main : ∀ (n m d : ℕ) (f : (Fin n → ℝ) → (Fin m → ℝ))
    (p : Fin m → MvPolynomial (Fin n) ℝ),
    m ≤ n → 0 < d → ContDiff ℝ ∞ f →
    (∀ i, TaylorTruncation d (fun x => f x i) (p i)) →
    ringKrullDim (MvPolynomial (Fin n) ℝ ⧸ Ideal.span (Set.range p)) ≤
      ((n - m : ℕ) : WithBot ℕ∞) →
    ∃ U : Set (Fin n → ℝ), IsOpen U ∧ 0 ∈ U ∧
      CountablyManyPieces (n - m) ({x | f x = 0} ∩ U) := by sorry

end OMA.S_mo_509270
