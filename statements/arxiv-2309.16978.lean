import Mathlib

namespace OMA.S_arxiv_2309_16978

abbrev ConicMatrix (K : Type*) := Matrix (Fin 3) (Fin 3) K

/-- Fix the first nonzero entry, in row order, to 1 in each projective class. -/
def IsNormalized {K : Type*} [Field K] (A : ConicMatrix K) : Prop :=
  ∃ i j : Fin 3, A i j = 1 ∧
    ∀ k l : Fin 3, k < i ∨ (k = i ∧ l < j) → A k l = 0

def MeetsTransversely {K : Type*} [Field K] (A B : ConicMatrix K) : Prop :=
  let Abar := A.map (algebraMap K (AlgebraicClosure K))
  let Bbar := B.map (algebraMap K (AlgebraicClosure K))
  ∀ x : Fin 3 → AlgebraicClosure K, x ≠ 0 →
    dotProduct x (Abar.mulVec x) = 0 → dotProduct x (Bbar.mulVec x) = 0 →
      ∃ i j : Fin 3,
        (Abar.mulVec x) i * (Bbar.mulVec x) j ≠ (Abar.mulVec x) j * (Bbar.mulVec x) i

noncomputable def PencilDet {K : Type*} [Field K] (A B : ConicMatrix K) : Polynomial K :=
  Matrix.det (fun i j : Fin 3 =>
    Polynomial.X * Polynomial.C (A i j) + Polynomial.C (B i j))

/-- Cayley's criterion with the square root of the pencil determinant cleared. -/
def TriangleCondition {K : Type*} [Field K] (A B : ConicMatrix K) : Prop :=
  let D := PencilDet A B
  4 * D.coeff 0 * D.coeff 2 = D.coeff 1 ^ 2

def TrianglePairs (K : Type*) [Field K] : Set (ConicMatrix K × ConicMatrix K) :=
  {p | p.1.IsSymm ∧ p.2.IsSymm ∧ p.1.det ≠ 0 ∧ p.2.det ≠ 0 ∧
    IsNormalized p.1 ∧ IsNormalized p.2 ∧ MeetsTransversely p.1 p.2 ∧
    TriangleCondition p.1 p.2}

/-- Theorem 1.3, the exact count of ordered conic pairs carrying Poncelet triangles. -/
theorem main :
    ∀ (K : Type) [Field K] [Fintype K], 3 < ringChar K →
      let q := Fintype.card K
      (TrianglePairs K).ncard = (q ^ 5 - q ^ 2) * (q + 1) * q * (q - 1) ^ 2 := by
  sorry

end OMA.S_arxiv_2309_16978
