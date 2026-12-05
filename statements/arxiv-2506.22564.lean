import Mathlib

namespace OMA.S_arxiv_2506_22564

open scoped BigOperators

abbrev Exponents (n : ℕ) := Fin n → ℕ

def degree {n : ℕ} (α : Exponents n) : ℕ := ∑ i, α i

def variableExponent {n : ℕ} (i : Fin n) : Exponents n :=
  fun j => if j = i then 1 else 0

/-- The first r monomials of degree at most two in the order of Condition 4.5. -/
def monomialBasis (n r : ℕ) : List (Exponents n) :=
  (0 :: ((List.finRange n).map variableExponent ++
    (List.finRange n).flatMap fun i =>
      ((List.finRange n).filter fun j => i ≤ j).map fun j =>
        variableExponent i + variableExponent j)).take r

def InQuadraticBasis {n r : ℕ} (α : Exponents n) : Prop :=
  α ∈ monomialBasis n r ∧ degree α = 2

def IsMomentVariable {n : ℕ} (r : ℕ) (γ : Exponents n) : Prop :=
  ∃ α β : Exponents n, ∃ i : Fin n,
    InQuadraticBasis (r := r) α ∧ InQuadraticBasis (r := r) β ∧
      γ = α + β + variableExponent i

abbrev BasisIndex (n r : ℕ) := Fin (monomialBasis n r).length

/-- Normalized tensor coefficients from a sum of r fourth powers, in the
affine chart where the first homogeneous coordinate of each point is nonzero. -/
noncomputable def moment {n r : ℕ} (z : Fin r → Fin n → ℂ)
    (w : Fin r → ℂ) (α : Exponents n) : ℂ :=
  ∑ k : Fin r, w k * ∏ i : Fin n, z k i ^ α i

noncomputable def basisMatrix {n r : ℕ} (m : Exponents n → ℂ) :
    Matrix (BasisIndex n r) (BasisIndex n r) ℂ :=
  fun i j => m ((monomialBasis n r).get i + (monomialBasis n r).get j)

/-- Augment the Hankel matrix along the row eta and column theta.
The added row is selected by none and all other rows have degree at most two. -/
noncomputable def augmentedDet {n : ℕ} (r : ℕ) (m y : Exponents n → ℂ)
    (η θ : Exponents n) : ℂ :=
  Matrix.det (fun (i j : Option (BasisIndex n r)) =>
    let α := i.elim η (monomialBasis n r).get + j.elim θ (monomialBasis n r).get
    if degree α ≤ 4 then m α else y α)

/-- In the rows used here the unknown coefficients occur only in the added
row. Subtracting its constant contribution extracts the homogeneous part. -/
noncomputable def linearPart {n : ℕ} (r : ℕ) (m y : Exponents n → ℂ)
    (η θ : Exponents n) : ℂ :=
  augmentedDet r m y η θ - augmentedDet r m 0 η θ

def SatisfiesE1 {n : ℕ} (r : ℕ) (m y : Exponents n → ℂ) : Prop :=
  ∀ α : Exponents n, InQuadraticBasis (r := r) α →
    ∀ k : Fin n, variableExponent k ∈ monomialBasis n r →
      ∀ i j : Fin n, i ≠ j →
        InQuadraticBasis (r := r) (variableExponent k + variableExponent i) →
          ¬ InQuadraticBasis (r := r) (variableExponent k + variableExponent j) →
            linearPart r m y (α + variableExponent i)
              (variableExponent k + variableExponent j) = 0

def SatisfiesE2 {n : ℕ} (r : ℕ) (m y : Exponents n → ℂ) : Prop :=
  ∀ α : Exponents n, InQuadraticBasis (r := r) α →
    ∀ k : Fin n, variableExponent k ∈ monomialBasis n r →
      ∀ i j : Fin n, i < j →
        ¬ InQuadraticBasis (r := r) (variableExponent k + variableExponent i) →
          ¬ InQuadraticBasis (r := r) (variableExponent k + variableExponent j) →
            linearPart r m y (α + variableExponent i) (variableExponent k + variableExponent j) =
              linearPart r m y (α + variableExponent j) (variableExponent k + variableExponent i)

/-- A witness for full column rank gives a nonzero maximal minor polynomial
in the point and weight coordinates. This is the generic rank criterion
in Definition 4.10. Multiple presentations of the same row have no effect
on the kernel. The flag selects whether to include the E2 differences. -/
def Efficient (n r : ℕ) (useE2 : Bool) : Prop :=
  ∃ (z : Fin r → Fin n → ℂ) (w : Fin r → ℂ),
    let m := moment z w
    (∀ k, w k ≠ 0) ∧ (basisMatrix (r := r) m).det ≠ 0 ∧
      ∀ y : Exponents n → ℂ,
        (∀ γ, ¬ IsMomentVariable r γ → y γ = 0) →
          SatisfiesE1 r m y → (useE2 = true → SatisfiesE2 r m y) → y = 0

def blockRank (n c : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (c + 1), (n + 1 - j)

/-- The cardinalities of Y and E1 from Theorem 4.8. -/
def momentCount (n c : ℕ) : ℕ :=
  let d := n - c
  (c + 4).choose 5 + d * (c + 3).choose 4 +
    (d + 1).choose 2 * (c + 2).choose 3 + (d + 2).choose 3 * (c + 1).choose 2

def rowCount (n c : ℕ) : ℕ :=
  let d := n - c
  (d + 1).choose 2 * ((c + 2).choose 3 + d * (c + 1).choose 2)

/-- Both parts of Conjecture 1 in *Efficient Tensor Decomposition via
Moment Matrix Extension* (https://arxiv.org/abs/2506.22564v1). -/
theorem main :
    (∀ n c : ℕ, 1 ≤ c → c ≤ n → momentCount n c ≤ rowCount n c →
      Efficient n (blockRank n c) false) ∧
    (∀ n r : ℕ,
      (∃ c : ℕ, 1 ≤ c ∧ c ≤ n ∧ r ≤ blockRank n c ∧
        Efficient n (blockRank n c) false) →
      Efficient n r true) := by
  sorry

end OMA.S_arxiv_2506_22564
