import Mathlib

namespace OMA.S_mo_431315

abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ
abbrev Triple := Fin 3 → Mat
abbrev Vec := Fin 3 → ℤ

def pencil (A : Triple) (h : Vec) (i j : Fin 3) : ℤ :=
  h 0 * A 0 i j + h 1 * A 1 i j + h 2 * A 2 i j

def minor (M : Mat) (i j k l : Fin 3) : ℤ := M i k * M j l - M i l * M j k

/-- The six monomials are ordered as x², y², z², xy, xz, yz. -/
def indices : Fin 6 → Fin 3 × Fin 3 := ![(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]

def cofactor (M : Mat) (k : Fin 6) : ℤ :=
  let (i,j) := indices k
  minor M (i+1) (i+2) (j+1) (j+2)

/-- Coefficients of six quadratic minors of the pencil in the monomial basis. -/
def coeff (A : Triple) : Matrix (Fin 6) (Fin 6) ℤ := fun k t =>
  let (i,j) := indices t
  if i = j then cofactor (A i) k
  else cofactor (A i + A j) k - cofactor (A i) k - cofactor (A j) k

/-- These are exactly the pairs for which the reduction has rank at most one. -/
def pairs (A : Triple) (H R : ℝ) : Set (Vec × ℕ) :=
  {v | (∀ i, ((v.1 i).natAbs : ℝ) ≤ H) ∧ v.2.Prime ∧ R ≤ v.2 ∧
       (v.2 : ℝ) ≤ 2 * R ∧ ∀ i j k l, (v.2 : ℤ) ∣ minor (pencil A v.1) i j k l}

/-- The nonvanishing of a polynomial determinant describes the generic open set. -/
theorem main : (∃ A : Triple, (coeff A).det ≠ 0) ∧
    ∀ A : Triple, (coeff A).det ≠ 0 → ∀ ε : ℝ, 0 < ε →
    ∃ C R₀ : ℝ, 0 < C ∧ ∀ H R : ℝ, 1 ≤ H → H < R → R₀ ≤ R →
      ((pairs A H R).ncard : ℝ) ≤ C * H * R ^ (1 + ε) := by sorry

end OMA.S_mo_431315
