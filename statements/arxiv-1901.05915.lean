import Mathlib

/-!
# Maximal Tjurina curves and line arrangements

Source: Alexandru Dimca and Gabriel Sticlaru, https://arxiv.org/abs/1901.05915v5
Credit: @romechenko

Conjecture 1.2, with both existence clauses. The global Tjurina number
is the eventual value of the Hilbert function of the Jacobian algebra,
equivalently the degree of the Jacobian ideal in this setting.
-/

namespace OMA.S_arxiv_1901_05915

open scoped BigOperators

abbrev PlanePolynomial := MvPolynomial (Fin 3) ℂ

noncomputable def jacobianIdeal (f : PlanePolynomial) : Ideal PlanePolynomial :=
  Ideal.span (Set.range (fun j : Fin 3 => MvPolynomial.pderiv j f))

/-- The degree-k homogeneous summand modulo its intersection with the
Jacobian ideal is the degree-k component of the Jacobian algebra. -/
noncomputable def jacobianHilbert (f : PlanePolynomial) (k : ℕ) : ℕ :=
  let H := MvPolynomial.homogeneousSubmodule (Fin 3) ℂ k
  let J := Submodule.restrictScalars ℂ (jacobianIdeal f)
  Module.finrank ℂ (H ⧸ J.comap H.subtype)

def HasSyzygy (f : PlanePolynomial) (r : ℕ) : Prop :=
  ∃ a : Fin 3 → PlanePolynomial, a ≠ 0 ∧
    (∀ j, (a j).IsHomogeneous r) ∧
    ∑ j, a j * MvPolynomial.pderiv j f = 0

def tjurinaBound (d r : ℕ) : ℤ :=
  ((d : ℤ) - 1) * ((d : ℤ) - r - 1) + (r : ℤ) ^ 2 -
    (Nat.choose (2 * r + 2 - d) 2 : ℤ)

def IsMaximalTjurina (f : PlanePolynomial) (d r : ℕ) : Prop :=
  f ≠ 0 ∧ f.IsHomogeneous d ∧ Squarefree f ∧
    IsLeast {k : ℕ | HasSyzygy f k} r ∧
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (jacobianHilbert f k : ℤ) = tjurinaBound d r

/-- The squarefreeness in `IsMaximalTjurina` makes the degree-one factors
define distinct projective lines. -/
def IsLineArrangement (f : PlanePolynomial) (d : ℕ) : Prop :=
  ∃ line : Fin d → PlanePolynomial,
    (∀ i, line i ≠ 0 ∧ (line i).IsHomogeneous 1) ∧ f = ∏ i, line i

theorem main :
    ∀ d r : ℕ, 3 ≤ d → d ≤ 2 * r → r ≤ d - 1 →
      ∃ f : PlanePolynomial, IsMaximalTjurina f d r ∧
        (r ≤ d - 2 → IsLineArrangement f d) := by
  sorry

end OMA.S_arxiv_1901_05915
