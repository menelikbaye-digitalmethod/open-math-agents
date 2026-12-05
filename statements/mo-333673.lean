import Mathlib

/-!
# Coefficient-uniform bounds in the real determinant method

Source: https://mathoverflow.net/questions/333673
Credit: @romechenko

The plane curve is irreducible. The number of charts in the
Yomdin–Gromov parametrization of its part in the unit square depends
only on the degree and the requested derivative order. The
real-variable determinant bound on a short parameter interval also
has a uniform constant. The final assertion states the uniform
Bombieri–Pila bound for translated squares.
-/

open scoped BigOperators

namespace OMA.S_mo_333673

abbrev Point := Fin 2 → ℝ
abbrev PlanePolynomial := MvPolynomial (Fin 2) ℝ

def square (a : Point) (N : ℝ) : Set Point :=
  {x | ∀ j, a j ≤ x j ∧ x j ≤ a j + N}

def unitCurve (p : PlanePolynomial) : Set Point :=
  {x ∈ square 0 1 | MvPolynomial.eval x p = 0}

noncomputable def latticeCount (p : PlanePolynomial) (a : Point) (N : ℝ) : ℕ :=
  ({x : Fin 2 → ℤ | (fun i => (x i : ℝ)) ∈ square a N ∧
    MvPolynomial.eval (fun i => (x i : ℝ)) p = 0} : Set (Fin 2 → ℤ)).ncard

theorem main :
    (∀ d r : ℕ, 0 < d →
      ∃ M : ℕ, ∀ p : PlanePolynomial, p ≠ 0 → p.totalDegree ≤ d →
        ∃ (m : ℕ) (φ : Fin m → ℝ → Point),
          m ≤ M ∧
          unitCurve p = (⋃ i, φ i '' Set.Ioo 0 1) ∧
          ∀ i : Fin m, (ContDiffOn ℝ r (φ i) (Set.Ioo 0 1)) ∧
            ∀ j ≤ r, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin 2,
              |iteratedDeriv j (fun u => φ i u a) t| ≤ 1) ∧
    (∀ (s : ℕ) (a b : ℝ) (f : Fin s → ℝ → ℝ) (t : Fin s → ℝ),
      a < b → (∀ i, t i ∈ Set.Ioo a b) →
      (∀ i, ContDiffOn ℝ (s - 1 : ℕ) (f i) (Set.Ioo a b) ∧
        ∀ j < s, ∀ x ∈ Set.Ioo a b, |iteratedDeriv j (f i) x| ≤ 1) →
      |Matrix.det (fun i j : Fin s => f i (t j))| ≤
        (s.factorial : ℝ) * (b - a) ^ (s * (s - 1) / 2)) ∧
    (∀ (d : ℕ) (ε : ℝ), 0 < d → 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (p : PlanePolynomial) (a : Point) (N : ℝ),
          Irreducible p → p.totalDegree = d → 1 ≤ N →
          (latticeCount p a N : ℝ) ≤ C * N ^ ((d : ℝ)⁻¹ + ε)) := by
  sorry

end OMA.S_mo_333673
