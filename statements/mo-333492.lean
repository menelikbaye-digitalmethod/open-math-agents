import Mathlib

/-!
# MathOverflow 333492

Source: https://mathoverflow.net/questions/333492

The question asks why taking the associated graded algebra of the filtered
inverse limit of shifted symmetric polynomials agrees with taking the graded
inverse limit of the associated graded algebras in finitely many variables.

A shifted symmetric polynomial in n variables is written as an ordinary
symmetric polynomial in the coordinates y_i = x_i - i, with i starting at one.
Setting the last original variable to zero therefore sets the last shifted
variable to -n. In the associated graded, only the top homogeneous terms
remain, and the induced specialization sets that variable to zero instead.

Each filtered level consists of compatible polynomials of uniformly bounded
total degree. Its graded quotient identifies two sequences when their difference
lies in the previous filtered level, with the previous level at degree zero
understood as zero. The statement expresses the canonical comparison on these
quotients by surjectivity, the description of its fibers, and compatibility
with multiplication. Linearity is built into homogeneousComponent.

MathOverflow status: no posted answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_333492

open MvPolynomial

abbrev ShiftedPoly (n : ℕ) := MvPolynomial (Fin n) ℂ

/-- Specialization of the last shifted coordinate. -/
noncomputable def specialize (n : ℕ) (c : ℂ) : ShiftedPoly (n + 1) →ₐ[ℂ] ShiftedPoly n :=
  aeval (Fin.lastCases (C c) X)

/-- The degree-d filtered piece of the inverse limit. -/
def Filtered (d : ℕ) (p : (n : ℕ) → ShiftedPoly n) : Prop :=
  (∀ n, (p n).IsSymmetric ∧ (p n).totalDegree ≤ d) ∧
    ∀ n, specialize n (-(n + 1 : ℂ)) (p (n + 1)) = p n

/-- The degree-d piece of the inverse limit of the associated graded algebras. -/
def Graded (d : ℕ) (q : (n : ℕ) → ShiftedPoly n) : Prop :=
  (∀ n, (q n).IsSymmetric ∧ (q n).IsHomogeneous d) ∧
    ∀ n, specialize n 0 (q (n + 1)) = q n

/-- The natural comparison sends a sequence to its degree-d components. -/
noncomputable def leading (d : ℕ) (p : (n : ℕ) → ShiftedPoly n) (n : ℕ) : ShiftedPoly n :=
  homogeneousComponent d (p n)

theorem main :
    (∀ d p, Filtered d p → Graded d (leading d p)) ∧
    (∀ d q, Graded d q → ∃ p, Filtered d p ∧ leading d p = q) ∧
    (∀ d p q, Filtered d p → Filtered d q →
      (leading d p = leading d q ↔ ∀ n, p n = q n ∨ (p n - q n).totalDegree < d)) ∧
    ∀ d e p q, Filtered d p → Filtered e q →
      leading (d + e) (fun n => p n * q n) = fun n => leading d p n * leading e q n := by
  sorry

end OMA.S_mo_333492
