import Mathlib

/-!
# Lorentzian normalization of adjoint polynomials

Paolo Aluffi, https://arxiv.org/abs/2304.02043v4, the open question
following Remark 4.8 for the cones of Theorem 4.3. Proposition 4.6
identifies their adjoint polynomials with homogenized numerators of
one minus the Segre zeta function for monomial ideals. A counterexample
with integral non-coordinate rays whose first entries are one therefore
also refutes the conjecture in §1 and Question 1.

The coefficients of the adjoint polynomial are computed by (4.1).
After factorial normalization, the Hessian of the derivative of order
α has entry (i,j) equal to the original coefficient of α + eᵢ + eⱼ.
For a symmetric form, having at most one positive eigenvalue is
expressed by the absence of two orthogonal positive directions.
-/

open Finset Matrix

namespace OMA.S_arxiv_2304_02043

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Exponent (d : ℕ) := Fin d →₀ ℕ

/-- The nonnegative span with allowed ray indices in `S`. -/
def Cone {d r : ℕ} (v : Fin r → Point d) (S : Set (Fin r)) : Set (Point d) :=
  {x | ∃ c : Fin r → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i ∉ S, c i = 0) ∧
    ∀ j, x j = ∑ i, c i * v i j}

/-- A simplicial cell and its complementary indices. -/
structure Cell (d e : ℕ) where
  inside : Fin d → Fin (d + e)
  outside : Fin e → Fin (d + e)
  partition : Function.Bijective (Sum.elim inside outside)

noncomputable def volume {d e : ℕ} (v : Fin (d + e) → Point d) (s : Cell d e) : ℝ :=
  |Matrix.det (fun i j => v (s.inside j) i : Matrix (Fin d) (Fin d) ℝ)|

noncomputable def cellPoint {d e : ℕ} (v : Fin (d + e) → Point d)
    (s : Cell d e) (c : Point d) : Point d :=
  fun j => ∑ i, c i * v (s.inside i) j

/-- The full-dimensional simplicial cells cover the cone and meet in common faces. -/
def Triangulation {d e k : ℕ} (v : Fin (d + e) → Point d) (s : Fin k → Cell d e) : Prop :=
  (∀ i, volume v (s i) ≠ 0) ∧
  (∀ x ∈ Cone v Set.univ, ∃ i c, (∀ j, 0 ≤ c j) ∧ cellPoint v (s i) c = x) ∧
  (∀ i j c c', (∀ a, 0 ≤ c a) → (∀ a, 0 ≤ c' a) →
    cellPoint v (s i) c = cellPoint v (s j) c' →
    ∀ a, (s i).inside a ∉ Set.range (s j).inside → c a = 0)

/-- The coefficient of a product of homogeneous linear forms. -/
noncomputable def productCoefficient {d : ℕ} :
    (e : ℕ) → (Fin e → Point d) → Exponent d → ℝ
  | 0, _, α => if α = 0 then 1 else 0
  | e + 1, f, α => ∑ j, if α j = 0 then 0 else
      f 0 j * productCoefficient e (fun i => f i.succ) (α - Finsupp.single j 1)

noncomputable def adjointCoefficient {d e k : ℕ} (v : Fin (d + e) → Point d)
    (s : Fin k → Cell d e) (α : Exponent d) : ℝ :=
  ∑ i, volume v (s i) * productCoefficient e (fun j => v ((s i).outside j)) α

noncomputable def normalizedHessianForm {d : ℕ} (p : Exponent d → ℝ)
    (α : Exponent d) (x y : Point d) : ℝ :=
  ∑ i, ∑ j, x i * p (α + Finsupp.single i 1 + Finsupp.single j 1) * y j

/-- The factorial normalization of the homogeneous coefficient array is Lorentzian. -/
def LorentzianNormalization {d : ℕ} (e : ℕ) (p : Exponent d → ℝ) : Prop :=
  (∀ α, 0 ≤ p α) ∧
  (∀ α β, p α ≠ 0 → p β ≠ 0 → ∀ i, β i < α i →
    ∃ j, α j < β j ∧ p (α - Finsupp.single i 1 + Finsupp.single j 1) ≠ 0 ∧
      p (β - Finsupp.single j 1 + Finsupp.single i 1) ≠ 0) ∧
  (∀ α, (∑ i, α i) + 2 = e → ∀ x y,
    normalizedHessianForm p α x y = 0 →
    normalizedHessianForm p α x x ≤ 0 ∨ normalizedHessianForm p α y y ≤ 0)

theorem main : ∀ (d e k : ℕ) (v : Fin (d + 1 + e) → Point (d + 1))
    (s : Fin k → Cell (d + 1) e),
    (∀ i j, 0 ≤ v i j) →
    (∀ j : Fin d, ∃ i, v i = fun ℓ => if ℓ = j.succ then 1 else 0) →
    (∀ i, v i ∉ Cone v {j | j ≠ i}) →
    Triangulation v s → LorentzianNormalization e (adjointCoefficient v s) := by sorry

end OMA.S_arxiv_2304_02043
