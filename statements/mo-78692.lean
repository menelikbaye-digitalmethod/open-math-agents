import Mathlib

/-! # Is it true that the only singularities upto codimension seven are the ADE singularities?
Source: https://mathoverflow.net/questions/78692 -/
namespace OMA.S_mo_78692
open MvPolynomial
abbrev Poly := MvPolynomial (Fin 2) ℂ
abbrev Point := Fin 2 → ℂ
abbrev Ternary := MvPolynomial (Fin 3) ℂ
/-- Set the i-th projective coordinate to one in the defining polynomial. -/
noncomputable def chart (i : Fin 3) (F : Ternary) : Poly :=
  bind₁ (i.insertNth (α := fun _ => Poly) 1 X) F

def Singular (f : Poly) (p : Point) : Prop := eval p f = 0 ∧ ∀ i, eval p (pderiv i f) = 0

def NormalForm (g : Point → ℂ) : Prop :=
  (∃ k : ℕ, 1 ≤ k ∧ k ≤ 7 ∧ g = fun z => z 0 ^ 2 + z 1 ^ (k+1)) ∨
  (∃ k : ℕ, 4 ≤ k ∧ k ≤ 7 ∧ g = fun z => z 0 ^ 2 * z 1 + z 1 ^ (k-1)) ∨
  g = (fun z => z 0 ^ 3 + z 1 ^ 4) ∨ g = (fun z => z 0 ^ 3 + z 0 * z 1 ^ 3)

/-- An isolated singularity with one of the specified analytic normal forms, allowing
multiplication by a unit and a biholomorphic change of coordinates. -/
def Listed (f : Poly) (p : Point) : Prop :=
  (∀ᶠ q in nhds p, Singular f q → q = p) ∧
  ∃ (g : Point → ℂ) (c b : Point → Point) (u : Point → ℂ), NormalForm g ∧
    AnalyticAt ℂ c p ∧ AnalyticAt ℂ b 0 ∧ c p = 0 ∧ (∀ᶠ x in nhds p, b (c x) = x) ∧
    (∀ᶠ x in nhds 0, c (b x) = x) ∧ AnalyticAt ℂ u p ∧ u p ≠ 0 ∧
    ∀ᶠ x in nhds p, eval x f = u x * g (c x)

/-- A general configuration can be taken in a nonempty principal Zariski open
of the dense affine chart for the imposed points. Test singularities in *all*
three projective charts. Nonzero forms represent curves up to scalar. -/
theorem main : ∀ (d n : ℕ), n + 7 = d * (d + 3) / 2 →
  ∃ H : MvPolynomial (Fin n × Fin 2) ℂ, (∃ p : Fin n → Point, eval (fun i => p i.1 i.2) H ≠ 0) ∧
  ∀ p : Fin n → Point, eval (fun i => p i.1 i.2) H ≠ 0 →
  ∀ F : Ternary, F.IsHomogeneous d → F ≠ 0 → (∀ i, eval (p i) (chart 2 F) = 0) →
  ∀ j q, Singular (chart j F) q → Listed (chart j F) q := by sorry
end OMA.S_mo_78692
