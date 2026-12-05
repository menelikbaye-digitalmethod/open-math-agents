import Mathlib

/-! # Two definitions for transverse (p,p) form
Source: https://mathoverflow.net/questions/455541

The literal global quantifier in Definition 2 includes zero global sections.
Here coframes are chosen independently at each point. Ordered tuples index
a redundant spanning family of (p,0) forms. In the paired positive-volume
convention the top wedge coefficient is a sum of products of determinants.
S is any space of sections with evaluation ev; its only required property is
that it contains the zero section. Thus the result applies, in particular,
to smooth sections of the holomorphic cotangent bundle, without a global
trivialization assumption.
-/
namespace OMA.S_mo_455541
abbrev Covector (n : ℕ) := Fin n → ℂ
abbrev Coeff (p n : ℕ) := Matrix (Fin p → Fin n) (Fin p → Fin n) ℂ
noncomputable def minor {p q : ℕ} (a : Fin p → Fin (p+q))
    (t : Fin q → Covector (p+q)) : ℂ :=
  (Matrix.of (Fin.addCases (fun k j => if a k = j then 1 else 0) t)).det
noncomputable def wedgeCoeff {p q : ℕ} (A : Coeff p (p+q))
    (t : Fin q → Covector (p+q)) : ℂ :=
  ∑ a, ∑ b, A a b * (minor a t * star (minor b t))
def Strict (z : ℂ) : Prop := z.im = 0 ∧ 0 < z.re
def DefOne {p q : ℕ} {X : Type*} (A : X → Coeff p (p+q)) : Prop :=
  ∀ x (t : Fin q → Covector (p+q)), LinearIndependent ℂ t → Strict (wedgeCoeff (A x) t)
def DefTwo {p q : ℕ} {X S : Type*} (A : X → Coeff p (p+q))
    (ev : S → X → Covector (p+q)) : Prop :=
  ∀ (s : Fin q → S) x, Strict (wedgeCoeff (A x) (fun j => ev (s j) x))
theorem main : ∀ (p q : ℕ), 0 < p → 0 < q →
    ∀ (X S : Type) (ev : S → X → Covector (p+q)) (z : S),
      (∀ x, ev z x = 0) → ∀ A : X → Coeff p (p+q),
      (DefTwo A ev ↔ IsEmpty X) ∧ (DefTwo A ev → DefOne A) := by sorry
end OMA.S_mo_455541
