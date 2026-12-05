import Mathlib

/-!
# Constant factors of a split quadratic form on a hypersurface

Source: https://mathoverflow.net/questions/441028
Credit: @strickvl

The factor must be scalar as specified in the source. The finite-degree
coefficient test applies to all input polynomials, including reducible ones.
A witness at any degree certifies failure. For homogeneous irreducible
equations of degree two the pencil test is finite, and for degree at least
three every such equation passes.
-/
namespace OMA.S_mo_441028

open MvPolynomial
abbrev Poly (m : ℕ) := MvPolynomial (Fin m ⊕ Fin m) ℂ

noncomputable def q (m : ℕ) : Poly m := ∑ i : Fin m, X (.inl i) * X (.inr i)

def scalarMod {m : ℕ} (p a : Poly m) : Prop :=
  ∃ c : ℂ, Ideal.Quotient.mk (Ideal.span {p}) a = Ideal.Quotient.mk _ (C c)

def passes {m : ℕ} (p : Poly m) : Prop :=
  ∀ a b : Poly m, Ideal.Quotient.mk (Ideal.span {p}) (q m) =
    Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ b → scalarMod p a ∨ scalarMod p b

def scalarAt {m : ℕ} (D : ℕ) (p a : Poly m) : Prop :=
  ∃ (c : ℂ) (t : Poly m), t.totalDegree ≤ D ∧ a - C c = p*t

def failsAt {m : ℕ} (D : ℕ) (p : Poly m) : Prop :=
  ∃ a b t : Poly m, a.totalDegree ≤ D ∧ b.totalDegree ≤ D ∧ t.totalDegree ≤ D ∧
    q m - a*b = p*t ∧ ¬ scalarAt D p a ∧ ¬ scalarAt D p b

theorem main : ∀ (m : ℕ) (p : Poly m),
    (passes p ↔ ∀ D, ¬ failsAt D p) ∧
    ((2 ≤ m) → ∀ D, 3 ≤ D → p.IsHomogeneous D → Irreducible p → passes p) ∧
    (p.IsHomogeneous 2 → Irreducible p → Ideal.Quotient.mk (Ideal.span {p}) (q m) ≠ 0 →
      (¬ passes p ↔ ∃ (a b : Poly m) (c : ℂ),
        a.totalDegree = 1 ∧ b.totalDegree = 1 ∧ q m - C c * p = a*b)) := by
  sorry

end OMA.S_mo_441028
