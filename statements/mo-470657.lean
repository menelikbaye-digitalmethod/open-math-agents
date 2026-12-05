import Mathlib

/-! # Can we get a connection on the principal bundle from a connection on the associated vector bundle?
Source: https://mathoverflow.net/questions/470657

We disprove the general assertion on the trivial real line over ℝ with the
identity structure group, and give a positive lifting theorem for the standard
representation of the full real line frame group, over any real normed vector
space X, with its product principal bundle. For the latter the principal total
space is the open subset X × ℝˣ of X × ℝ. The definition below uses the actual
right translation and fundamental tangent vectors in this open chart. Its two
axioms besides smoothness are equivariance (the adjoint action is trivial) and
reproduction of each Lie-algebra element on its fundamental vector.
-/
namespace OMA.S_mo_470657

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev Section := {f : X → ℝ // ContDiff ℝ (↑(⊤ : ℕ∞)) f}
abbrev Form := {a : X → (X →L[ℝ] ℝ) // ContDiff ℝ (↑(⊤ : ℕ∞)) a}

def IsConnection (D : Section X → Form X) : Prop :=
  (∀ (s t : Section X) x v, (D ⟨s.val + t.val, s.property.add t.property⟩).val x v =
    (D s).val x v + (D t).val x v) ∧
  (∀ (a s : Section X) x v, (D ⟨a.val * s.val, a.property.mul s.property⟩).val x v =
    fderiv ℝ a.val x v * s.val x + a.val x * (D s).val x v)

abbrev ZeroLie := Fin 0 → ℝ
abbrev LineFrameForm := (X × ℝ) → ((X × ℝ) →L[ℝ] ℝ)

def IsLineFrameConnection (ω : LineFrameForm X) : Prop :=
  ContDiffOn ℝ (↑(⊤ : ℕ∞)) ω {p | p.2 ≠ 0} ∧
  (∀ (x : X) (g h : ℝˣ) (v : X × ℝ),
    ω (x, ↑(g * h)) (v.1, v.2 * (h : ℝ)) = ω (x, g) v) ∧
  (∀ (x : X) (g : ℝˣ) (ξ : ℝ), ω (x, g) (0, (g : ℝ) * ξ) = ξ)

/-- There need not be a lift, but with the full line frame group and its standard
representation every smooth connection on the product line bundle lifts. In
both formulas we pull back along the canonical global section of the principal
bundle. For the standard representation, ρ_* is the identity in scalar coordinates. -/
theorem main :
  (∃ D : Section ℝ → Form ℝ, IsConnection ℝ D ∧
    ∀ (ω : ℝ → ℝ →L[ℝ] ZeroLie) (ρstar : ZeroLie →ₗ[ℝ] ℝ),
      ¬ ∀ (s : Section ℝ) x v, (D s).val x v =
        fderiv ℝ s.val x v + ρstar (ω x v) * s.val x) ∧
  (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
    ∀ D : Section X → Form X, IsConnection X D →
    ∃ ω : LineFrameForm X, IsLineFrameConnection X ω ∧
      ∀ (s : Section X) x v, (D s).val x v =
        fderiv ℝ s.val x v + ω (x, 1) (v, 0) * s.val x) := by sorry

end OMA.S_mo_470657
