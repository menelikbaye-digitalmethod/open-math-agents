import Mathlib

/-! # Kodaira dimension under small perturbations
https://mathoverflow.net/questions/508870
-/

namespace OMA.S_mo_508870

variable {k F P : Type*} [Field k] [Field F] [Algebra k F]

abbrev Principal (F P : Type*) [Field F] := Fˣ →* Multiplicative (P →₀ ℤ)

def sections (v : Principal F P) (D : P → ℝ) (m : ℕ) (f : Fˣ) : Prop :=
  ∀ p, 0 ≤ ((v f).toAdd p : ℝ) + m * D p

def iitakaField (v : Principal F P) (D : P → ℝ) : Subfield F :=
  Subfield.closure (Set.range (algebraMap k F) ∪
    {x | ∃ (m : ℕ) (_ : 0 < m) (f g : Fˣ), sections v D m f ∧
       sections v D m g ∧ x = (↑(f / g) : F)})

/-- A divisor-theoretic section-ring formulation of stability under a small
perturbation. The finite set `A` models boundary components, while the
componentwise hypothesis models their being vertical over the ample model. -/
theorem main : ∀ (k F P : Type) [Field k] [Field F] [Algebra k F] [DecidableEq P]
    (v : Principal F P) (D : P → ℝ) (A : Finset P) (r : ℕ),
    0 < r →
    (∃ f, sections v D r f) →
    (∀ p ∈ A, ∃ (n : ℕ) (_ : 0 < n) (f : Fˣ),
      sections v D (n * r) f ∧ 1 ≤ ((v f).toAdd p : ℝ) + (n * r : ℕ) * D p) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 ≤ ε → ε < δ →
      (∃ m : ℕ, 0 < m ∧ ∃ f : Fˣ,
        sections v (fun p => D p - ε * (if p ∈ A then 1 else 0)) m f) ∧
      iitakaField (k := k) v (fun p => D p - ε * (if p ∈ A then 1 else 0)) =
        iitakaField (k := k) v D := by sorry

end OMA.S_mo_508870
