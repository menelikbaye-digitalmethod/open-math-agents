import Mathlib

/-!
# Linear regular sequences on the Stanley-Reisner ring of the bow-tie fan

Source: https://mathoverflow.net/questions/504129
Credit: Sudharsan Rajendiran

Let Σ be the fan in k³ with the two maximal cones ⟨e₁, e₂, e₃⟩ and ⟨-e₁, -e₂, e₃⟩, with rays
numbered 0, …, 4 as e₁, e₂, e₃, -e₁, -e₂. Its piecewise polynomial algebra is the
Stanley-Reisner ring k[Σ] = k[x₀, …, x₄] / (x₀x₃, x₀x₄, x₁x₃, x₁x₄), a module over
k[t₁, t₂, t₃] via t₁ ↦ x₀ - x₃, t₂ ↦ x₁ - x₄, t₃ ↦ x₂.

The asker conjectures that the e₃ line is the only problematic line: a sequence of linearly
independent linear forms in k[t₁, t₂, t₃] is k[Σ]-regular if and only if its vanishing locus is
not contained in the e₃ line. This file states that conjecture.

Conventions: k is an arbitrary field. A linear form is given by its coefficient vector
c : Fin 3 → k, namely c 0 * t₁ + c 1 * t₂ + c 2 * t₃; a sequence of m forms is a family
v : Fin m → (Fin 3 → k), required to be linearly independent over k. Its vanishing locus is the
set of p ∈ k³ with ∑ j, v i j * p j = 0 for all i, and it is contained in the e₃ line iff every
such p has p 0 = 0 and p 1 = 0. Regularity of the sequence on the k[t]-module k[Σ] is expressed
as regularity (Mathlib's RingTheory.Sequence.IsRegular, including the condition that the
quotient is nonzero) of the list of images of the forms in k[Σ], acting on k[Σ] itself; since
the k[t]-action factors through these images, the two notions agree.
-/

namespace OMA.S_mo_504129

open MvPolynomial

/-- The Stanley-Reisner ideal (x₀x₃, x₀x₄, x₁x₃, x₁x₄) of the bow-tie fan. -/
noncomputable def srIdeal (k : Type*) [Field k] : Ideal (MvPolynomial (Fin 5) k) :=
  Ideal.span {X 0 * X 3, X 0 * X 4, X 1 * X 3, X 1 * X 4}

/-- The Stanley-Reisner ring k[Σ]. -/
abbrev SR (k : Type*) [Field k] := MvPolynomial (Fin 5) k ⧸ srIdeal k

/-- Image in k[Σ] of the linear form c 0 * t₁ + c 1 * t₂ + c 2 * t₃, using
t₁ ↦ x₀ - x₃, t₂ ↦ x₁ - x₄, t₃ ↦ x₂. -/
noncomputable def formImage {k : Type*} [Field k] (c : Fin 3 → k) : SR k :=
  Ideal.Quotient.mk (srIdeal k)
    (C (c 0) * (X 0 - X 3) + C (c 1) * (X 1 - X 4) + C (c 2) * X 2)

/-- The vanishing locus in k³ of the forms v i is contained in the e₃ line. -/
def LocusInE3Line {k : Type*} [Field k] {m : ℕ} (v : Fin m → Fin 3 → k) : Prop :=
  ∀ p : Fin 3 → k, (∀ i, ∑ j, v i j * p j = 0) → p 0 = 0 ∧ p 1 = 0

theorem main :
    ∀ (k : Type) [Field k] (m : ℕ) (v : Fin m → Fin 3 → k), LinearIndependent k v →
      (RingTheory.Sequence.IsRegular (SR k) (List.ofFn fun i => formImage (v i)) ↔
        ¬ LocusInE3Line v) := by
  sorry

end OMA.S_mo_504129
