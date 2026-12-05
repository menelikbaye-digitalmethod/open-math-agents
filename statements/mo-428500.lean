import Mathlib

/-! # Finite-dimensional representations of quantum SU(2)
Source: https://mathoverflow.net/questions/428500
-/

namespace OMA.S_mo_428500

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Matrices for the four generators α, α*, γ, γ* of the polynomial algebra
of SU_q(2). The stars are generator names, not matrix adjoints: modules
need not be *-representations. -/
structure Rep (q : ℂ) (n : ℕ) where
  a : Mat n
  d : Mat n
  b : Mat n
  c : Mat n
  bc : b * c = c * b
  ab : a * b = q • (b * a)
  ac : a * c = q • (c * a)
  bd : b * d = q • (d * b)
  cd : c * d = q • (d * c)
  da : d * a = 1 - b * c
  ad : a * d = 1 - q^2 • (b * c)

/-- Data describing the modules: an invertible operator and a commuting
pair in the q-eigenspace of its conjugation action. -/
structure Data (q : ℂ) (n : ℕ) where
  a : (Mat n)ˣ
  b : Mat n
  c : Mat n
  bc : b * c = c * b
  ab : (a : Mat n) * b = q • (b * (a : Mat n))
  ac : (a : Mat n) * c = q • (c * (a : Mat n))

/-- Classification by simultaneous similarity of the data, with no
semisimplicity or adjoint condition. Here q is in the usual compact range. -/
theorem main : ∀ (r : ℝ), 0 < |r| → |r| < 1 → ∀ n,
    let q : ℂ := r
    ∃ e : Rep q n ≃ Data q n,
      (∀ x, ((e x).a : Mat n) = x.a ∧ (e x).b = x.b ∧ (e x).c = x.c) ∧
      (∀ x y : Rep q n, (∃ s : (Mat n)ˣ,
        (s : Mat n) * x.a = y.a * (s : Mat n) ∧
        (s : Mat n) * x.d = y.d * (s : Mat n) ∧
        (s : Mat n) * x.b = y.b * (s : Mat n) ∧
        (s : Mat n) * x.c = y.c * (s : Mat n)) ↔
        (∃ s : (Mat n)ˣ,
        (s : Mat n) * ((e x).a : Mat n) = ((e y).a : Mat n) * (s : Mat n) ∧
        (s : Mat n) * (e x).b = (e y).b * (s : Mat n) ∧
        (s : Mat n) * (e x).c = (e y).c * (s : Mat n))) := by
  sorry

end OMA.S_mo_428500
