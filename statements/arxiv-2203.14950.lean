import Mathlib

/-!
# Symmetry and interpolation for the weighted Hilbert inequality

Wijit Yangjit, *On the Montgomery–Vaughan weighted generalization of Hilbert's
inequality*, Proposition 4.2, symmetry in (1) and parts (2)–(3). https://arxiv.org/abs/2203.14950

The statement works with admissible bounds for the finite quadratic form.
Reflecting the exponent about 1 preserves admissible bounds. Interpolating
exponents produces the geometric interpolation of their bounds. In particular,
every bound at exponent a is valid between a and 1 when 0 ≤ a ≤ 1.
-/

namespace OMA.S_arxiv_2203_14950

def gap (positions : ℤ → ℝ) (i : ℤ) : ℝ :=
  min (positions i - positions (i - 1)) (positions (i + 1) - positions i)

noncomputable def term {n : ℕ} (positions : ℤ → ℝ) (t : Fin n → ℝ) (a : ℝ)
    (ij : Fin n × Fin n) : ℝ :=
  let i : ℤ := (ij.1.val : ℤ) + 1
  let j : ℤ := (ij.2.val : ℤ) + 1
  if ij.1 = ij.2 then 0 else
    (gap positions i)^(2-a) * (gap positions j)^a * (t ij.1 * t ij.2 / (positions i - positions j)^2)

def bound (n : ℕ) (a C : ℝ) : Prop :=
  ∀ (positions : ℤ → ℝ), StrictMono positions → ∀ (t : Fin n → ℝ), (∀ i, 0 ≤ t i) →
    (∑ ij, term positions t a ij) ≤ C * ∑ i, (t i)^2

theorem main : ∀ n : ℕ,
    (∀ a C : ℝ, bound n a C ↔ bound n (2-a) C) ∧
    (∀ a b θ C D : ℝ, 0 < θ → θ < 1 → 0 ≤ C → 0 ≤ D →
      bound n a C → bound n b D →
      bound n (θ*a+(1-θ)*b) (C^θ * D^(1-θ))) ∧
    (∀ a b C : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → 0 ≤ C →
      bound n a C → bound n b C) := by
  sorry

end OMA.S_arxiv_2203_14950
