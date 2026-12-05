import Mathlib

/-!
# Bounding a series of nested integrals

Source: https://mathoverflow.net/questions/300772
Credit: @xor2k

Setting of the post: f(t) = cos(omega_1 t) A_1 + cos(omega_2 t) A_2 for t >= 0, with A_1, A_2 real
square matrices and omega_1, omega_2 positive numbers, and the series of nested integrals
S(t) = sum_{n >= 1} int_0^t f(t_1) ( int_0^{t_1} f(t_2) ... ( int_0^{t_{n-1}} f(t_n) dt_n ) ... dt_2 ) dt_1.
For omega_1 = omega_2 the post notes the bound ||S(t)|| <= exp(2 alpha / omega-bar) - 1 for the 2-norm,
where alpha := max{||A_1||, ||A_2||}.

The question asked (quoted exactly):
'My question. With reference to the case omega_1 != omega_2 does the following upper bound hold true
||S(t)|| <= exp(2 alpha / omega-bar) - 1 where omega-bar := min{omega_1, omega_2}?'

Reading choices:
* The matrices are real d x d for an arbitrary size d; omega_1, omega_2 > 0 with omega_1 != omega_2;
  the bound is claimed for every t >= 0 (the post defines f for t >= 0).
* ||.|| is the matrix 2-norm, i.e. the operator norm induced by the Euclidean norm (Mathlib's scoped
  instance Matrix.Norms.L2Operator), both in alpha and in ||S(t)||, as in the post.
* The n-fold nested integral is I_n(t), defined by I_0(t) = 1 (identity matrix) and
  I_{n+1}(t) = int_0^t f(s) I_n(s) ds, so I_1(t) = int_0^t f(s) ds, and I_n is exactly the n-th term of
  the series. Matrix-valued interval integrals are taken entrywise (all integrands are continuous, so
  this is the usual matrix integral). S(t) is the entrywise sum sum_{n >= 1} I_n(t), a tsum of reals;
  the series always converges absolutely (its n-th term is bounded by (2 alpha t)^n / n!).
* The bracketed follow-up (another bound depending on omega-bar) and the later 'simplifying assumption'
  ([A_1, A_2] skew-symmetric, posed as a further question 'Does this assumption lead to a
  simplification?') are not part of the stated claim.
Disclosure: the dump of the page (to April 2024) has one answer (not accepted), a comment pointing to the
Magnus expansion; it does not settle the question. Later answers were not available.
-/

namespace OMA.S_mo_300772

open scoped Matrix.Norms.L2Operator

/-- The matrix function f(t) = cos(omega_1 t) A_1 + cos(omega_2 t) A_2. -/
noncomputable def f {d : ℕ} (A₁ A₂ : Matrix (Fin d) (Fin d) ℝ) (ω₁ ω₂ : ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Real.cos (ω₁ * t) • A₁ + Real.cos (ω₂ * t) • A₂

/-- The n-fold nested integral: I 0 t = 1 and I (n+1) t = int_0^t f(s) * I n s ds (entrywise). -/
noncomputable def I {d : ℕ} (A₁ A₂ : Matrix (Fin d) (Fin d) ℝ) (ω₁ ω₂ : ℝ) :
    ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ
  | 0 => fun _ => 1
  | n + 1 => fun t => Matrix.of fun i j =>
      ∫ s in (0 : ℝ)..t, (f A₁ A₂ ω₁ ω₂ s * I A₁ A₂ ω₁ ω₂ n s) i j

/-- The series S(t) = sum over n >= 1 of the n-fold nested integrals (entrywise sum). -/
noncomputable def S {d : ℕ} (A₁ A₂ : Matrix (Fin d) (Fin d) ℝ) (ω₁ ω₂ : ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∑' n : ℕ, I A₁ A₂ ω₁ ω₂ (n + 1) t i j

theorem main : ∀ (d : ℕ) (A₁ A₂ : Matrix (Fin d) (Fin d) ℝ) (ω₁ ω₂ : ℝ),
    0 < ω₁ → 0 < ω₂ → ω₁ ≠ ω₂ → ∀ t : ℝ, 0 ≤ t →
      ‖S A₁ A₂ ω₁ ω₂ t‖ ≤ Real.exp (2 * max ‖A₁‖ ‖A₂‖ / min ω₁ ω₂) - 1 := by
  sorry

end OMA.S_mo_300772
