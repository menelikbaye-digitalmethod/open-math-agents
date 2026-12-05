import Mathlib

/-!
# Completeness of the polynomial direct Lyapunov instability test

Source: https://arxiv.org/abs/2303.04446
Credit: @marcusbuffett

The abstract conjectures that the instability tests are necessary as well as
sufficient, based on the numerical comparisons in Section V. We formulate necessity for the direct test of Theorem 3, for a scalar ODE
and the Legendre hierarchy, even on systems with strictly growing modes. We allow the
truncation order to depend on the system. In a basis of the space of polynomials of
degree less than the order, a symmetric bilinear form is the matrix (Psi^+_n).
Its positivity and its strictly negative derivative on states satisfying the two
boundary conditions are exactly the two feasibility conditions in the theorem.
Changing from Legendre coordinates does not change those conditions.
-/

namespace OMA.S_arxiv_2303_04446

open Polynomial

structure System where
  diffusion : ℝ
  reaction : ℝ
  length : ℝ
  sensor : ℝ
  a : ℝ
  b : ℝ
  c : ℝ

def GrowingMode (S : System) : Prop :=
  ∃ (rate x : ℝ) (z : ℝ → ℝ), 0 < rate ∧ ContDiff ℝ 2 z ∧
    (x ≠ 0 ∨ ∃ t ∈ Set.Ioo 0 S.length, z t ≠ 0) ∧
    z 0 = S.c * x ∧ z S.length = 0 ∧
    S.a * x + S.b * deriv z S.sensor = rate * x ∧
    ∀ t ∈ Set.Ioo 0 S.length, S.diffusion * deriv (deriv z) t + S.reaction * z t = rate * z t

abbrev States (n : ℕ) := ℝ × degreeLT ℝ n

noncomputable def diff (n : ℕ) : degreeLT ℝ n →ₗ[ℝ] degreeLT ℝ n where
  toFun p := ⟨(p : Polynomial ℝ).derivative,
    mem_degreeLT.2 (degree_derivative_le.trans_lt (mem_degreeLT.1 p.property))⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

noncomputable def generator (S : System) (n : ℕ) : States n →ₗ[ℝ] States n where
  toFun v := (S.a * v.1 + S.b * ((diff n v.2 : degreeLT ℝ n) : Polynomial ℝ).eval S.sensor,
    S.diffusion • diff n (diff n v.2) + S.reaction • v.2)
  map_add' u v := by
    apply Prod.ext
    · simp [mul_add]
      ring
    · simp [smul_add, add_add_add_comm]
  map_smul' r u := by
    apply Prod.ext
    · simp [Algebra.smul_def, smul_eq_mul]
      ring
    · simp [smul_add, smul_smul, mul_comm]

def Boundary (S : System) {n : ℕ} (v : States n) : Prop :=
  (v.2 : Polynomial ℝ).eval 0 = S.c * v.1 ∧ (v.2 : Polynomial ℝ).eval S.length = 0

def Feasible (S : System) (n : ℕ) : Prop :=
  ∃ Q : LinearMap.BilinForm ℝ (States n),
    (∀ u v, Q u v = Q v u) ∧
    (∀ v ≠ 0, 0 < Q v v) ∧
    (∀ v ≠ 0, Boundary S v → Q (generator S n v) v < 0)

theorem main :
    ∀ S : System, 0 < S.diffusion → 0 < S.length → 0 ≤ S.sensor → S.sensor ≤ S.length →
      GrowingMode S → ∃ n > 0, ¬ Feasible S n := by sorry

end OMA.S_arxiv_2303_04446
