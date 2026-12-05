import Mathlib

/-!
# The restriction estimate under Bourgain's condition

Source: Guo, Wang and Zhang, https://arxiv.org/abs/2210.05851
Credit: @romechenko

The conjecture following Theorem 1.1 asks for (1.4) throughout the restriction
range. We use the coordinate-invariant test (2.3) from Theorem 2.1 for
Bourgain's condition. The phase is defined on the ambient product for the
integral, with smoothness required only on the product of open unit balls.
-/

namespace OMA.S_arxiv_2210_05851

open MeasureTheory Set
open scoped ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Domain (m : ℕ) := Space (m + 1) × Space m
abbrev Hessian (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

def unitDomain (m : ℕ) : Set (Domain m) :=
  Metric.ball 0 1 ×ˢ Metric.ball 0 1

noncomputable def coordDeriv {n : ℕ} (f : Space n → ℝ) (x : Space n) (i : Fin n) : ℝ :=
  fderiv ℝ f x (PiLp.single 2 i 1)

/-- The wedge of the mixed-derivative columns, identified with a vector by
taking the determinant after adjoining each coordinate basis vector. -/
noncomputable def normal {m : ℕ} (φ : Domain m → ℝ) (p : Domain m) : Space (m + 1) :=
  WithLp.toLp 2 (fun i : Fin (m + 1) =>
    (Matrix.of (fun (k l : Fin (m + 1)) =>
      Fin.lastCases (if k = i then (1 : ℝ) else 0)
        (fun j : Fin m => coordDeriv (fun z => coordDeriv (fun x => φ (x, z)) p.1 k) p.2 j)
        l)).det)

noncomputable def frequencyHessian {m : ℕ} (φ : Domain m → ℝ) (p : Domain m) : Hessian m :=
  Matrix.of (fun i j =>
    coordDeriv (fun z => coordDeriv (fun w => φ (p.1, w)) z i) p.2 j)

/-- Differentiate in the spatial variables along the indicated vector field.
A second application differentiates the vector field in the first application. -/
noncomputable def along {m : ℕ} (V : Domain m → Space (m + 1))
    (H : Domain m → Hessian m) (p : Domain m) : Hessian m :=
  Matrix.of (fun i j => fderiv ℝ (fun x => H (x, p.2) i j) p.1 (V p))

noncomputable def oscillatory {m : ℕ} (φ a : Domain m → ℝ) (N : ℝ)
    (f : Space m → ℂ) (x : Space (m + 1)) : ℂ :=
  ∫ z, Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (a (x, z) : ℂ)

/-- The spatial dimension in the paper is `n = m + 1`. The mixed-rank
condition (H1) is expressed by the wedge being nonzero. The determinant
in (H2) is the determinant of the first derivative along that wedge. -/
theorem main :
    ∀ (m : ℕ), 1 ≤ m → ∀ (φ a : Domain m → ℝ),
      ContDiffOn ℝ ∞ φ (unitDomain m) →
      ContDiff ℝ ∞ a → tsupport a ⊆ unitDomain m →
      (∀ p ∈ unitDomain m, normal φ p ≠ 0) →
      (∀ p ∈ tsupport a, (along (normal φ) (frequencyHessian φ) p).det ≠ 0) →
      (∀ p ∈ unitDomain m, ∃ c : ℝ,
        along (normal φ) (along (normal φ) (frequencyHessian φ)) p =
          c • along (normal φ) (frequencyHessian φ) p) →
      ∀ q : ℝ, 2 * ((m : ℝ) + 1) / (m : ℝ) < q →
        ∃ C : ℝ, 0 < C ∧
          ∀ (N : ℝ), 1 ≤ N → ∀ f : Space m → ℂ, MemLp f ⊤ volume →
            eLpNorm (oscillatory φ a N f) (ENNReal.ofReal q) volume ≤
              ENNReal.ofReal (C * Real.rpow N (-((m : ℝ) + 1) / q)) *
                eLpNorm f ⊤ volume := by
  sorry

end OMA.S_arxiv_2210_05851
