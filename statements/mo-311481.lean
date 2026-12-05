import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Support

/-!
Problem: mo-311481 — Positive splitting of Sobolev convergence
Source: https://mathoverflow.net/questions/311481
LeftToSolve: https://lefttosolve.com/p/mo-311481

Let `f, g, h ∈ H¹(ℝⁿ)` be non-negative Sobolev functions such that `f² = g² + h²` a.e.,
and let `(f_k)` be a sequence of non-negative functions in `H¹(ℝⁿ)` converging strongly
to `f` in `H¹(ℝⁿ)`. Do there exist non-negative functions `g_k, h_k ∈ H¹(ℝⁿ)` such that
`f_k² = g_k² + h_k²` a.e. for every `k`, and `g_k → g`, `h_k → h` strongly in `H¹(ℝⁿ)`?
-/

namespace OMA.S_mo_311481

open MeasureTheory

/-- `v` is the `i`-th weak partial derivative of `u` in `L²(ℝⁿ)`. -/
def IsWeakDeriv {n : ℕ} (u : (Fin n → ℝ) → ℝ) (i : Fin n) (v : (Fin n → ℝ) → ℝ) : Prop :=
  MemLp v 2 (volume : Measure (Fin n → ℝ)) ∧
  ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∫ x, u x * fderiv ℝ φ x (Pi.single i 1) = - ∫ x, v x * φ x

/-- `u ∈ H¹(ℝⁿ)`: `u ∈ L²(ℝⁿ)` and every coordinate `i : Fin n` has a weak partial
derivative in `L²(ℝⁿ)`. -/
def InH1 {n : ℕ} (u : (Fin n → ℝ) → ℝ) : Prop :=
  MemLp u 2 (volume : Measure (Fin n → ℝ)) ∧
  ∀ i : Fin n, ∃ v : (Fin n → ℝ) → ℝ, IsWeakDeriv u i v

/-- Strong convergence `u_k → u₀` in `H¹(ℝⁿ)`: `u_k, u₀ ∈ H¹(ℝⁿ)`, `‖u_k - u₀‖_{L²} → 0`,
and for each coordinate `i : Fin n` their weak derivatives satisfy
`‖∂_i u_k - ∂_i u₀‖_{L²} → 0`. -/
def TendstoH1 {n : ℕ} (u : ℕ → (Fin n → ℝ) → ℝ) (u₀ : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ k, MemLp (u k) 2 (volume : Measure (Fin n → ℝ))) ∧
  MemLp u₀ 2 (volume : Measure (Fin n → ℝ)) ∧
  Filter.Tendsto (fun k => eLpNorm (fun x => u k x - u₀ x) 2 (volume : Measure (Fin n → ℝ)))
    Filter.atTop (nhds 0) ∧
  ∀ i : Fin n, ∃ (v : ℕ → (Fin n → ℝ) → ℝ) (v₀ : (Fin n → ℝ) → ℝ),
    (∀ k, IsWeakDeriv (u k) i (v k)) ∧
    IsWeakDeriv u₀ i v₀ ∧
    Filter.Tendsto (fun k => eLpNorm (fun x => v k x - v₀ x) 2 (volume : Measure (Fin n → ℝ)))
      Filter.atTop (nhds 0)

/--
If `f, g, h ∈ H¹(ℝⁿ)` are non-negative Sobolev functions with `f² = g² + h²` a.e.,
and `(f_k)` is a sequence of non-negative Sobolev functions converging strongly to `f`
in `H¹(ℝⁿ)`, do there exist non-negative Sobolev functions `g_k, h_k ∈ H¹(ℝⁿ)` such that
`f_k² = g_k² + h_k²` a.e. for all `k`, and `g_k → g`, `h_k → h` strongly in `H¹(ℝⁿ)`?
-/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (f g h : (Fin n → ℝ) → ℝ),
      InH1 f → InH1 g → InH1 h →
      (∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), 0 ≤ f x) →
      (∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), 0 ≤ g x) →
      (∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), 0 ≤ h x) →
      (∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), (f x) ^ 2 = (g x) ^ 2 + (h x) ^ 2) →
      ∀ (fSeq : ℕ → (Fin n → ℝ) → ℝ),
        (∀ k, ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), 0 ≤ fSeq k x) →
        TendstoH1 fSeq f →
        ∃ (gSeq hSeq : ℕ → (Fin n → ℝ) → ℝ),
          (∀ k, ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), 0 ≤ gSeq k x) ∧
          (∀ k, ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), 0 ≤ hSeq k x) ∧
          (∀ k, ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)),
            (fSeq k x) ^ 2 = (gSeq k x) ^ 2 + (hSeq k x) ^ 2) ∧
          TendstoH1 gSeq g ∧
          TendstoH1 hSeq h := by
  sorry

end OMA.S_mo_311481
