import Mathlib

/-!
# An extremum of the Jacobi elliptic function sn on a segment

Source: https://mathoverflow.net/questions/220164
Credit: Sudharsan Rajendiran

For 0 < k < 1 the function sn(·, k) increases on (0, K) from 0 to 1 and attains its global
maximum on (0, 2K) at u = K, where K = K(k) is the complete elliptic integral of the first kind.
The asker reports strong numerical evidence that this persists for complex k, and asks: for
|k| ≤ 1, k ≠ ±1, does u ↦ |sn(u, k)|, restricted to the segment from 0 to 2K in ℂ, attain its
global maximum at u = K? We state the expected positive answer.

Formalization conventions:
* K(k) = ∫₀¹ dt / √((1 - t²)(1 - k² t²)) with the principal square root; for |k| ≤ 1, k ≠ ±1,
  the radicand is never a nonpositive real for t ∈ [0, 1), so this is the analytic continuation
  of the real complete elliptic integral (it agrees with (π/2) ₂F₁(1/2, 1/2; 1; k²)).
* Mathlib has no Jacobi elliptic functions. sn(·, k) is the solution of w'' = -(1 + k²) w + 2 k² w³
  with w(0) = 0, w'(0) = 1 (equivalently (w')² = (1 - w²)(1 - k² w²)). Along the segment we use
  the real parameter x ∈ [0, 2], s(x) = sn(x K, k), which solves
  s'' = K² (-(1 + k²) s + 2 k² s³), s(0) = 0, s'(0) = K, and is unique by Picard-Lindelöf.
* The statement asserts that this solution exists on all of [0, 2] (sn has no pole on the
  segment) and that |s(x)| ≤ |s(1)| = |sn(K, k)| for all x ∈ (0, 2).
-/

namespace OMA.S_mo_220164

/-- The complete elliptic integral of the first kind, with the principal square root. -/
noncomputable def ellK (k : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, 1 / Complex.cpow ((1 - (t : ℂ) ^ 2) * (1 - k ^ 2 * (t : ℂ) ^ 2)) (1 / 2)

/-- s, with derivative s', solves s'' = K² (-(1 + k²) s + 2 k² s³) on [0, 2] with
s(0) = 0, s'(0) = K, where K = ellK k; then s(x) = sn(x K, k). -/
def IsSnPath (k : ℂ) (s s' : ℝ → ℂ) : Prop :=
  s 0 = 0 ∧ s' 0 = ellK k ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 2,
      HasDerivAt s (s' x) x ∧
      HasDerivAt s' (ellK k ^ 2 * (-(1 + k ^ 2) * s x + 2 * k ^ 2 * s x ^ 3)) x

theorem main :
    ∀ k : ℂ, ‖k‖ ≤ 1 → k ≠ 1 → k ≠ -1 →
      ∃ s s' : ℝ → ℂ, IsSnPath k s s' ∧
        ∀ x ∈ Set.Ioo (0 : ℝ) 2, ‖s x‖ ≤ ‖s 1‖ := by
  sorry

end OMA.S_mo_220164
