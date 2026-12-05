import Mathlib

/-!
# Lower bound for Quermassintegrals

Source: https://mathoverflow.net/questions/198048
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Let `W_0(K), …, W_n(K)` be the quermassintegrals of a convex body `K ⊂ ℝⁿ`, so that `W_0(K)` is the
volume `V(K)` and `W_n(K)` is the volume of the Euclidean unit ball. If `K ⊆ L` are convex bodies,
then `W_i(K) ≤ W_i(L)`. The source asks whether there is an estimate from below for
`W_i(L) − W_i(K)`, for `i < n`, in terms of `V(L) − V(K)`, noting that the case `i = 0` is evident.
In a comment the asker confirms that `K ⊆ L` is assumed.

`main` states the affirmative answer in its weakest form: for all `n` and `i < n` there is a
function `f`, positive on `(0, ∞)`, such that `f (V(L) − V(K)) ≤ W_i(L) − W_i(K)` for all convex
bodies `K ⊆ L` in `ℝⁿ` with `V(K) < V(L)`. No monotonicity, continuity or particular form
(such as `c · δ^α`) is required of `f`, and `f` may depend on `n` and `i`. Any estimate of the kind
the source asks for gives such an `f`, so a refutation of `main` rules out every such estimate.

Not stated: the asker's follow-up in a comment, a different inequality for mixed quermassintegrals
`W_i(K, M) − W_i(K, L) ≥ c_n W_i(K)^((n−i−1)/(n−i)) (V(M)^(1/n) − V(L)^(1/n))` for `L ⊆ M`.

Conventions.
* Space: `EuclideanSpace ℝ (Fin n)`, with `V = MeasureTheory.volume` (Lebesgue measure),
  taken as a real number with `ENNReal.toReal`. Convex bodies are compact, so their volumes are
  finite and `toReal` loses nothing.
* A convex body is a compact convex set with nonempty interior. The source's phrase
  `with empty interior` is a slip for `nonempty interior`, the standard definition: with empty
  interior every volume is `0` and the question is void.
* Quermassintegrals are the coefficients of the Steiner polynomial. Writing `B` for the closed
  Euclidean unit ball, Steiner's formula says that for a convex body `K` the volume `V(K + t B)`
  is, for `t ≥ 0`, a polynomial in `t`, namely `∑_{i=0}^n (n choose i) W_i(K) tⁱ`; this is the
  standard definition of `W_i` (equivalently, `W_i(K)` is the mixed volume `V(K[n−i], B[i])`).
  It matches the source's normalisation: `W_0(K) = V(K)` (put `t = 0`) and `W_n(K) = V(B)`.
  Other normalisations (such as intrinsic volumes) differ from `W_i` by a positive factor
  depending only on `n` and `i`, which `f` can absorb, so they do not change `main`.
  `W i K` is defined as `p.coeff i / (n choose i)` for a polynomial `p` with
  `V(K + t B) = p(t)` for all `t ≥ 0`, and as `0` if there is none. Two polynomials agreeing on
  `[0, ∞)` are equal, so `p` is unique when it exists. By Steiner's formula it exists for every
  convex body, so on convex bodies `W i K` is the standard quermassintegral. The fallback value
  `0` is never used on convex bodies.
* Minkowski sums `K + t • B` are the pointwise sums of sets (`open Pointwise`).
* The equality case `V(K) = V(L)` is excluded: there `V(L) − V(K) = 0` and there is nothing to
  estimate (for convex bodies `K ⊆ L` it forces `K = L`).
-/

namespace OMA.S_mo_198048

open MeasureTheory
open scoped Pointwise

/-- A convex body in `ℝⁿ`: a compact convex set with nonempty interior. -/
def IsConvexBody {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- The volume `V(K)` (Lebesgue measure) as a real number. -/
noncomputable def vol {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (volume K).toReal

/-- `p` is a Steiner polynomial of `K`: `V(K + t B) = p(t)` for every `t ≥ 0`, where `B` is the
closed Euclidean unit ball. -/
def IsSteinerPolynomial {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (p : Polynomial ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    vol (K + t • Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) = p.eval t

open Classical in
/-- The quermassintegral `W_i(K)`: the coefficient of `tⁱ` in the Steiner polynomial of `K`,
divided by `n choose i`, so that `V(K + t B) = ∑ (n choose i) W_i(K) tⁱ` (and `0` if `K` has no
Steiner polynomial, which never happens for convex bodies). -/
noncomputable def W {n : ℕ} (i : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  if h : ∃ p : Polynomial ℝ, IsSteinerPolynomial K p then
    (Classical.choose h).coeff i / (n.choose i : ℝ)
  else 0

/-- For `i < n` there is a lower estimate of `W_i(L) − W_i(K)` in terms of `V(L) − V(K)` alone:
a function `f`, positive on `(0, ∞)`, with `f (V(L) − V(K)) ≤ W_i(L) − W_i(K)` for all convex
bodies `K ⊆ L` with `V(K) < V(L)`. -/
theorem main :
    ∀ n i : ℕ, i < n → ∃ f : ℝ → ℝ, (∀ δ : ℝ, 0 < δ → 0 < f δ) ∧
      ∀ K L : Set (EuclideanSpace ℝ (Fin n)), IsConvexBody K → IsConvexBody L → K ⊆ L →
        vol K < vol L → f (vol L - vol K) ≤ W i L - W i K := by
  sorry

end OMA.S_mo_198048
