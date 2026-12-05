import Mathlib

/-!
# Norm under Gelfand map vs norm under left regular representation on `l^p`

Source: https://mathoverflow.net/questions/430533
Credit: @xor2k

The post, quoted (formulas transcribed to plain text):

'Let G be a discrete commutative group. Let p in [1, infinity) and consider the left regular
representation lambda : l^1(G) -> B(l^p(G)); that is lambda(x) y := x * y, where
(x * y)(g) = sum_{h in G} x(h) y(h^{-1} g) for x in l^1(G) and y in l^p(G). It's well known that
|| lambda(x) y ||_p <= || x ||_1 || y ||_p. Now consider the Gelfand map
gamma : l^1(G) -> C(Omega(l^1(G))) defined as gamma(x)(omega) = omega(x) for all x in l^1(G) and
omega in Omega(l^1(G)) = { non-zero multiplicative functionals l^1(G) -> C }.
Question: Is it true that || gamma(x) ||_infty <= || lambda(x) || for any x in l^1(G)?'

The asker adds that equality holds for `p = 2` and that no general argument was found. The April
2024 data dump contains no answer to this question; later answers were not available.

`main` is the claim asked about: for every commutative group `G`, every `p` in `[1, infinity)`,
every `x` in `l^1(G)` and every non-zero multiplicative linear functional `omega` on `l^1(G)`,
`|omega(x)|` is at most the operator norm of `lambda(x)` on `l^p(G)`.

Reading choices.
* `G` is any commutative group (of any cardinality); discrete means that no topology is used.
* `l^1(G)` and `l^p(G)` are Mathlib's `lp (fun _ : G => ℂ) 1` and `lp (fun _ : G => ℂ) p` with
  `p : ENNReal`, `1 <= p`, `p` not infinite.
* `conv x y` is the convolution of the post, `(x * y)(g) = sum_h x(h) y(h^{-1} g)`, as a function
  on `G` (the sum is a `tsum`; it converges absolutely when `x` is in `l^1` and `y` is bounded).
* A non-zero multiplicative functional is a linear map `omega : l^1(G) -> ℂ` which is not zero
  and satisfies `omega(a * b) = omega(a) omega(b)`. Continuity is NOT assumed (it is automatic,
  and the proof has to show it). Since the product of `l^1(G)` is not a Mathlib instance,
  multiplicativity is expressed through elements `c` of `l^1(G)` whose values are those of
  `conv a b` (such a `c` exists for all `a`, `b`, as `l^1(G)` is closed under convolution).
* `|| gamma(x) ||_infty` is the supremum of `|omega(x)|` over all such `omega`, so the inequality
  says that `|omega(x)|` is at most `|| lambda(x) ||` for each of them.
* `|| lambda(x) ||` is the operator norm, the least `C` with `|| x * y ||_p <= C || y ||_p` for all
  `y` in `l^p(G)`. The inequality `|omega(x)| <= || lambda(x) ||` is therefore stated as: every
  real `C` with `|| x * y ||_p <= C || y ||_p` for all `y` in `l^p(G)` satisfies `|omega(x)| <= C`.
  Here `x * y` enters as an element `z` of `l^p(G)` whose values are those of `conv x y` (it
  exists for every `y`, by the well known inequality quoted in the post).
-/

namespace OMA.S_mo_430533

open scoped ENNReal

/-- The convolution of the post: `(x * y)(g) = sum_{h in G} x(h) y(h^{-1} g)`. -/
noncomputable def conv {G : Type*} [Group G] (x y : G → ℂ) : G → ℂ :=
  fun g => ∑' h : G, x h * y (h⁻¹ * g)

/-- `omega` is a non-zero multiplicative (linear) functional on the convolution algebra
`l^1(G)`. -/
def IsCharacter {G : Type*} [Group G] (ω : lp (fun _ : G => ℂ) 1 →ₗ[ℂ] ℂ) : Prop :=
  ω ≠ 0 ∧
    ∀ a b c : lp (fun _ : G => ℂ) 1, (∀ g : G, c g = conv (fun h => a h) (fun h => b h) g) →
      ω c = ω a * ω b

/-- `C` bounds the operator norm of `lambda(x) : y ↦ x * y` on `l^p(G)`. -/
def IsOpBound {G : Type*} [Group G] (p : ℝ≥0∞) (x : lp (fun _ : G => ℂ) 1) (C : ℝ) : Prop :=
  ∀ y z : lp (fun _ : G => ℂ) p, (∀ g : G, z g = conv (fun h => x h) (fun h => y h) g) →
    ‖z‖ ≤ C * ‖y‖

/-- For a commutative group `G`, `p` in `[1, infinity)`, `x` in `l^1(G)` and a non-zero
multiplicative functional `omega` of `l^1(G)`: `|omega(x)| <= || lambda(x) ||`, the operator norm
of convolution by `x` on `l^p(G)`. -/
theorem main :
    ∀ (G : Type*) [CommGroup G] (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ (x : lp (fun _ : G => ℂ) 1) (ω : lp (fun _ : G => ℂ) 1 →ₗ[ℂ] ℂ), IsCharacter ω →
        ∀ C : ℝ, IsOpBound p x C → ‖ω x‖ ≤ C := by
  sorry

end OMA.S_mo_430533
