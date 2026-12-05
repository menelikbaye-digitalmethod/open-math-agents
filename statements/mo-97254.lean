import Mathlib

/-!
# A question about measures on groups

Source: https://mathoverflow.net/questions/97254
Credit: @LewisCrabtree

Let `G` be a finitely generated (in the asker's setting also amenable) group and `f : G → [0, 1]`.
Suppose there exist a finitely additive probability measure `μ` on `G × G` and a real number `L`
such that `∫ f(x * s * y) dμ(x, y) ≥ L` for all `s ∈ G`. Does there exist a finitely additive
probability measure `ν` on `G` such that `∫ f(x * s) dν(x) ≥ L` for all `s ∈ G`?

This is the only ask. The asker's optional extra datum (that `μ` is an iterated integral with a
left-invariant factor) is omitted from `main`, matching the boxed Question verbatim.
There are no posted answers and no comments (checked on 2026-11-29).

Translation notes:
* A finitely additive probability measure on a discrete set `X` is a nonnegative, finitely additive
  set function `μ : Set X → ℝ` with `μ ∅ = 0` and `μ Set.univ = 1`.
* Amenability of `G` is the standard existence of a left-invariant finitely additive probability
  measure on all subsets of `G`.
* For `f : X → [0, 1]`, the finitely additive (Dunford-Schwartz) integral `∫ f dμ` agrees with
  the layer-cake integral `∫ t in (0 : ℝ)..1, μ {x | t < f x}` (the integrand is antitone and
  bounded in `[0, 1]`, hence integrable; the two integrals coincide on all simple functions by
  finite additivity and extend to all `[0, 1]`-valued functions by uniform approximation).
* `main` states the affirmative answer for finitely generated amenable groups.
-/

namespace OMA.S_mo_97254

/-- A finitely additive probability measure on all subsets of a type `X`. -/
structure FinitelyAdditiveProb (X : Type*) where
  toFun : Set X → ℝ
  nonneg : ∀ A, 0 ≤ toFun A
  empty : toFun ∅ = 0
  univ : toFun Set.univ = 1
  add_disjoint : ∀ A B, Disjoint A B → toFun (A ∪ B) = toFun A + toFun B

/-- A group `G` is amenable if it admits a left-invariant finitely additive probability
measure on all subsets of `G`. -/
def Amenable (G : Type*) [Group G] : Prop :=
  ∃ μ : FinitelyAdditiveProb G,
    ∀ (g : G) (A : Set G), μ.toFun ((fun x => g * x) ⁻¹' A) = μ.toFun A

/-- The integral `∫ f dμ` of a function `f : X → [0, 1]` with respect to a finitely additive
probability measure `μ`, expressed via the layer-cake formula `∫ t in (0 : ℝ)..1, μ {x | t < f x}`. -/
noncomputable def faIntegral {X : Type*} (μ : FinitelyAdditiveProb X) (f : X → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, μ.toFun {x | t < f x}

theorem main :
    ∀ (G : Type) [Group G], Group.FG G → Amenable G →
      ∀ (f : G → ℝ), (∀ g, 0 ≤ f g ∧ f g ≤ 1) →
      ∀ (μ : FinitelyAdditiveProb (G × G)) (L : ℝ),
        (∀ s : G, L ≤ faIntegral μ (fun p => f (p.1 * s * p.2))) →
        ∃ ν : FinitelyAdditiveProb G,
          ∀ s : G, L ≤ faIntegral ν (fun x => f (x * s)) := by
  sorry

end OMA.S_mo_97254
