import Mathlib

/-!
# Kopell's lemma in dimension two

Source: https://mathoverflow.net/questions/168550

Question: Kopell's lemma says that if `f` and `g` are commuting `C²` diffeomorphisms of `[0, ∞)`
with `f(x) < x` for every `x > 0` and `g(p) = p` for some `p > 0`, then `g` is the identity. In
dimension two, let `f, g : ℝ² → ℝ²` be commuting `C²` diffeomorphisms with `f(0) = g(0) = 0`,
where `f` is a contraction near `0`: some open `U ∋ 0` has `closure (f(U)) ⊆ U` and
`⋂_{n ≥ 0} fⁿ(U) = {0}`. Let `c₀ ⊆ U` be a simple closed curve around `0` that `g` fixes
pointwise, so that `g` also fixes the curves `cᵢ = fⁱ(c₀)` pointwise. Can there be a simple closed
curve `c` around `0`, lying between `c₀` and `c₁`, such that `g(c)` is inside `c`? The asker
expects that, as in dimension one, the regularity of `f` and `g` rules this out; `main` states
that it does.

Conventions:
* `ℝ²` is `EuclideanSpace ℝ (Fin 2)`. A `C²` diffeomorphism is a homeomorphism that is `C²` and
  has a `C²` inverse.
* A simple closed curve is the image of a continuous injective map from the circle. The inside of
  a set `S` is the set of points off `S` whose connected component in the complement of `S` is
  bounded; for a simple closed curve it is the bounded component of the complement given by the
  Jordan curve theorem. A curve is around `0` when `0` is inside it.
* The question takes the curves `cᵢ` to be nested (concentric); this is the hypothesis that
  `c₁ = f(c₀)` lies inside `c₀`. The region between `c₀` and `c₁` is the closed annulus of points
  on or inside `c₀` that are not inside `c₁`. A curve that meets `c₀` or `c₁` meets its image under
  `g`, since `g` fixes `c₀` and `c₁` pointwise, so taking the open annulus instead changes nothing.
* `g(c)` is inside `c` when every point of `g(c)` is inside `c`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_168550

/-- The inside of a set `S` of the plane: the points off `S` whose connected component in the
complement of `S` is bounded. For a simple closed curve this is its interior domain. -/
def inside (S : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ x)}

/-- `S` is a simple closed curve: the image of a continuous injective map from the circle. -/
def IsSimpleClosedCurve (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ γ : Circle → EuclideanSpace ℝ (Fin 2), Continuous γ ∧ Function.Injective γ ∧ Set.range γ = S

theorem main :
    ∀ f g : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ 2 f → ContDiff ℝ 2 f.symm → ContDiff ℝ 2 g → ContDiff ℝ 2 g.symm →
      (∀ x, f (g x) = g (f x)) → f 0 = 0 → g 0 = 0 →
      ∀ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U → 0 ∈ U → closure (f '' U) ⊆ U →
        ⋂ n : ℕ, (⇑f)^[n] '' U = {0} →
      ∀ c₀ : Set (EuclideanSpace ℝ (Fin 2)), IsSimpleClosedCurve c₀ → c₀ ⊆ U → 0 ∈ inside c₀ →
        (∀ x ∈ c₀, g x = x) → f '' c₀ ⊆ inside c₀ →
      ∀ c : Set (EuclideanSpace ℝ (Fin 2)), IsSimpleClosedCurve c → 0 ∈ inside c →
        c ⊆ (c₀ ∪ inside c₀) \ inside (f '' c₀) →
          ¬ g '' c ⊆ inside c := by
  sorry

end OMA.S_mo_168550
