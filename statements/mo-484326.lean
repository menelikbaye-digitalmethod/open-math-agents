import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Order.Interval.Set.Defs

/-!
# Is there any real connection between homology and the sewing lemma/boundary operator in rough paths theory?

Source: https://mathoverflow.net/questions/484326
Credit: @yhay81

The question lets `Δ₁ᵀ, Δ₂ᵀ` be the `1`- and `2`-simplices of `[0, T]` and `C_i` the continuous
functions `Δᵢᵀ → V` for a real vector space `V`, with `(∂f)_{s,t} = f(t) - f(s)` for `f ∈ C₁`
and `(∂g)_{s,u,t} = g_{s,t} - g_{s,u} - g_{u,t}` for `g ∈ C₂`, and then says: "It is easy to
check the following proposition. (Proposition) For `g ∈ C₂` we have `∂g = 0` iff there is some
`f ∈ C₁` with `g = ∂f`." That proposition is stated here.

`V` is a real normed space (so that continuity makes sense), `Δ₁ᵀ = [0, T]` and
`Δ₂ᵀ = {(s, t) : 0 ≤ s ≤ t ≤ T}`; a function on a simplex is given by a function on `ℝ` resp.
`ℝ × ℝ` that is continuous on the simplex, and only its values there matter.

Not stated here: the sewing lemma, its converse, and the question about a homological
interpretation.
-/

namespace OMA.S_mo_484326

/-- The `2`-simplex `{(s, t) : 0 ≤ s ≤ t ≤ T}`. -/
def Δ₂ (T : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}

/-- `∂g = 0` on the `3`-simplex iff `g = ∂f` for a continuous `f` on `[0, T]`. -/
theorem main :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (T : ℝ) (g : ℝ × ℝ → V),
      ContinuousOn g (Δ₂ T) →
        ((∀ s u t : ℝ, 0 ≤ s → s ≤ u → u ≤ t → t ≤ T → g (s, t) - g (s, u) - g (u, t) = 0) ↔
          ∃ f : ℝ → V, ContinuousOn f (Set.Icc 0 T) ∧
            ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → g (s, t) = f t - f s) := by
  sorry

end OMA.S_mo_484326
