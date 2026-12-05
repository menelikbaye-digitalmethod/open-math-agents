import Mathlib

/-!
# Chain rule for the Clarke generalized directional derivative

Source: https://mathoverflow.net/questions/355666

For a strictly differentiable map `f : E → F` at `x` with derivative `f'` and a
real-valued function `g : F → ℝ` that is locally Lipschitz near `f x`, the Clarke
generalized directional derivative satisfies the two-sided chain rule inequality
`-g°(f x; -f' v) ≤ (g ∘ f)°(x; v) ≤ g°(f x; f' v)`, with equality whenever the
one-sided directional derivative of `g` at `f x` along `f' v` equals `g°(f x; f' v)`.
Moreover, strict inequality can occur even for linear `f` and globally Lipschitz `g`.
-/

namespace OMA.S_mo_355666

/-- The Clarke generalized directional derivative of a real-valued function on a normed space. -/
noncomputable def clarkeDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x v : E) : ℝ :=
  Filter.limsup (fun p : E × ℝ => (f (p.1 + p.2 • v) - f p.1) / p.2)
    (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0))

/-- Chain rule for the Clarke generalized directional derivative: two-sided inequality,
equality under directional regularity, and existence of strict inequality. -/
theorem main :
    (∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        (f : E → F) (f' : E →L[ℝ] F) (g : F → ℝ) (x v : E),
        HasStrictFDerivAt f f' x →
        (∃ K : NNReal, ∃ s ∈ nhds (f x), LipschitzOnWith K g s) →
        -clarkeDeriv g (f x) (-(f' v)) ≤ clarkeDeriv (g ∘ f) x v ∧
        clarkeDeriv (g ∘ f) x v ≤ clarkeDeriv g (f x) (f' v) ∧
        (Filter.Tendsto (fun t : ℝ => (g (f x + t • f' v) - g (f x)) / t)
            (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (clarkeDeriv g (f x) (f' v))) →
          clarkeDeriv (g ∘ f) x v = clarkeDeriv g (f x) (f' v))) ∧
    (∃ (f : ℝ → ℝ × ℝ) (f' : ℝ →L[ℝ] ℝ × ℝ) (g : ℝ × ℝ → ℝ) (x v : ℝ) (K : NNReal),
        HasStrictFDerivAt f f' x ∧ LipschitzWith K g ∧
        clarkeDeriv (g ∘ f) x v < clarkeDeriv g (f x) (f' v)) := by
  sorry

end OMA.S_mo_355666
