import Mathlib

/-!
# Liouville type theorems; linear PDE with decaying potential

Source: https://mathoverflow.net/questions/181269 (Craig, 19 September 2014; CC BY-SA 3.0)
Credit: @dzako

The question (MathOverflow 181269) reads:
  I am interested in the following pde: `-Δu(x) + C(x) u(x) = 0` in `ℝ^N`. Lets assume that `C(x)`
  is bounded and (smooth if you like) and satisfies the following:
    `sup_{|x| ≥ R} |x|² |C(x)| → 0` as `R → ∞`.
  Question. Does there exists non-zero smooth solutions `u(x)` to the above pde which decay to zero
  at `|x| = ∞`? Note I am not putting any sign conditions on `u(x)` or `C(x)`.

What is stated. For some admissible `C` (for instance `C = 0`) there is no such solution, so the
question is read as the title suggests: whether a Liouville theorem holds for this class of
potentials, that is, whether nonzero smooth solutions decaying at infinity can exist at all for an
admissible `C`. This is also how the answer on the source page reads it. We state that they can,
in every dimension `N ≥ 1`: there are a smooth bounded `C` with `sup_{|x| ≥ R} |x|² |C(x)| → 0`
and a nonzero smooth `u` with `-Δu + C u = 0` on `ℝ^N` and `u(x) → 0` as `|x| → ∞`.

Conventions.
* `ℝ^N` is `EuclideanSpace ℝ (Fin N)` (Euclidean norm), `N ≥ 1`.
* `Δf(x)` is the sum of the second derivatives of `f` along the coordinate axes at `x`.
* Smooth means `C^∞`. Bounded means `|C(x)| ≤ M` for some `M` and all `x`.
* The decay condition `sup_{|x| ≥ R} |x|² |C(x)| → 0` is written: for every `ε > 0` there is `R`
  with `|x|² |C(x)| ≤ ε` whenever `|x| ≥ R`.
* "Decay to zero at `|x| = ∞`": `u(x) → 0` as `|x| → ∞`, i.e. along the cocompact filter.
* Non-zero: `u(x) ≠ 0` for some `x`.
-/

namespace OMA.S_mo_181269

open Filter Topology

/-- The Laplacian: the sum of the second derivatives along the coordinate axes. -/
noncomputable def laplacian {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N, iteratedDeriv 2 (fun r : ℝ => f (x + r • EuclideanSpace.single i (1 : ℝ))) 0

/-- **MathOverflow 181269.** In every dimension, a bounded smooth potential `C` with
`|x|² |C(x)| → 0` at infinity can admit a nonzero smooth solution of `-Δu + C u = 0` that decays to
zero at infinity: no Liouville theorem holds for this class. -/
theorem main :
    ∀ N : ℕ, 1 ≤ N →
      ∃ C u : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) C ∧ (∃ M : ℝ, ∀ x, |C x| ≤ M) ∧
        (∀ ε > 0, ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → ‖x‖ ^ 2 * |C x| ≤ ε) ∧
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u ∧ (∃ x, u x ≠ 0) ∧
        (∀ x, -laplacian u x + C x * u x = 0) ∧
        Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) := by
  sorry

end OMA.S_mo_181269
