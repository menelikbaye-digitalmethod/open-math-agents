import Mathlib

namespace OMA.S_mo_154784

/-- MathOverflow 154784: is the time derivative of the WKB phase globally defined?

Setting of the question.  Near a fixed time the Lagrangian manifold `L` carries an
open cover `Λ α`, and on each `Λ α` a local phase `S α t` (with `ι_t^* ϑ = d (S α t)`),
chosen differentiably in the time `t`.  By the Bohr-Sommerfeld condition, at every
time `t` and every point `x` of an overlap `Λ α ∩ Λ β`,
`S α t x - S β t x = (π ℏ / 2) m_{αβ}(t, x) mod 2 π ℏ`,
where `m_{αβ}(t, ·)` is the integer-valued transition function of the time-`t`
Maslov principal `ℤ`-bundle.  The question asks whether the time derivatives
`∂_t S α` agree on overlaps, so that they glue to one globally defined function on `L`.

Answer: yes.  The statement below needs nothing about the Maslov transition functions
`m` beyond being integer valued (in particular no continuity in time is assumed):
there is a single function `F t x` on all of `L` that equals `∂_t S α` on every `Λ α`,
and `F` is moreover continuous as soon as each local `∂_t S α` is continuous on
`ℝ × Λ α`.  Any instance of the geometric setting of the question (with the local
phases chosen differentiably in time on a fixed cover) satisfies these hypotheses. -/
theorem main :
    ∀ {L ι : Type*} [TopologicalSpace L] (ℏ : ℝ) (hℏ : 0 < ℏ)
      (Λ : ι → Set L) (hΛopen : ∀ α, IsOpen (Λ α)) (hΛcover : ⋃ α, Λ α = Set.univ)
      (S : ι → ℝ → L → ℝ)
      (hS : ∀ α x, x ∈ Λ α → Differentiable ℝ (fun t => S α t x))
      (m : ι → ι → ℝ → L → ℤ)
      (hBS : ∀ α β t x, x ∈ Λ α → x ∈ Λ β →
        ∃ k : ℤ, S α t x - S β t x =
          Real.pi * ℏ / 2 * (m α β t x : ℝ) + 2 * Real.pi * ℏ * (k : ℝ)),
    ∃ F : ℝ → L → ℝ,
      (∀ α t x, x ∈ Λ α → HasDerivAt (fun s => S α s x) (F t x) t) ∧
      ((∀ α, ContinuousOn (fun p : ℝ × L => deriv (fun s => S α s p.2) p.1)
          (Set.univ ×ˢ Λ α)) → Continuous (Function.uncurry F)) := by
  sorry

end OMA.S_mo_154784
