import Mathlib

/-!
# Oriented cycle double covers give two-dimensional nowhere-zero flows

Source: https://arxiv.org/abs/2304.14231, Theorem 4 of
*On d-dimensional nowhere-zero r-flows on a graph*, by Davide Mattiolo,
Giuseppe Mazzuoccolo, Jozef Rajník, and Gloria Tabarelli.

Relative to a fixed edge orientation, each edge belongs positively to one
cycle and negatively to another, and the signed incidence vector of each
cycle is a circulation. There is a planar circulation whose edge lengths
lie between 1 and the appropriate bound: 1 for two or three cover cycles,
`√2` for four, and the golden ratio for five. These are edge length bounds,
so the corresponding bounds on the flow number are obtained by adding 1.
-/

namespace OMA.S_arxiv_2304_14231

def Circulation {V E : Type} [DecidableEq V] [Fintype E]
    (tail head : E → V) (f : E → ℝ) : Prop :=
  ∀ v : V, (∑ e, ((if tail e = v then 1 else 0) -
    (if head e = v then 1 else 0)) * f e) = 0

noncomputable def flowBound (k : ℕ) : ℝ :=
  if k ≤ 3 then 1 else if k = 4 then √(2 : ℝ) else (1 + √(5 : ℝ)) / 2

theorem main : ∀ {V E : Type} [DecidableEq V] [Fintype E]
    (tail head : E → V) (k : ℕ), (k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) →
    ∀ positive negative : E → Fin k,
      (∀ e, positive e ≠ negative e) →
      (∀ i : Fin k, Circulation tail head (fun e =>
        (if positive e = i then 1 else 0) - (if negative e = i then 1 else 0))) →
      ∃ fx fy : E → ℝ, Circulation tail head fx ∧ Circulation tail head fy ∧
        ∀ e, 1 ≤ √(fx e ^ 2 + fy e ^ 2) ∧ √(fx e ^ 2 + fy e ^ 2) ≤ flowBound k := by
  sorry

end OMA.S_arxiv_2304_14231
