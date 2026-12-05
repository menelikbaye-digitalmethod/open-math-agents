import Mathlib

/-!
# Approximating compactly supported L² functions by Schwartz functions supported in the support

Source: https://mathoverflow.net/questions/378234
Credit: @Aryan-Poonacha

The question: Schwartz functions are dense in `L²`, so every `f ∈ L²` is an `L²` limit of Schwartz
functions `f_k`. If `f` also has compact support, can the `f_k` be chosen with, in addition,
`supp(f_k) ⊆ supp(f)` for all `k`?

Reading: functions on `ℝⁿ` (here `EuclideanSpace ℝ (Fin n)` with Lebesgue measure, for every
dimension `n`), complex-valued as usual for Schwartz functions; `f` is a square-integrable
function and `supp` is the closed support `tsupport` (closure of the set where the function is
nonzero). `main` states the positive answer for every compactly supported `f ∈ L²`.
-/

namespace OMA.S_mo_378234

open MeasureTheory Filter Topology

theorem main :
    ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ), MemLp f 2 → HasCompactSupport f →
      ∃ g : ℕ → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
        Tendsto (fun k => eLpNorm (f - ⇑(g k)) 2 volume) atTop (𝓝 0) ∧
        ∀ k, tsupport ⇑(g k) ⊆ tsupport f := by
  sorry

end OMA.S_mo_378234
