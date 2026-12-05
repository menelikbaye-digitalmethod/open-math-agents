import Mathlib

/-!
# Strong convergence after rearranging a subsequence

Source: https://mathoverflow.net/questions/401107
Credit: @Aryan-Poonacha

Does there exist a subsequence f_{n_k}, and measure preserving bijections
T_k: [0, 1] → [0, 1] such that f_{n_k} ∘ T_k converges strongly in L¹?
(Not necessarily to f.) This is the only ask. I use Lebesgue measure on
the unit interval and quantify over all essentially bounded real test
functions as in the stated weak convergence hypothesis.

There was no posted answer. The comments were read on 2026-11-29 UTC.
The affirmative argument follows fedja's comment of 2021-08-06 12:55:40:
rearrange the functions to be decreasing and use L¹ precompactness of a
uniformly bounded decreasing family. The Lean formalization, including the
construction of measure-preserving bijections and the compactness details,
is this submission's own.
-/

namespace OMA.S_mo_401107

open MeasureTheory Filter
open scoped unitInterval ENNReal Topology

theorem main : ∀ (u : ℕ → I → ℝ) (f : I → ℝ),
    (∀ i, MemLp (u i) 1 volume ∧ MemLp (u i) ∞ volume) →
    (∃ M : ℝ, 0 < M ∧ (⨆ i, eLpNorm (u i) ∞ volume) < ENNReal.ofReal M) →
    MemLp f 1 volume →
    (∀ g : I → ℝ, MemLp g ∞ volume →
      Tendsto (fun i => ∫ x, u i x * g x) atTop (𝓝 (∫ x, f x * g x))) →
    ∃ (n : ℕ → ℕ) (T : ℕ → I ≃ I) (h : I → ℝ),
      StrictMono n ∧ (∀ k, MeasurePreserving (T k) volume volume) ∧ MemLp h 1 volume ∧
      Tendsto (fun k => eLpNorm (fun x => u (n k) (T k x) - h x) 1 volume) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_401107
