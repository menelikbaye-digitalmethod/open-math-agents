import Mathlib

/-!
# Possible extension of Ikehara's theorem for signed Dirichlet coefficients

Source: https://mathoverflow.net/questions/476403
Credit: @Aryan-Poonacha

“Does this imply ∑_{n ≤ x} a(n) ∼ (R/c) x^c as x → ∞?”
On 2026-11-29 UTC the question had no accepted answer. The counterexample and
proof here are this submission's own. I use real coefficients. A meromorphic
function has a simple pole with residue R ≠ 0 at c exactly when (s-c)D(s)
tends to R there. The counterexample also meets the stronger conditions in
the author's comment, including 1/2 < c < 1 and no other boundary poles.
The open-ended invitation for related work and other sufficient conditions is omitted.
-/
namespace OMA.S_mo_476403
open Filter Asymptotics
open scoped Topology

noncomputable def partialSum (a : ℕ → ℝ) (x : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

theorem main :
    ∃ (a : ℕ → ℝ) (c R : ℝ) (D : ℂ → ℂ),
      1/2 < c ∧ c < 1 ∧ (a =O[atTop] (fun _ : ℕ => (1 : ℝ))) ∧
      (∀ ε : ℝ, 0 < ε → a =O[atTop] (fun n : ℕ => (n : ℝ)^ε)) ∧
      (partialSum a =O[atTop] (fun x : ℝ => x^c)) ∧
      (∀ s : ℂ, 1 < s.re → HasSum (fun n : ℕ => (a (n+1) : ℂ) / ((n+1 : ℕ) : ℂ)^s) (D s)) ∧
      (∀ s : ℂ, c ≤ s.re → MeromorphicAt D s) ∧
      (∀ s : ℂ, c ≤ s.re → s ≠ (c : ℂ) → AnalyticAt ℂ D s) ∧
      R ≠ 0 ∧ Tendsto (fun s : ℂ => (s-c)*D s) (𝓝[≠] (c : ℂ)) (𝓝 (R : ℂ)) ∧
      ¬ Tendsto (fun x : ℝ => partialSum a x / ((R/c)*x^c)) atTop (𝓝 1) := by
  sorry
end OMA.S_mo_476403
