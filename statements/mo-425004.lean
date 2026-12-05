import Mathlib

/-!
# Are these continued fractions for the tails of ζ(3) and of the Catalan constant known?
Source: https://mathoverflow.net/questions/425004
Credit: @Aryan-Poonacha
The question asks: While for k=1 this reduces to the entire series ζ(3) as
above, I wonder how to prove this for k≥2.
I leave out the question about prior appearances, other zeta values, and
the later odd-zeta, alternating and Catalan analogues.
The question had no accepted answer when read on 2026-11-29 UTC.
The answer and proof here are this submission's own.
The fraction is the limit of its finite convergents. The pair at depth n consists
of the ordinary numerator and denominator continuants for partial numerators −j⁶.
-/
namespace OMA.S_mo_425004

open Filter
open scoped BigOperators Topology

noncomputable def parts (a : ℝ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (a 1, 1)
  | n + 2 =>
    let u := parts a (n + 1)
    let v := parts a n
    let c := a ((n : ℝ) + 2)
    let b := ((n : ℝ) + 1) ^ 6
    (c * u.1 - b * v.1, c * u.2 - b * v.2)

theorem main : ∀ k : ℕ, 2 ≤ k →
    let K : ℝ := k
    let tail := ∑' j : ℕ, ((K + (j : ℝ)) ^ 3)⁻¹
    let zeta3 := ∑' j : ℕ, (((j : ℝ) + 1) ^ 3)⁻¹
    let initialSum := ∑ j ∈ Finset.range (k - 1), (((j : ℝ) + 1) ^ 3)⁻¹
    let converges := fun (a : ℝ → ℝ) =>
      Tendsto (fun n : ℕ => (parts a n).1 / (parts a n).2) atTop (𝓝 (tail⁻¹))
    tail⁻¹ = (zeta3 - initialSum)⁻¹ ∧
      converges (fun x => x ^ 3 + (x - 1) ^ 3 + 2 * K * (K - 1) * (2 * x - 1)) ∧
      converges (fun x => (2 * x - 1) * (x * (x - 1) + K ^ 2 + (K - 1) ^ 2)) := by
  sorry

end OMA.S_mo_425004
