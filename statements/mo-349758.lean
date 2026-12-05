import Mathlib

/-!
# Reed's ω, Δ, χ conjecture

Source: https://www.openproblemgarden.org/op/reeds_omega_delta_chi_conjecture · conjectured by
B. Reed, *ω, Δ and χ*, J. Graph Theory 27 (1998). Also discussed on MathOverflow (mo-349758).

Conjecture: every graph satisfies `χ(G) ≤ ⌈(Δ(G) + 1 + ω(G)) / 2⌉`, where `χ` is the chromatic
number, `Δ` the maximum degree and `ω` the clique number.

Credit: @jazspid
-/

namespace OMA.S_mo_349758

open SimpleGraph

/-- Reed's conjecture: `χ ≤ ⌈(Δ + 1 + ω)/2⌉`. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.chromaticNumber ≤
        (((⌈(((G.maxDegree : ℝ) + 1 + (G.cliqueNum : ℝ)) / 2)⌉₊ : ℕ) : ℕ∞)) := by
  sorry

end OMA.S_mo_349758
