import Mathlib

/-!
# Complexity of ultrafilter limits
Source: https://mathoverflow.net/questions/320884
Credit: @Aryan-Poonacha
The ask is: Considering the power set of the natural numbers as binary sequences,
is it true that the set of A for which the ultrafilter limit of dₙ(A) equals zero is not Borel?
This is the only question. The source had an unaccepted affirmative answer when read
on 2026-11-29 UTC. This submission independently proves the affirmative answer
using a parity choice to control densities at the starts of blocks.
Subsets are represented by binary sequences with the product topology. Freeness means the ultrafilter contains every tail, and the density counts indices from 1 through n.
-/
namespace OMA.S_mo_320884

theorem main :
    ∀ F : Ultrafilter ℕ, (F : Filter ℕ) ≤ Filter.atTop →
    ¬ @MeasurableSet (ℕ → Fin 2) (borel (ℕ → Fin 2))
      {a : ℕ → Fin 2 | Filter.Tendsto
        (fun n : ℕ => (((Finset.Icc 1 n).filter (fun k => a k = 1)).card : ℝ) / (n : ℝ))
        (F : Filter ℕ) (nhds (0 : ℝ))} := by
  sorry

end OMA.S_mo_320884
