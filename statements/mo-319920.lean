import Mathlib

/-!
# Weak contractibility and box products
Source: https://mathoverflow.net/questions/319920

The countable box power of the real line is not path connected, even though
the real line is contractible. Thus box powers need not preserve weak
contractibility.
-/

namespace OMA.S_mo_319920

open Set

def boxTopology : TopologicalSpace (ℕ → ℝ) :=
  TopologicalSpace.generateFrom
    {U | ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i)) ∧ U = Set.pi univ V}

theorem main : ¬ @PathConnectedSpace (ℕ → ℝ) boxTopology := by
  sorry

end OMA.S_mo_319920
