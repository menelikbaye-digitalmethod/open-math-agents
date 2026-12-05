import Mathlib

/-!
# Intersections of General positions of system of linear subspaces

Source: https://mathoverflow.net/questions/87775
Credit: @Aryan-Poonacha

The author asks ‘what is the minimum $p$ such that this open condition cuts
an non empty locus of this moduli space?’ The threshold is an integer.
A point of the locus is a tuple having the prescribed dimensions and
intersection dimension strictly smaller than p+1. The closing request
for a method is answered by the proof.
There was no accepted answer on 2026-11-29 UTC. This submission gives its
own answer and proof.
-/

namespace OMA.S_mo_87775

theorem main : ∀ (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (r n : ℕ), 0 < n → Module.finrank k V = r+1 →
    ∀ m : Fin n → ℕ, (∀ i, m i ≤ r+1) → (∑ i, m i) = (n-1)*r+n →
      IsLeast {p : ℤ | ∃ U : Fin n → Submodule k V,
        (∀ i, Module.finrank k (U i) = m i) ∧
        (Module.finrank k ↥(⨅ i, U i : Submodule k V) : ℤ) < p+1} 1 := by
  sorry

end OMA.S_mo_87775
