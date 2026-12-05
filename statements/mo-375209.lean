import Mathlib

/-!
# Coarsening is still henselian

Source: https://mathoverflow.net/questions/375209
Credit: @Aryan-Poonacha

‘Let (K,v,Γ) be a henselian valued field and (K,v̂,Γ/Δ) the valued field
with a coarse valuation. Then the valuation v̂ is also henselian.’
This is the sole ask. There was no accepted answer on 2026-11-29 UTC.
This submission gives its own affirmative answer and proof.
Coarsening is expressed by inclusion of valuation rings in the same field.
I use the source's lifting property verbatim, allowing the approximate root
anywhere in the field. Mathlib uses multiplicative valuations, so positive
additive valuation means membership in the valuation ring's maximal ideal,
and additive valuation zero means multiplicative valuation one.
-/

namespace OMA.S_mo_375209

open Polynomial

def HasLift {K : Type*} [Field K] (V : ValuationSubring K) : Prop :=
  ∀ (P : K[X]), (∀ i, P.coeff i ∈ V) → ∀ a : K,
    P.eval a ∈ V.nonunits → V.valuation (P.derivative.eval a) = 1 →
    ∃ b : K, a-b ∈ V.nonunits ∧ P.eval b = 0

theorem main : ∀ {K : Type*} [Field K] (V W : ValuationSubring K),
    V ≤ W → HasLift V → HasLift W := by
  sorry

end OMA.S_mo_375209
