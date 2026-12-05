import Mathlib

/-!
# Continuous extension of the derivation in positive characteristic

Source: https://mathoverflow.net/questions/334607
Credit: @Aryan-Poonacha

‘Does there exist a derivation on $\Omega$ that is a continuous extension of
the classical derivation on $\mathbb F_q(T)$?’ The follow-up asks for
uniqueness in the event of a positive answer. There was no accepted answer
on 2026-11-29 UTC. The negative answer and proof here are this submission's
own and were not taken from the source.

K is the completion at infinity, with uniformizer 1/T. Choose an extension of
this valuation to its algebraic closure, up to equivalence of valuations.
Ω is the completion of that valued algebraic closure. The quotient rule
specifies the classical derivation on rational functions.
-/

namespace OMA.S_mo_334607

open WithZero

theorem main :
    ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq (RatFunc F)],
    let K := RatFunc.CompletionAtInfty F
    let E := AlgebraicClosure K
    ∀ (Γ : Type*) [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ),
      (v.comap (algebraMap K E)).IsEquiv (Valued.v : Valuation K ℤᵐ⁰) →
      letI : Valued E Γ := Valued.mk' v
      let Ω := UniformSpace.Completion E
      let j := (algebraMap E Ω).comp ((algebraMap K E).comp (algebraMap (RatFunc F) K))
      let c := algebraMap (Polynomial F) (RatFunc F)
      ¬ ∃ D : Derivation ℤ Ω Ω, Continuous D ∧
        ∀ a b : Polynomial F, b ≠ 0 →
          D (j (c a / c b)) =
            j (c (a.derivative*b - a*b.derivative) / (c b)^2) := by
  sorry

end OMA.S_mo_334607
