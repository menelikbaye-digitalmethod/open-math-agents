import Mathlib
/-!
# Primitive element for a number field, and ramification
Source: https://mathoverflow.net/questions/239490
Credit: @Aryan-Poonacha
Is it always possible to find a primitive element θ for K such that p does not divide
the discriminant of the minimal polynomial of θ? The second, splitting-field question is omitted.
The thread had no accepted answer on 2026-11-29 UTC. KConrad gave Dedekind's cubic
counterexample in a comment on 2016-05-22. Only the Lean formalization is our own.
The primitive element is integral, as in the source's opening paragraph. Unramifiedness is expressed by the field discriminant criterion.
For a primitive element, the trace discriminant of its powers is its minimal polynomial's discriminant.
-/
namespace OMA.S_mo_239490

theorem main :
    ∀ (K : Type) [Field K] [NumberField K] (p : ℕ),
      p.Prime → (¬ (p : ℤ) ∣ NumberField.discr K) →
      ∃ θ : NumberField.RingOfIntegers K,
        IntermediateField.adjoin ℚ ({(θ : K)} : Set K) = ⊤ ∧
        (¬ (p : ℤ) ∣ Algebra.discr ℤ
          (fun i : Fin (Module.finrank ℚ K) => θ ^ (i : ℕ))) := by
  sorry

end OMA.S_mo_239490
