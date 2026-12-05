import Mathlib

/-!
# Embedding number fields in fields with class number prime to p

Source: https://mathoverflow.net/questions/435985 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: let `p` be a fixed prime. For any number field `K`, is there always a finite
extension `L` of `K` of `p`-power order such that the class number of `L` is prime to `p`? (A
second, stronger question, asking in addition that `L/K` be unramified outside a given finite set
of primes, is not formalized. The question has no answer on the source page.)

`main` states the affirmative answer to the first question; a disproof would answer no.

Formalization notes.
* A finite extension of `p`-power order is a number field `L` with a `K`-algebra structure whose
  degree `[L : K]` is a power of `p`; the exponent 0, that is `L = K`, is allowed.
* The class number is Mathlib's `NumberField.classNumber`.
-/

namespace OMA.S_mo_435985

/-- Every number field has a finite extension of `p`-power degree whose class number is prime to
`p`. -/
theorem main : ∀ (p : ℕ), p.Prime → ∀ (K : Type) [Field K] [NumberField K],
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      (∃ m : ℕ, Module.finrank K L = p ^ m) ∧ ¬ p ∣ NumberField.classNumber L := by
  sorry

end OMA.S_mo_435985
