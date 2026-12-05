import Mathlib

/-!
Source: https://mathoverflow.net/questions/300412

`A` is a commutative flat `ℤ_[p]`-algebra (`Module.Flat`), for a fixed prime `p`, and `Ibar` an ideal
of `A/pA`. A lift of `Ibar` is an ideal `I` of `A` whose image in `A/pA` is `Ibar`, and the asker wants
such a lift with `p ∉ I`. The ideal `Ibar` is taken proper (the asker writes `Ī ⊂ A/p`): for the unit
ideal the question fails for a degenerate reason (for `A = 0`, or `A = ℤ_[p]`, every lift contains `p`).
-/

namespace OMA.S_mo_300412

theorem main : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A]
    [Module.Flat ℤ_[p] A] (Ibar : Ideal (A ⧸ Ideal.span {(p : A)})), Ibar ≠ ⊤ →
    ∃ I : Ideal A, I.map (Ideal.Quotient.mk (Ideal.span {(p : A)})) = Ibar ∧ (p : A) ∉ I := by
  sorry

end OMA.S_mo_300412
