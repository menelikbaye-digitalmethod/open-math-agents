import Mathlib

/-!
# Dedekind domain with infinite class group, free of finite rank over a finite quotient PID

Source: https://mathoverflow.net/questions/351976
-- Credit: @max-otc

Question (mo-351976): is there a Dedekind domain `B` such that
* `B` is an algebra over a finite quotient PID `A`, and `B` is free of finite rank as an
  `A`-module;
* `B` has infinite class group?

Here a finite quotient PID is a principal ideal domain all of whose proper quotients are
finite rings.

Conventions: `A` and `B` are commutative rings in `Type`. `A` is a domain and a principal ideal
ring. "All proper quotients are finite" is read as: for every nonzero ideal `I` of `A`, the
quotient `A ⧸ I` is finite. `B` is a Dedekind domain (`IsDedekindDomain B`), with
`Module.Free A B` and `Module.Finite A B` for the algebra structure, and the class group is
`ClassGroup B`. The claim is stated as the existence of such `A`, `B`, i.e. the answer "yes".
-/

namespace OMA.S_mo_351976

theorem main :
    ∃ (A B : Type) (_ : CommRing A) (_ : CommRing B) (_ : IsDomain A) (_ : IsDomain B)
      (_ : Algebra A B),
      IsPrincipalIdealRing A ∧
      (∀ I : Ideal A, I ≠ ⊥ → Finite (A ⧸ I)) ∧
      IsDedekindDomain B ∧
      Module.Free A B ∧
      Module.Finite A B ∧
      Infinite (ClassGroup B) := by
  sorry

end OMA.S_mo_351976
