import OMAStatements.S_mo_108404
import Mathlib

/-!
# Reduction of MathOverflow 108404 (Kaplansky's sixth conjecture)

If the Hopf algebra `H` is commutative, every `h ∈ H` acts on a simple module `V` by an
`H`-linear map; it has an eigenvalue over the algebraically closed field `k`, and its eigenspace
is a nonzero submodule, hence all of `V` (Schur's lemma). So `H` acts by scalars, every line is
a submodule, and `dim V = 1`, which divides `dim H`. `H1` is this case; it is proved. It is the
easiest known case of the conjecture (the dual case of a group algebra is Frobenius' theorem).

`H2` is the remaining case: non-commutative `H`. This is Kaplansky's conjecture for
non-commutative semisimple Hopf algebras, which is open (known only in special cases, such as
quasitriangular `H`).
-/

namespace OMA.R_mo_108404_R1

/-- The commutative case, by Schur's lemma. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (H : Type) [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H]
    (V : Type) [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V],
    (∀ a b : H, a * b = b * a) →
    IsSimpleModule H V → Module.finrank k V ∣ Module.finrank k H

/-- The open case: non-commutative semisimple Hopf algebras. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (H : Type) [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H]
    (V : Type) [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V],
    ¬ (∀ a b : H, a * b = b * a) →
    IsSimpleModule H V → Module.finrank k V ∣ Module.finrank k H

theorem main : H1 → H2 → type_of% @OMA.S_mo_108404.main := by
  intro h1 h2 k _ _ _ H _ _ _ _ V _ _ _ _ hV
  by_cases h : ∀ a b : H, a * b = b * a
  · exact h1 k H V h hV
  · exact h2 k H V h hV

end OMA.R_mo_108404_R1
