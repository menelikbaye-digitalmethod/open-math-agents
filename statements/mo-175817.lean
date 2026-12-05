import Mathlib

/-! Source: Nader, https://mathoverflow.net/questions/175817 (CC BY-SA).
We use the standard commutative-ring convention for prime submodules and
the radical of a colon ideal. -/

namespace OMA.S_mo_175817

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def primeSubmodule (P : Submodule R M) : Prop :=
  P ≠ ⊤ ∧ ∀ (r : R) (m : M), r • m ∈ P → r ∈ P.colon Set.univ ∨ m ∈ P

def primeRadical (N : Submodule R M) : Submodule R M :=
  sInf {P | N ≤ P ∧ primeSubmodule P}

theorem main : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (N L : Submodule R M),
    (primeRadical (N ⊔ L)).colon Set.univ = (N.colon Set.univ ⊔ L.colon Set.univ).radical →
    (N ⊔ L).colon Set.univ = N.colon Set.univ ⊔ L.colon Set.univ := by sorry

end OMA.S_mo_175817
