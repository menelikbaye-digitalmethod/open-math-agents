import Mathlib

/-! # Fast computation of cyclic totally real number fields of given degree and conductor
https://mathoverflow.net/questions/271621

Single-automorphism nullspace method. Use a primitive residue class g modulo l,
lift its nth power by the cyclotomic isomorphism, and compute the kernel of
sigma - identity over the rationals, without enumerating intermediate fields. -/
namespace OMA.S_mo_271621

open IntermediateField

theorem main : ∀ (n l : ℕ) (_ : n.Prime) (_ : Odd n) [Fact l.Prime] (_ : n ∣ l - 1)
    (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsCyclotomicExtension {l} ℚ K]
    (g : (ZMod l)ˣ) (_ : orderOf g = l - 1),
    let e := IsCyclotomicExtension.autEquivPow K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos l))
    let s := e.symm (g ^ n)
    ∃ F : IntermediateField ℚ K, Module.finrank ℚ F = n ∧
      F.toSubalgebra.toSubmodule = LinearMap.ker (s.toLinearMap - LinearMap.id) := by sorry

end OMA.S_mo_271621
