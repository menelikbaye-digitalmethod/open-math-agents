import Mathlib

namespace OMA.S_mo_408748

abbrev Series (m : ℕ) := MvPowerSeries (Fin 2) (ZMod m)

/-- Coefficientwise reduction modulo p. -/
noncomputable def reduction (p n : ℕ) (hn : 1 < n) : Series (p ^ n) →+* Series p :=
  MvPowerSeries.map (ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p))

/-- A cyclic step in a filtration. The annihilator of the new generator modulo
the preceding submodule is the inverse image of a prime under reduction.
Thus the successive quotient is the residue series ring modulo that prime. -/
def PrimeStep {R D M : Type*} [CommRing R] [CommRing D] [AddCommGroup M] [Module R M]
    (ρ : R →+* D) (N L : Submodule R M) : Prop :=
  ∃ (x : M) (q : Ideal D), q.IsPrime ∧ L = N ⊔ Submodule.span R {x} ∧
    ∀ a : R, a • x ∈ N ↔ ρ a ∈ q

/-- The finite-error decomposition in the question, with the kernel and cokernel
representing the two finite end terms of the exact sequence. -/
def HasElementaryForm (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  ∃ (r s : ℕ) (P : Fin s → Ideal R) (e : Fin s → ℕ),
    (∀ i, (P i).IsPrime ∧ (P i).height = 1 ∧ 0 < e i) ∧
    ∃ f : M →ₗ[R] ((Fin r → R) × ((i : Fin s) → R ⧸ (P i) ^ (e i))),
      Finite (LinearMap.ker f) ∧ Finite (_ ⧸ LinearMap.range f)

/-- Every finitely generated module has a finite prime filtration with factors
over the mod-p series ring. That ring itself, as a cyclic module by reduction,
is a counterexample to the proposed height-one direct sum up to finite error. -/
theorem main : ∀ (p n : ℕ) [Fact p.Prime] (hn : 1 < n),
    (∀ (M : Type*) [AddCommGroup M] [Module (Series (p ^ n)) M]
      [Module.Finite (Series (p ^ n)) M],
      Relation.ReflTransGen (PrimeStep (reduction p n hn))
        (⊥ : Submodule (Series (p ^ n)) M) ⊤) ∧
    (letI := (reduction p n hn).toAlgebra
     Module.Finite (Series (p ^ n)) (Series p) ∧
       ¬ HasElementaryForm (Series (p ^ n)) (Series p)) := by
  sorry

end OMA.S_mo_408748
