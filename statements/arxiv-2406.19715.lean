import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.TensorProduct.Maps

open scoped TensorProduct

namespace OMA.S_arxiv_2406_19715

abbrev Commuting (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev FermionSpace (n : ℕ) := Fin n × Fin 2 → ℂ
abbrev Anticommuting (n : ℕ) := ExteriorAlgebra ℂ (FermionSpace n)
abbrev SuperPolynomial (n : ℕ) := Commuting n ⊗[ℂ] Anticommuting n

noncomputable def sign (b : Bool) : ℂ := if b then -1 else 1

/-- A signed permutation acting on all three sets of variables at once. -/
noncomputable def signedAction {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool) :
    SuperPolynomial n →ₐ[ℂ] SuperPolynomial n :=
  let boson : Commuting n →ₐ[ℂ] Commuting n :=
    MvPolynomial.aeval (fun i => MvPolynomial.C (sign (s i)) * MvPolynomial.X (σ i))
  let fermions : FermionSpace n →ₗ[ℂ] FermionSpace n :=
    LinearMap.pi fun j : Fin n × Fin 2 =>
      sign (s (σ.symm j.1)) • LinearMap.proj (σ.symm j.1, j.2)
  Algebra.TensorProduct.map boson (ExteriorAlgebra.map fermions)

noncomputable def constantTerm (n : ℕ) : SuperPolynomial n →ₐ[ℂ] ℂ :=
  let boson : Commuting n →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun _ => 0)
  let fermion : Anticommuting n →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  Algebra.TensorProduct.lift boson fermion (fun p q => mul_comm (boson p) (fermion q))

/-- The vector subspace underlying the two-sided ideal of invariant relations. -/
noncomputable def invariantRelations (n : ℕ) : Submodule ℂ (SuperPolynomial n) :=
  Submodule.span ℂ {z | ∃ a b f : SuperPolynomial n,
    constantTerm n f = 0 ∧
    (∀ (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool), signedAction σ s f = f) ∧
    z = a * f * b}

/-- Lentfer, Conjecture 9.8, for the type B (1,2)-coinvariant ring. -/
theorem main :
    ∀ n : ℕ, Module.finrank ℂ (SuperPolynomial n ⧸ invariantRelations n) =
      4 ^ n * n.factorial := by
  sorry

end OMA.S_arxiv_2406_19715
