import Mathlib

namespace OMA.S_arxiv_2105_15155

open Module
open scoped BigOperators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The dimension, independence, and spanning conditions for a splitting subspace. -/
def IsSplitting (T : V →ₗ[K] V) (m d : ℕ) (W : Submodule K V) : Prop :=
  finrank K W = m ∧ iSupIndep (fun i : Fin d => W.map (T ^ i.val)) ∧
    (⨆ i : Fin d, W.map (T ^ i.val)) = ⊤

/-- Each selected echelon row has pivot 1 in column i and arbitrary coefficients
in the preceding columns. An omitted row imposes no equation. -/
abbrev EchelonRows (K : Type*) (n : ℕ) := (i : Fin n) → Option (Fin i.val → K)

/-- The column indexed by the pair (t,j) sends a tuple x to T^t(x_j). -/
def column (T : V →ₗ[K] V) (m d : ℕ) (i : Fin (d * m)) : (Fin m → V) →ₗ[K] V :=
  let p : Fin d × Fin m := finProdFinEquiv.symm i
  (T ^ p.1.val).comp (LinearMap.proj p.2)

/-- The block linear system obtained by substituting the powers of T in the echelon rows. -/
noncomputable def blockSystem (T : V →ₗ[K] V) (m d : ℕ) (e : EchelonRows K (d*m)) :
    (Fin m → V) →ₗ[K] (Fin (d*m) → V) :=
  LinearMap.pi fun i =>
    match e i with
    | none => 0
    | some a => column T m d i -
        ∑ j : Fin i.val, a j • column T m d ⟨j.val, j.isLt.trans i.isLt⟩

/-- A finite sum of signed powers of the field size divided by the number of
ordered bases of an m-space. The summation indices depend only on q, m and d.
Each exponent is the nullity of an explicitly specified block matrix in T. -/
noncomputable def splittingCountFormula [Fintype K] (T : V →ₗ[K] V) (m d : ℕ) : ℕ := by
  classical
  let q := Fintype.card K
  let total : ℤ := ∑ e : EchelonRows K (d*m),
    (-1 : ℤ) ^ (Finset.univ.filter (fun i => (e i).isSome)).card *
      (q : ℤ) ^ finrank K (LinearMap.ker (blockSystem T m d e))
  exact if d = 0 ∧ m ≠ 0 then 0 else
    total.toNat / ∏ i : Fin m, (q ^ m - q ^ i.val)

/-- Number of splitting subspaces for an arbitrary operator on a finite vector space. -/
theorem main : ∀ {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : V →ₗ[K] V) (m d : ℕ) (_ : finrank K V = d * m),
    Nat.card {W : Submodule K V // IsSplitting T m d W} = splittingCountFormula T m d := by
  sorry

end OMA.S_arxiv_2105_15155
