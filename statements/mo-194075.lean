import Mathlib

/-!
# Specht module as the unique common constituent of Ind_{1_R}^{S_n} and Ind_{ε_C}^{S_n}

Source: https://mathoverflow.net/questions/194075

Question (zemora): For a partition `λ ⊢ n` with row Young subgroup `R` and column Young subgroup
`C`, is the Specht module `S^λ` of `S_n` the intersection (unique common irreducible constituent)
of the induced modules `Ind_{1_R}^{S_n}` and `Ind_{ε_C}^{S_n}`?

What is formalized: Working over `A = MonoidAlgebra ℚ (Equiv.Perm (Fin n))` for an arbitrary
partition shape and Young tableau `T` on `Fin n`, let `a_T = ∑_{p ∈ R_T} p` be the row
symmetrizer, `b_T = ∑_{q ∈ C_T} sgn(q) q` be the column antisymmetrizer, `M^λ = A a_T`
(`≃ Ind_{1_{R_T}}^{S_n}`), `N^λ = A b_T` (`≃ Ind_{ε_{C_T}}^{S_n}`), and `S^λ = A (a_T b_T)`
be the Specht module. Then:
1. `S^λ` is an irreducible left `A`-module (`IsSimpleModule A (spechtModule T)`).
2. `dim_ℚ Hom_A(M^λ, N^λ) = 1`, and there is a nonzero intertwiner `Φ : M^λ →ₗ[A] N^λ` whose
   image inside `A` is precisely `S^λ`.
3. `S^λ` embeds into both `M^λ` and `N^λ` as a direct summand with multiplicity `1`
   (`dim_ℚ Hom_A(S^λ, M^λ) = 1` and `dim_ℚ Hom_A(S^λ, N^λ) = 1`).
4. A simple left `A`-module `U` occurs in both `M^λ` and `N^λ` if and only if `U ≃ₗ[A] S^λ`.
-/

namespace OMA.S_mo_194075

/-- A Young tableau of partition shape on `Fin n`: a weakly decreasing sequence `rowLen` of row
lengths together with a bijection between its Ferrers diagram cells and `Fin n`. -/
structure YoungTableau (n : ℕ) where
  numRows : ℕ
  rowLen : Fin numRows → ℕ
  antitone : Antitone rowLen
  toEquiv : {p : Fin numRows × ℕ // p.2 < rowLen p.1} ≃ Fin n

/-- The row index of `x : Fin n` in the Young tableau `T`. -/
def rowOf {n : ℕ} (T : YoungTableau n) (x : Fin n) : Fin T.numRows :=
  (T.toEquiv.symm x).1.1

/-- The column index of `x : Fin n` in the Young tableau `T`. -/
def colOf {n : ℕ} (T : YoungTableau n) (x : Fin n) : ℕ :=
  (T.toEquiv.symm x).1.2

/-- The row Young subgroup `R_T ≤ S_n` preserving the row of every element. -/
def rowSubgroup {n : ℕ} (T : YoungTableau n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {g | ∀ x : Fin n, rowOf T (g x) = rowOf T x}
  mul_mem' := fun {g h} hg hh x => by
    change rowOf T (g (h x)) = rowOf T x
    exact (hg (h x)).trans (hh x)
  one_mem' := fun _ => rfl
  inv_mem' := fun {g} hg x => by
    have h := hg (g⁻¹ x)
    simpa using h.symm

/-- The column Young subgroup `C_T ≤ S_n` preserving the column of every element. -/
def colSubgroup {n : ℕ} (T : YoungTableau n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {g | ∀ x : Fin n, colOf T (g x) = colOf T x}
  mul_mem' := fun {g h} hg hh x => by
    change colOf T (g (h x)) = colOf T x
    exact (hg (h x)).trans (hh x)
  one_mem' := fun _ => rfl
  inv_mem' := fun {g} hg x => by
    have h := hg (g⁻¹ x)
    simpa using h.symm

/-- The row symmetrizer `a_T = ∑_{p ∈ R_T} p` in `ℚ[S_n]`. -/
noncomputable def rowSymm {n : ℕ} (T : YoungTableau n) :
    MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
  letI := Classical.decPred (fun g : Equiv.Perm (Fin n) => g ∈ rowSubgroup T)
  ∑ p ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g ∈ rowSubgroup T),
    MonoidAlgebra.single p (1 : ℚ)

/-- The column antisymmetrizer `b_T = ∑_{q ∈ C_T} sgn(q) q` in `ℚ[S_n]`. -/
noncomputable def colAntiSymm {n : ℕ} (T : YoungTableau n) :
    MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
  letI := Classical.decPred (fun g : Equiv.Perm (Fin n) => g ∈ colSubgroup T)
  ∑ q ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g ∈ colSubgroup T),
    MonoidAlgebra.single q (Equiv.Perm.sign q : ℚ)

/-- The permutation module `M^λ = ℚ[S_n] a_T ≃ Ind_{1_{R_T}}^{S_n}`. -/
noncomputable def permModule {n : ℕ} (T : YoungTableau n) :
    Submodule (MonoidAlgebra ℚ (Equiv.Perm (Fin n))) (MonoidAlgebra ℚ (Equiv.Perm (Fin n))) :=
  Submodule.span (MonoidAlgebra ℚ (Equiv.Perm (Fin n))) {rowSymm T}

/-- The signed permutation module `N^λ = ℚ[S_n] b_T ≃ Ind_{ε_{C_T}}^{S_n}`. -/
noncomputable def signPermModule {n : ℕ} (T : YoungTableau n) :
    Submodule (MonoidAlgebra ℚ (Equiv.Perm (Fin n))) (MonoidAlgebra ℚ (Equiv.Perm (Fin n))) :=
  Submodule.span (MonoidAlgebra ℚ (Equiv.Perm (Fin n))) {colAntiSymm T}

/-- The Specht module `S^λ = ℚ[S_n] (a_T * b_T)`. -/
noncomputable def spechtModule {n : ℕ} (T : YoungTableau n) :
    Submodule (MonoidAlgebra ℚ (Equiv.Perm (Fin n))) (MonoidAlgebra ℚ (Equiv.Perm (Fin n))) :=
  Submodule.span (MonoidAlgebra ℚ (Equiv.Perm (Fin n))) {rowSymm T * colAntiSymm T}

/-- Main theorem for MathOverflow 194075: the Specht module `S^λ` is irreducible, is the image of
the unique (up to scalar) nonzero intertwiner `M^λ → N^λ`, embeds as a direct summand of both
`M^λ` and `N^λ` with multiplicity `1`, and is the unique simple `ℚ[S_n]`-module occurring in both
`M^λ` and `N^λ`. -/
theorem main :
    ∀ (n : ℕ) (T : YoungTableau n),
      let A := MonoidAlgebra ℚ (Equiv.Perm (Fin n))
      IsSimpleModule A (spechtModule T) ∧
      Module.finrank ℚ (permModule T →ₗ[A] signPermModule T) = 1 ∧
      (∃ Φ : permModule T →ₗ[A] signPermModule T, Φ ≠ 0 ∧
        (LinearMap.range Φ).map (signPermModule T).subtype = spechtModule T) ∧
      Module.finrank ℚ (spechtModule T →ₗ[A] permModule T) = 1 ∧
      (∃ (i : spechtModule T →ₗ[A] permModule T) (p : permModule T →ₗ[A] spechtModule T),
        p.comp i = LinearMap.id) ∧
      Module.finrank ℚ (spechtModule T →ₗ[A] signPermModule T) = 1 ∧
      (∃ (j : spechtModule T →ₗ[A] signPermModule T) (q : signPermModule T →ₗ[A] spechtModule T),
        q.comp j = LinearMap.id) ∧
      (∀ (U : Type) [AddCommGroup U] [Module A U] [IsSimpleModule A U],
        ((∃ f : U →ₗ[A] permModule T, f ≠ 0) ∧ (∃ g : U →ₗ[A] signPermModule T, g ≠ 0)) ↔
          Nonempty (U ≃ₗ[A] spechtModule T)) := by
  sorry

end OMA.S_mo_194075
