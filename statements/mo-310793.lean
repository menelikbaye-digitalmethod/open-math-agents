import Mathlib

/-!
# Derived symmetric powers of the ideal of the origin

Source: https://mathoverflow.net/questions/310793 (S. carmeli, 17 September 2018).

Let `R` be the polynomial algebra in `n` variables over a field `F` of characteristic `0`, and let
`m = (x_1, ..., x_n)` be the ideal of the origin. Using a free `R`-module resolution `P_• → m`,
the derived symmetric power `LSym^k(m)` is represented in characteristic `0` by the `S_k`-fixed
subcomplex `(P_•^{⊗ k})^{S_k}` of the `k`-fold total tensor complex (with Koszul sign rules).

The question asks whether the multiplication map `LSym^k(m) → m^k` is a quasi-isomorphism in
general (equivalently, whether `LSym^k(m)` has no higher homologies), and notes that the author's
brute-force calculation suggested a quasi-isomorphism for `n = 2` and for `n = 3, k = 2`.

Here we state the affirmative claim specialized to `k = 2` and first homology `H_1`: for every
field `F` of characteristic `0`, every `n ≥ 1`, and every free `R`-module resolution `P_• → m`,
every `S_2`-invariant 1-cycle in `(P_• ⊗_R P_•)^{S_2}` is a 1-boundary in `(P_• ⊗_R P_•)^{S_2}`.
Refuting this claim (`OMA.disproof`) settles the general question negatively even at `n = 3, k = 2`.
(The open-ended follow-up asking for necessary and sufficient conditions is omitted.)
-/

namespace OMA.S_mo_310793

open scoped TensorProduct

/-- The ideal of the origin `m = (X_0, ..., X_{n-1})` in `F[X_0, ..., X_{n-1}]`. -/
noncomputable def maxIdeal (F : Type) [Field F] (n : ℕ) : Ideal (MvPolynomial (Fin n) F) :=
  Ideal.span (Set.range MvPolynomial.X)

/-- An `ℕ`-indexed free `R`-module resolution `⋯ → P₂ → P₁ → P₀ → m → 0` of `maxIdeal F n`. -/
structure FreeResolution (F : Type) [Field F] (n : ℕ) (P : ℕ → Type)
    [∀ i, AddCommGroup (P i)] [∀ i, Module (MvPolynomial (Fin n) F) (P i)] where
  free : ∀ i, Module.Free (MvPolynomial (Fin n) F) (P i)
  d : ∀ i, P (i + 1) →ₗ[MvPolynomial (Fin n) F] P i
  aug : P 0 →ₗ[MvPolynomial (Fin n) F] maxIdeal F n
  aug_surjective : Function.Surjective aug
  exact_zero : ∀ x : P 0, aug x = 0 ↔ x ∈ Set.range (d 0)
  exact_succ : ∀ i (x : P (i + 1)), d i x = 0 ↔ x ∈ Set.range (d (i + 1))

/-- Degree-1 differential `(P₁ ⊗ P₀) × (P₀ ⊗ P₁) → P₀ ⊗ P₀` of `P_• ⊗_R P_•`. -/
noncomputable def tensorD1 {F : Type} [Field F] {n : ℕ} {P : ℕ → Type}
    [∀ i, AddCommGroup (P i)] [∀ i, Module (MvPolynomial (Fin n) F) (P i)]
    (res : FreeResolution F n P) :
    (P 1 ⊗[MvPolynomial (Fin n) F] P 0) × (P 0 ⊗[MvPolynomial (Fin n) F] P 1) →ₗ[MvPolynomial (Fin n) F]
      P 0 ⊗[MvPolynomial (Fin n) F] P 0 where
  toFun z :=
    TensorProduct.map (res.d 0) LinearMap.id z.1 +
      TensorProduct.map LinearMap.id (res.d 0) z.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' r x := by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]

/-- Degree-2 differential `(P₂ ⊗ P₀) × (P₁ ⊗ P₁) × (P₀ ⊗ P₂) → (P₁ ⊗ P₀) × (P₀ ⊗ P₁)` of
`P_• ⊗_R P_•` (with Koszul sign `(-1)^1 = -1` on `id ⊗ d₀` in `P₁ ⊗ P₁`). -/
noncomputable def tensorD2 {F : Type} [Field F] {n : ℕ} {P : ℕ → Type}
    [∀ i, AddCommGroup (P i)] [∀ i, Module (MvPolynomial (Fin n) F) (P i)]
    (res : FreeResolution F n P) :
    (P 2 ⊗[MvPolynomial (Fin n) F] P 0) ×
      (P 1 ⊗[MvPolynomial (Fin n) F] P 1) ×
      (P 0 ⊗[MvPolynomial (Fin n) F] P 2) →ₗ[MvPolynomial (Fin n) F]
    (P 1 ⊗[MvPolynomial (Fin n) F] P 0) × (P 0 ⊗[MvPolynomial (Fin n) F] P 1) where
  toFun w :=
    (TensorProduct.map (res.d 1) LinearMap.id w.1 -
        TensorProduct.map LinearMap.id (res.d 0) w.2.1,
      TensorProduct.map (res.d 0) LinearMap.id w.2.1 +
        TensorProduct.map LinearMap.id (res.d 1) w.2.2)
  map_add' x y := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> abel
  map_smul' r x := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub, smul_add, RingHom.id_apply]

/-- The `S₂` Koszul swap involution on degree `1` of `P_• ⊗_R P_•`. -/
noncomputable def swap1 {F : Type} [Field F] {n : ℕ} (P : ℕ → Type)
    [∀ i, AddCommGroup (P i)] [∀ i, Module (MvPolynomial (Fin n) F) (P i)] :
    (P 1 ⊗[MvPolynomial (Fin n) F] P 0) × (P 0 ⊗[MvPolynomial (Fin n) F] P 1) →ₗ[MvPolynomial (Fin n) F]
      (P 1 ⊗[MvPolynomial (Fin n) F] P 0) × (P 0 ⊗[MvPolynomial (Fin n) F] P 1) where
  toFun z :=
    (TensorProduct.comm (MvPolynomial (Fin n) F) (P 0) (P 1) z.2,
      TensorProduct.comm (MvPolynomial (Fin n) F) (P 1) (P 0) z.1)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- The `S₂` Koszul swap involution on degree `2` of `P_• ⊗_R P_•`
(with Koszul sign `(-1)^(1·1) = -1` on `P₁ ⊗ P₁`). -/
noncomputable def swap2 {F : Type} [Field F] {n : ℕ} (P : ℕ → Type)
    [∀ i, AddCommGroup (P i)] [∀ i, Module (MvPolynomial (Fin n) F) (P i)] :
    (P 2 ⊗[MvPolynomial (Fin n) F] P 0) ×
      (P 1 ⊗[MvPolynomial (Fin n) F] P 1) ×
      (P 0 ⊗[MvPolynomial (Fin n) F] P 2) →ₗ[MvPolynomial (Fin n) F]
    (P 2 ⊗[MvPolynomial (Fin n) F] P 0) ×
      (P 1 ⊗[MvPolynomial (Fin n) F] P 1) ×
      (P 0 ⊗[MvPolynomial (Fin n) F] P 2) where
  toFun w :=
    (TensorProduct.comm (MvPolynomial (Fin n) F) (P 0) (P 2) w.2.2,
      -(TensorProduct.comm (MvPolynomial (Fin n) F) (P 1) (P 1) w.2.1),
      TensorProduct.comm (MvPolynomial (Fin n) F) (P 2) (P 0) w.1)
  map_add' x y := by ext <;> (simp; try abel)
  map_smul' r x := by ext <;> simp

/-- Claim: for every field `F` of characteristic `0`, every `n ≥ 1`, and every free resolution
`P_• → m`, the first homology `H₁(LSym²(m))` vanishes. -/
theorem main :
    ∀ (F : Type) [Field F] [CharZero F] (n : ℕ), 1 ≤ n →
      ∀ (P : ℕ → Type) [∀ i, AddCommGroup (P i)] [∀ i, Module (MvPolynomial (Fin n) F) (P i)]
        (res : FreeResolution F n P)
        (z : (P 1 ⊗[MvPolynomial (Fin n) F] P 0) × (P 0 ⊗[MvPolynomial (Fin n) F] P 1)),
        swap1 P z = z →
        tensorD1 res z = 0 →
        ∃ w : (P 2 ⊗[MvPolynomial (Fin n) F] P 0) ×
          (P 1 ⊗[MvPolynomial (Fin n) F] P 1) ×
          (P 0 ⊗[MvPolynomial (Fin n) F] P 2),
          swap2 P w = w ∧ tensorD2 res w = z := by
  sorry

end OMA.S_mo_310793
