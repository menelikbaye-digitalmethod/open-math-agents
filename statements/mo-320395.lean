import Mathlib

/-!
# Is `(F^×)^diag \ (GL₂ × E^×)_{det = N}` a unitary group `U_{E/F}(2)`?

Source: https://mathoverflow.net/questions/320395

Let `F` be a `p`-adic field and `E` a quadratic extension of `F`; `σ` is the nontrivial element
of `Gal(E/F)` and `N(e) = e * σ(e)`. Put `(GL₂ × E^×)_{det = N} := {(g, e) | det g = N(e)}`. The
question asks whether the quotient of this group by the diagonal copy `(F^×)^diag` of `F^×` is
isomorphic to some unitary group `U_{E/F}(2)`.

`main` is the affirmative claim, exactly as asked: for every `p`-adic field `F`, every quadratic
extension `E` of `F` and the nontrivial `σ ∈ Gal(E/F)`, there is a nondegenerate `σ`-Hermitian
`2 × 2` matrix `S` over `E` such that the quotient group is isomorphic to the unitary group of `S`.

## Conventions and reading choices

* `F` is a `p`-adic field: for some prime `p`, a field with an `ℚ_[p]`-algebra structure that is
  finite-dimensional over `ℚ_[p]` (a finite extension of `ℚ_[p]`; in particular of
  characteristic `0`). `F` and `E` live in arbitrary universes.
* `E` is a quadratic extension of `F`: `Algebra.IsQuadraticExtension F E`, i.e. `E` is a field and
  an `F`-algebra, free of rank `2` over `F`.
* `σ` is the nontrivial element of `Gal(E/F)`: `σ : E ≃ₐ[F] E` with `σ ≠ 1`. In characteristic `0`
  a quadratic extension is Galois with group of order `2`, so exactly one such `σ` exists; the
  theorem is stated for every `σ` satisfying these two conditions.
* All groups are the groups of `F`-rational points, as abstract groups. `GL₂` is `GL₂(F)` (this
  is forced by `det g = N(e)`, which lives in `F`), and `E^×` is the group of units `Eˣ`.
* `N(e) = e * σ e` is an element of `F`, so `det g = N(e)` is read inside `E`:
  `algebraMap F E (det g) = e * σ e`. This defines `detEqNorm σ`, a subgroup of `GL₂(F) × Eˣ`.
* `(F^×)^diag` is the image of `z ↦ (z • 1₂, z)` (scalar matrix, and `z` viewed in `E`). It lies in
  `detEqNorm σ` since `det (z • 1₂) = z² = z * σ z`, and it is central in `GL₂(F) × Eˣ`, hence
  normal; `diagF σ` is this subgroup of `detEqNorm σ`, and `F^×\H` is the quotient group
  `detEqNorm σ ⧸ diagF σ`.
* A unitary group `U_{E/F}(2)` is the isometry group of a nondegenerate `2`-dimensional Hermitian
  space `(V, h)` over `E/F`. Choosing a basis, `V = E²` and `h(v, w) = σ(v)ᵀ S w` for a matrix `S`
  with `σ(S)ᵀ = S` and `det S ≠ 0`, and the isometry group is
  `U(S) = {A ∈ GL₂(E) | σ(A)ᵀ S A = S}` (`hermUnitary σ S`). Every `2`-dimensional nondegenerate
  Hermitian space arises this way, so 'some unitary group `U_{E/F}(2)`' means 'for some such `S`'
  (both the quasi-split and the anisotropic unitary groups are allowed).
* 'Isomorphic' is read as isomorphic as abstract groups (`≃*`), the groups being the groups of
  `F`-points; no topology is put on them.
-/

open Matrix

namespace OMA.S_mo_320395

universe u v

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]

/-- The conjugate transpose `σ(M)ᵀ` of a `2 × 2` matrix over `E`: apply `σ` to every entry, then
transpose. -/
def conjTr (σ : Gal(E/F)) (M : Matrix (Fin 2) (Fin 2) E) : Matrix (Fin 2) (Fin 2) E :=
  (M.map σ)ᵀ

/-- The `2 × 2` matrix `S` over `E` is `σ`-Hermitian: `σ(S)ᵀ = S`, i.e. `σ (S j i) = S i j`. -/
def IsSigmaHermitian (σ : Gal(E/F)) (S : Matrix (Fin 2) (Fin 2) E) : Prop :=
  conjTr σ S = S

/-- The unitary group `U(S) = {A ∈ GL₂(E) | σ(A)ᵀ S A = S}` of the matrix `S`: the group of
`E`-linear automorphisms of `E²` preserving the form `(v, w) ↦ σ(v)ᵀ S w`. -/
def hermUnitary (σ : Gal(E/F)) (S : Matrix (Fin 2) (Fin 2) E) : Subgroup (GL (Fin 2) E) where
  carrier := {A | conjTr σ (A : Matrix (Fin 2) (Fin 2) E) * S * (A : Matrix (Fin 2) (Fin 2) E) = S}
  one_mem' := by simp [conjTr]
  mul_mem' := by
    have hmul : ∀ L M : Matrix (Fin 2) (Fin 2) E,
        conjTr σ (L * M) = conjTr σ M * conjTr σ L := by
      intro L M
      have hmap : (L * M).map σ = L.map σ * M.map σ := Matrix.map_mul (f := (σ : E →+* E))
      simp only [conjTr, hmap, Matrix.transpose_mul]
    have key : ∀ a b : Matrix (Fin 2) (Fin 2) E, conjTr σ a * S * a = S →
        conjTr σ b * S * b = S → conjTr σ (a * b) * S * (a * b) = S := by
      intro a b ha hb
      calc conjTr σ (a * b) * S * (a * b) = conjTr σ b * (conjTr σ a * S * a) * b := by
            rw [hmul]; simp only [Matrix.mul_assoc]
        _ = S := by rw [ha, hb]
    intro A B hA hB
    exact key _ _ hA hB
  inv_mem' := by
    have hmul : ∀ L M : Matrix (Fin 2) (Fin 2) E,
        conjTr σ (L * M) = conjTr σ M * conjTr σ L := by
      intro L M
      have hmap : (L * M).map σ = L.map σ * M.map σ := Matrix.map_mul (f := (σ : E →+* E))
      simp only [conjTr, hmap, Matrix.transpose_mul]
    have hone : conjTr σ (1 : Matrix (Fin 2) (Fin 2) E) = 1 := by simp [conjTr]
    have key : ∀ a b : Matrix (Fin 2) (Fin 2) E, a * b = 1 → conjTr σ a * S * a = S →
        conjTr σ b * S * b = S := by
      intro a b hab ha
      calc conjTr σ b * S * b
          = conjTr σ b * (conjTr σ a * S * a) * b := by rw [ha]
        _ = (conjTr σ b * conjTr σ a) * S * (a * b) := by simp only [Matrix.mul_assoc]
        _ = S := by rw [← hmul, hab, hone]; simp
    intro A hA
    exact key _ _ A.mul_inv hA

/-- The group `(GL₂ × E^×)_{det = N} = {(g, e) ∈ GL₂(F) × Eˣ | det g = N(e)}`, where
`N(e) = e * σ e`; the equation is read in `E` (`det g ∈ F` is mapped into `E`). -/
def detEqNorm (σ : Gal(E/F)) : Subgroup (GL (Fin 2) F × Eˣ) where
  carrier := {x | algebraMap F E (x.1 : Matrix (Fin 2) (Fin 2) F).det = (x.2 : E) * σ (x.2 : E)}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    have hx' : algebraMap F E (x.1 : Matrix (Fin 2) (Fin 2) F).det = (x.2 : E) * σ (x.2 : E) := hx
    have hy' : algebraMap F E (y.1 : Matrix (Fin 2) (Fin 2) F).det = (y.2 : E) * σ (y.2 : E) := hy
    show algebraMap F E ((x * y).1 : Matrix (Fin 2) (Fin 2) F).det =
      ((x * y).2 : E) * σ ((x * y).2 : E)
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Matrix.det_mul, map_mul]
    rw [hx', hy']; ring
  inv_mem' := by
    intro x hx
    have hx' : algebraMap F E (x.1 : Matrix (Fin 2) (Fin 2) F).det = (x.2 : E) * σ (x.2 : E) := hx
    show algebraMap F E ((x⁻¹).1 : Matrix (Fin 2) (Fin 2) F).det =
      ((x⁻¹).2 : E) * σ ((x⁻¹).2 : E)
    have hdet : ((x.1⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det =
        ((x.1 : Matrix (Fin 2) (Fin 2) F).det)⁻¹ := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, ← Matrix.GeneralLinearGroup.val_det_apply,
        map_inv, Units.val_inv_eq_inv_val]
    simp only [Prod.fst_inv, Prod.snd_inv, Units.val_inv_eq_inv_val, hdet, map_inv₀, hx',
      mul_inv]

/-- The diagonal copy `(F^×)^diag = {(z • 1₂, z) | z ∈ F^×}` of `F^×`, as a subgroup of
`(GL₂ × E^×)_{det = N}`. -/
def diagF (σ : Gal(E/F)) : Subgroup (detEqNorm σ) :=
  (MonoidHom.range ((Matrix.GeneralLinearGroup.scalar (Fin 2)).prod
    (Units.map (algebraMap F E : F →* E)))).subgroupOf (detEqNorm σ)

/-- `(F^×)^diag` is normal in `(GL₂ × E^×)_{det = N}` (it is central), so that the quotient
`F^×\(GL₂ × E^×)_{det = N}` is a group. -/
instance (σ : Gal(E/F)) : (diagF σ).Normal where
  conj_mem := by
    intro n hn g
    rw [diagF, Subgroup.mem_subgroupOf, MonoidHom.mem_range] at hn ⊢
    obtain ⟨z, hz⟩ := hn
    refine ⟨z, ?_⟩
    have hc : ∀ q : GL (Fin 2) F × Eˣ,
        ((Matrix.GeneralLinearGroup.scalar (Fin 2)).prod
          (Units.map (algebraMap F E : F →* E))) z * q =
        q * ((Matrix.GeneralLinearGroup.scalar (Fin 2)).prod
          (Units.map (algebraMap F E : F →* E))) z := by
      intro q
      refine Prod.ext ?_ (mul_comm _ _)
      exact Matrix.GeneralLinearGroup.scalar_commute z q.1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [← hz, ← hc, mul_assoc, mul_inv_cancel, mul_one]

/-- **Is `(F^×)^diag \ (GL₂ × E^×)_{det = N}` isomorphic to some unitary group `U_{E/F}(2)`?**
The affirmative claim: for every `p`-adic field `F`, quadratic extension `E` of `F` and nontrivial
`σ ∈ Gal(E/F)`, there is a nondegenerate `σ`-Hermitian `2 × 2` matrix `S` over `E` with
`(F^×)^diag \ (GL₂ × E^×)_{det = N} ≃* U(S)`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (F : Type u) [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
      (E : Type v) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
      (σ : Gal(E/F)), σ ≠ 1 →
      ∃ S : Matrix (Fin 2) (Fin 2) E, IsSigmaHermitian σ S ∧ S.det ≠ 0 ∧
        Nonempty (↥(detEqNorm σ) ⧸ diagF σ ≃* ↥(hermUnitary σ S)) := by
  sorry

end OMA.S_mo_320395
