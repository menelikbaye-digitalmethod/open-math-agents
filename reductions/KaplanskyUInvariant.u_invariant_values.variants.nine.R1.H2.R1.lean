import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1
import Mathlib

-- Reduction KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1 of step KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2
-- Credit: @markgoho

/-!
Izhboldin's preservation step (Annals of Math. 154 (2001), Prop. 0.4 and Section 7) for one
10-dimensional form `b`, split into its three preservation theorems over the function field of
the quadric `b = 0`. The field is `L = K(t_0, ..., t_7, z)` with the `t_i` algebraically
independent over `K` and `b_0 t_0^2 + ... + b_7 t_7^2 + b_8 + b_9 z^2 = 0`.

- `H1`: the essential 9-form `a` stays anisotropic over `L`.
- `H2`: `a` does not become a 4-fold Pfister neighbor over `L`.
- `H3`: the even Clifford algebra of `a` does not become `M_8` of a quaternion algebra over `L`.

`main` constructs `L` as a countable field, inside an algebraic closure of `K(t_0, ..., t_7)`,
and shows that `b` is isotropic over it.
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1

/-- Anisotropy of an essential 9-form is preserved over the function field of a 10-form. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] [Countable K] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (b : Fin 10 → K), (∀ j : Fin 10, b j ≠ 0) →
    ∀ (L : Type) [Field L] [Algebra K L] (t : Fin 8 → L) (z : L), AlgebraicIndependent K t →
      (∑ i : Fin 8, algebraMap K L (b i.castSucc.castSucc) * t i ^ 2) +
        algebraMap K L (b 8) + algebraMap K L (b 9) * z ^ 2 = 0 →
      IntermediateField.adjoin K (Set.range t ∪ {z}) = ⊤ →
      ∀ x : Fin 9 → L, (∑ i : Fin 9, algebraMap K L (a i) * x i ^ 2) = 0 → x = 0

/-- An essential 9-form does not become a 4-fold Pfister neighbor. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] [Countable K] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (b : Fin 10 → K), (∀ j : Fin 10, b j ≠ 0) →
    ∀ (L : Type) [Field L] [Algebra K L] (t : Fin 8 → L) (z : L), AlgebraicIndependent K t →
      (∑ i : Fin 8, algebraMap K L (b i.castSucc.castSucc) * t i ^ 2) +
        algebraMap K L (b 8) + algebraMap K L (b 9) * z ^ 2 = 0 →
      IntermediateField.adjoin K (Set.range t ∪ {z}) = ⊤ →
      ∀ (c : L), c ≠ 0 → ∀ (u : Fin 4 → L), (∀ j : Fin 4, u j ≠ 0) →
        ∀ (T : (Fin 9 → L) →ₗ[L] ((Fin 4 → Bool) → L)),
          ¬ ∀ x : Fin 9 → L,
            (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
              c * ∑ i : Fin 9, algebraMap K L (a i) * x i ^ 2

/-- The index of the even Clifford algebra of an essential 9-form stays at least 4. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] [Countable K] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (b : Fin 10 → K), (∀ j : Fin 10, b j ≠ 0) →
    ∀ (L : Type) [Field L] [Algebra K L] (t : Fin 8 → L) (z : L), AlgebraicIndependent K t →
      (∑ i : Fin 8, algebraMap K L (b i.castSucc.castSucc) * t i ^ 2) +
        algebraMap K L (b 8) + algebraMap K L (b 9) * z ^ 2 = 0 →
      IntermediateField.adjoin K (Set.range t ∪ {z}) = ⊤ →
      ∀ p q : L, p ≠ 0 → q ≠ 0 →
        IsEmpty (CliffordAlgebra.even
            (QuadraticMap.weightedSumSquares L (fun i => algebraMap K L (a i))) ≃ₐ[L]
          Matrix (Fin 8) (Fin 8) (QuaternionAlgebra L p 0 q))

lemma exists_function_field (K : Type) [Field K] [Countable K] (b : Fin 10 → K) (h9 : b 9 ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Countable L) (t : Fin 8 → L) (z : L),
      AlgebraicIndependent K t ∧
      (∑ i : Fin 8, algebraMap K L (b i.castSucc.castSucc) * t i ^ 2) +
        algebraMap K L (b 8) + algebraMap K L (b 9) * z ^ 2 = 0 ∧
      IntermediateField.adjoin K (Set.range t ∪ {z}) = ⊤ := by
  let R := MvPolynomial (Fin 8) K
  let E := FractionRing R
  let W := AlgebraicClosure E
  have hR : Cardinal.mk R ≤ Cardinal.aleph0 := by
    refine MvPolynomial.cardinalMk_le_max.trans ?_
    simp [Cardinal.mk_le_aleph0]
  haveI : Countable R := Cardinal.mk_le_aleph0_iff.1 hR
  haveI : Countable E :=
    (IsLocalization.mk'_surjective (nonZeroDivisors R) (S := E)).countable
  have hW : Cardinal.mk W ≤ Cardinal.aleph0 := by
    refine (Algebra.IsAlgebraic.cardinalMk_le_max E W).trans ?_
    simp [Cardinal.mk_le_aleph0]
  haveI : Countable W := Cardinal.mk_le_aleph0_iff.1 hW
  let T : Fin 8 → W := fun i => algebraMap E W (algebraMap R E (MvPolynomial.X i))
  have hT : AlgebraicIndependent K T := by
    have hinj : Function.Injective (algebraMap R W) := by
      rw [IsScalarTower.algebraMap_eq R E W]
      exact (algebraMap E W).injective.comp (IsFractionRing.injective R E)
    have hX := MvPolynomial.algebraicIndependent_X (Fin 8) K
    have := hX.map' (f := IsScalarTower.toAlgHom K R W) hinj
    exact this
  obtain ⟨Z, hZ⟩ := IsAlgClosed.exists_pow_nat_eq
    (-((∑ i : Fin 8, algebraMap K W (b i.castSucc.castSucc) * T i ^ 2) + algebraMap K W (b 8)) /
      algebraMap K W (b 9)) (n := 2) (by norm_num)
  have h9' : algebraMap K W (b 9) ≠ 0 := by simpa using h9
  let L : IntermediateField K W := IntermediateField.adjoin K (Set.range T ∪ {Z})
  have mT : ∀ i, T i ∈ L := fun i =>
    IntermediateField.subset_adjoin K _ (Or.inl ⟨i, rfl⟩)
  have mZ : Z ∈ L := IntermediateField.subset_adjoin K _ (Or.inr rfl)
  refine ⟨L, inferInstance, inferInstance, inferInstance, fun i => ⟨T i, mT i⟩, ⟨Z, mZ⟩,
    ?_, ?_, ?_⟩
  · exact AlgebraicIndependent.of_comp L.val hT
  · apply L.val.injective
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, AlgHom.commutes]
    change (∑ i : Fin 8, algebraMap K W (b i.castSucc.castSucc) * T i ^ 2) +
      algebraMap K W (b 8) + algebraMap K W (b 9) * Z ^ 2 = 0
    rw [hZ, mul_div_assoc', mul_div_cancel_left₀ _ h9']
    ring
  · apply IntermediateField.map_injective L.val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    congr 1
    rw [Set.image_union, Set.image_singleton, ← Set.range_comp]
    rfl

theorem main : H1 → H2 → H3 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1.H2 := by
  intro h1 h2 h3 K _ _ _ a ha haniso hpf hcl b hb
  obtain ⟨L, _, _, hL, t, z, ht, hz, hgen⟩ := exists_function_field K b (hb 9)
  refine ⟨L, inferInstance, hL, algebraMap K L, ?_,
    h1 K a ha haniso hpf hcl b hb L t z ht hz hgen,
    h2 K a ha haniso hpf hcl b hb L t z ht hz hgen,
    h3 K a ha haniso hpf hcl b hb L t z ht hz hgen⟩
  let y : Fin 10 → L := Fin.snoc (Fin.snoc t 1 : Fin 9 → L) z
  refine ⟨y, fun h => ?_, ?_⟩
  · have := congrFun h (Fin.last 8).castSucc
    simp only [y, Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply] at this
    exact one_ne_zero this
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [y, Fin.snoc_castSucc, Fin.snoc_last, one_pow, mul_one]
    exact hz

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1
