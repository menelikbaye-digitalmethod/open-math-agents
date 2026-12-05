import OMAStatements.S_mo_483625

open Matrix Set NumberField
open scoped Kronecker MatrixGroups NumberField

namespace MO483625
open OMA.S_mo_483625
open Polynomial NumberField
open scoped NumberField

private noncomputable def cubic : ℚ[X] := X ^ 3 - C 2

private theorem cubic_irred : Irreducible cubic := by
  apply X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 3)
  intro x hx
  have h := congrArg Rat.num hx
  rw [Rat.num_pow] at h
  norm_num at h
  have hp : 0 < x.num := by
    by_contra! hn
    have := (by decide : Odd (3 : ℕ)).pow_nonpos hn
    linarith
  by_cases he : x.num = 1
  · norm_num [he] at h
  · have hge : 2 ≤ x.num := by omega
    have := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 2) hge 3
    omega

private abbrev K := AdjoinRoot cubic
private instance : Fact (Irreducible cubic) := ⟨cubic_irred⟩
private instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := (AdjoinRoot.powerBasis cubic_irred.ne_zero).finite

private theorem K_degree : Module.finrank ℚ K = 3 := by
  rw [(AdjoinRoot.powerBasis cubic_irred.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  exact natDegree_X_pow_sub_C

private theorem root_cube {F : Type*} [Field F] [Algebra ℚ F] (f : K →ₐ[ℚ] F) :
    f (AdjoinRoot.root cubic) ^ 3 = 2 := by
  have hr := AdjoinRoot.aeval_algHom_eq_zero cubic f
  change aeval (f (AdjoinRoot.root cubic)) (X ^ 3 - C 2) = 0 at hr
  simpa only [map_sub, map_pow, aeval_X, aeval_C, map_ofNat, sub_eq_zero] using hr

private theorem real_root_unique {x y : ℝ} (h : x ^ 3 = y ^ 3) : x = y := by
  have z : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by nlinarith
  rcases mul_eq_zero.mp z with hz | hz
  · linarith
  · nlinarith [sq_nonneg (x + y), sq_nonneg (x - y)]

private noncomputable def realEmb : K →ₐ[ℚ] ℝ :=
  AdjoinRoot.liftAlgHom cubic (Algebra.ofId ℚ ℝ) ((2 : ℝ) ^ (1 / 3 : ℝ)) (by
    have hr : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 2 := by
      rw [← Real.rpow_mul_natCast (by norm_num)]
      norm_num
    change eval₂ (algebraMap ℚ ℝ) _ (_ - _) = 0
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hr]
    norm_num)

private noncomputable def embR : K →ₐ[ℚ] ℂ :=
  (RingHom.equivRatAlgHom ℝ ℂ Complex.ofRealHom).comp realEmb

private noncomputable def conjEmb (f : K →ₐ[ℚ] ℂ) : K →ₐ[ℚ] ℂ :=
  (RingHom.equivRatAlgHom ℂ ℂ (starRingEnd ℂ)).comp f

private theorem embR_apply (x : K) : embR x = (realEmb x : ℂ) := rfl
private theorem conjEmb_apply (f : K →ₐ[ℚ] ℂ) (x : K) :
    conjEmb f x = (starRingEnd ℂ) (f x) := rfl

private theorem eq_embR_of_real_root (f : K →ₐ[ℚ] ℂ)
    (h : (f (AdjoinRoot.root cubic)).im = 0) : f = embR := by
  apply AdjoinRoot.algHom_ext
  change f (AdjoinRoot.root cubic) = (realEmb (AdjoinRoot.root cubic) : ℂ)
  let a := f (AdjoinRoot.root cubic)
  have ha : (a.re : ℂ) = a := Complex.ext (by simp) (by simpa using h.symm)
  have hr : a.re ^ 3 = 2 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_pow, ha, Complex.ofReal_ofNat] using root_cube f
  exact ha.symm.trans (congrArg Complex.ofReal (real_root_unique (hr.trans (root_cube realEmb).symm)))

private theorem conjEmb_ne_self {f : K →ₐ[ℚ] ℂ} (hf : f ≠ embR) : conjEmb f ≠ f := by
  intro hc
  apply hf
  apply eq_embR_of_real_root
  apply Complex.conj_eq_iff_im.mp
  exact DFunLike.congr_fun hc (AdjoinRoot.root cubic)

private theorem conjEmb_ne_embR {f : K →ₐ[ℚ] ℂ} (hf : f ≠ embR) : conjEmb f ≠ embR := by
  intro hc
  apply hf
  apply eq_embR_of_real_root
  have h := congrArg Complex.im (DFunLike.congr_fun hc (AdjoinRoot.root cubic))
  simp [conjEmb_apply, embR_apply] at h
  exact h

private theorem card_embeddings : Fintype.card (K →ₐ[ℚ] ℂ) = 3 := by
  rw [← Fintype.card_congr (RingHom.equivRatAlgHom K ℂ), NumberField.Embeddings.card, K_degree]

private theorem exists_other_emb : ∃ f : K →ₐ[ℚ] ℂ, f ≠ embR := by
  have : Nontrivial (K →ₐ[ℚ] ℂ) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [card_embeddings]; decide)
  exact exists_ne embR

-- The other two embeddings occur as a conjugate pair in the field norm.
private theorem norm_real_formula (x : K) :
    ∃ c : ℝ, (x ≠ 0 → 0 < c) ∧ (Algebra.norm ℚ x : ℝ) = realEmb x * c := by
  classical
  obtain ⟨f, hf⟩ := exists_other_emb
  have hf' := conjEmb_ne_embR hf
  have hff := conjEmb_ne_self hf
  let s : Finset (K →ₐ[ℚ] ℂ) := {embR, f, conjEmb f}
  have hs : s = Finset.univ := Finset.eq_univ_of_card s (by
    simpa [s, hf, hf', hff, Ne.symm hf, Ne.symm hf', Ne.symm hff] using card_embeddings.symm)
  refine ⟨Complex.normSq (f x), fun hx ↦ Complex.normSq_pos.mpr ((_root_.map_ne_zero f).2 hx), ?_⟩
  apply Complex.ofReal_injective
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [← hs] at h
  simpa [s, hf, hf', hff, Ne.symm hf, Ne.symm hf', Ne.symm hff, embR_apply, conjEmb_apply,
    ← mul_assoc, mul_assoc, Complex.mul_conj, Complex.ofReal_mul] using h

-- Compute the norm on an integral basis and then reduce its matrix modulo 3.
private theorem norm_mod_three {L : Type*} [Field L] [NumberField L] (z : 𝓞 L) :
    ((Algebra.norm ℤ (1 + 3 * z) : ℤ) : ZMod 3) = 1 := by
  classical
  let b := NumberField.RingOfIntegers.basis L
  change (Int.castRingHom (ZMod 3)) (Algebra.norm ℤ (1 + 3 * z)) = 1
  rw [Algebra.norm_apply, ← LinearMap.det_toMatrix b, RingHom.map_det]
  have h : (Algebra.lmul ℤ (𝓞 L)) (1 + 3 * z) =
      LinearMap.id + (3 : ℤ) • (Algebra.lmul ℤ (𝓞 L)) z := by
    rw [map_add, map_one]
    apply congrArg (LinearMap.id + ·)
    apply LinearMap.ext
    intro x
    change (3 * z) * x = (3 : ℤ) • (z * x)
    simp [zsmul_eq_mul, mul_assoc]
  rw [h, map_add, map_smul, LinearMap.toMatrix_id]
  change ((Int.castRingHom (ZMod 3)).mapMatrix (1 + (3 : ℤ) •
    (LinearMap.toMatrix b b) ((Algebra.lmul ℤ (𝓞 L)) z))).det = 1
  rw [map_add, map_one]
  have hz : (Int.castRingHom (ZMod 3)).mapMatrix ((3 : ℤ) •
      (LinearMap.toMatrix b b) ((Algebra.lmul ℤ (𝓞 L)) z)) = 0 := by
    ext i j
    change (((3 : ℤ) • (LinearMap.toMatrix b b) ((Algebra.lmul ℤ (𝓞 L)) z)) i j : ZMod 3) = 0
    rw [Matrix.smul_apply]
    change (Int.castRingHom (ZMod 3)) ((3 : ℤ) *
      (LinearMap.toMatrix b b) ((Algebra.lmul ℤ (𝓞 L)) z) i j) = 0
    rw [map_mul, show (Int.castRingHom (ZMod 3)) (3 : ℤ) = 0 by decide, zero_mul]
  rw [hz, add_zero, Matrix.det_one]

private theorem norm_nonneg_of_congruent_one_square {L : Type*} [Field L] [NumberField L]
    (x z : 𝓞 L) (hx : x = 1 + 3 * z) (hsq : IsSquare (|(Algebra.norm ℤ x : ℤ)| : ℚ)) :
    0 ≤ (Algebra.norm ℤ x : ℤ) := by
  by_contra! hn
  rw [abs_of_neg (by exact_mod_cast hn), ← Int.cast_neg] at hsq
  obtain ⟨r, hr⟩ := Rat.isSquare_intCast_iff.mp hsq
  have hm : ((Algebra.norm ℤ x : ℤ) : ZMod 3) = 1 := hx ▸ norm_mod_three z
  have hk := congrArg (Int.castRingHom (ZMod 3)) hr
  change ((-(Algebra.norm ℤ x) : ℤ) : ZMod 3) = ((r * r : ℤ) : ZMod 3) at hk
  push_cast at hk
  rw [hm] at hk
  have : ∀ a : ZMod 3, -(1 : ZMod 3) ≠ a * a := by decide
  exact this _ hk

private theorem not_totally_real : ¬ NumberField.IsTotallyReal K := by
  intro h
  obtain ⟨f, hf⟩ := exists_other_emb
  have hr := (NumberField.InfinitePlace.isReal_mk_iff).mp
    (h.isReal (NumberField.InfinitePlace.mk f.toRingHom))
  apply conjEmb_ne_self hf
  apply AlgHom.ext
  exact RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp hr)

open Matrix

-- The ideal of entries has square equal to the principal determinant ideal.
private theorem norm_square_from_products {L : Type*} [Field L] [NumberField L]
    (A : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hd : A.det ≠ 0)
    (hdiv : ∀ i j k l, A.det ∣ A i j * A k l)
    (x : 𝓞 L) (hx : x * A.det = A 0 0 ^ 2) :
    IsSquare (|(Algebra.norm ℤ x : ℤ)| : ℚ) := by
  let e : Fin 2 × Fin 2 → 𝓞 L := fun i ↦ A i.1 i.2
  let I := Ideal.span (Set.range e)
  have hi (i j : Fin 2) : A i j ∈ I := Ideal.subset_span ⟨(i, j), rfl⟩
  have hI : I * I = Ideal.span {A.det} := by
    apply le_antisymm
    · rw [show I = Ideal.span (Set.range e) from rfl, Ideal.span_mul_span, Ideal.span_le]
      rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, _, ⟨⟨k, l⟩, rfl⟩, rfl⟩
      exact Ideal.mem_span_singleton.mpr (hdiv i j k l)
    · apply Ideal.span_le.mpr
      intro a ha
      obtain rfl := Set.mem_singleton_iff.mp ha
      rw [Matrix.det_fin_two]
      exact Ideal.sub_mem _ (Ideal.mul_mem_mul (hi 0 0) (hi 1 1))
        (Ideal.mul_mem_mul (hi 0 1) (hi 1 0))
  have hN := congrArg Ideal.absNorm hI
  rw [map_mul, Ideal.absNorm_span_singleton] at hN
  have hN' : abs ((Algebra.norm ℤ A.det : ℤ) : ℚ) = (Ideal.absNorm I : ℚ) ^ 2 := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, ← hN]
    push_cast
    ring
  have heq : ((Algebra.norm ℤ x : ℤ) : ℚ) * ((Algebra.norm ℤ A.det : ℤ) : ℚ) =
      ((Algebra.norm ℤ (A 0 0) : ℤ) : ℚ) ^ 2 := by
    exact_mod_cast (show Algebra.norm ℤ x * Algebra.norm ℤ A.det =
      Algebra.norm ℤ (A 0 0) ^ 2 by rw [← map_mul, hx, map_pow])
  have hdN : (Algebra.norm ℤ A.det : ℤ) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hd
  let n : ℚ := Ideal.absNorm I
  have hn : n ≠ 0 := by
    intro hz
    have hnz : ((Algebra.norm ℤ A.det : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hdN
    exact hnz (abs_eq_zero.mp (by simpa [n, hz] using hN'))
  have hnq : (n ^ 2) ≠ 0 := pow_ne_zero _ hn
  have hh := congrArg abs heq
  rw [abs_mul, hN', abs_of_nonneg (show 0 ≤ ((Algebra.norm ℤ (A 0 0) : ℤ) : ℚ)^2 from sq_nonneg _)] at hh
  refine ⟨((Algebra.norm ℤ (A 0 0) : ℤ) : ℚ) / n, ?_⟩
  rw [← sq, div_pow]
  exact (eq_div_iff hnq).2 hh

private theorem norm_square_from_field_matrix {L : Type*} [Field L] [NumberField L]
    (A : Matrix (Fin 2) (Fin 2) L) (hd : A.det ≠ 0)
    (hint : ∀ i j k l, ∃ x : 𝓞 L, (x : L) = A i j * A k l / A.det)
    (x : 𝓞 L) (hx : (x : L) = A 0 0 ^ 2 / A.det) :
    IsSquare (|(Algebra.norm ℤ x : ℤ)| : ℚ) := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 L))
    Finset.univ (fun i : Fin 2 × Fin 2 ↦ A i.1 i.2)
  choose a ha using fun i : Fin 2 × Fin 2 ↦ hb i (Finset.mem_univ i)
  let B : Matrix (Fin 2) (Fin 2) (𝓞 L) := fun i j ↦ a (i,j)
  have hB : ∀ i j, (B i j : L) = (b.val : L) * A i j := by
    intro i j
    exact ha (i,j)
  have hdet : (B.det : L) = (b.val : L)^2 * A.det := by
    simp only [Matrix.det_fin_two, map_sub, map_mul, hB]
    ring
  have hb0 : (b.val : L) ≠ 0 := by
    intro hz
    apply nonZeroDivisors.coe_ne_zero b
    apply RingOfIntegers.coe_injective (K := L)
    simpa only [map_zero] using hz
  have hBd : B.det ≠ 0 := by
    intro h
    rw [h] at hdet
    exact (mul_ne_zero (pow_ne_zero 2 hb0) hd) (by simpa using hdet.symm)
  refine norm_square_from_products B hBd ?_ x ?_
  · intro i j k l
    obtain ⟨y, hy⟩ := hint i j k l
    refine ⟨y, RingOfIntegers.coe_injective (by
      simp only [map_mul, hB, hdet, hy]
      field_simp)⟩
  · apply RingOfIntegers.coe_injective
    simp only [map_mul, map_pow, hB, hdet, hx]
    field_simp
private abbrev Pair := Fin 2 × Fin 2
private abbrev Block := Pair ⊕ Pair

-- The normalized tensor square descends to the projective linear group.
private def tensorHom (F : Type*) [Field F] : Matrix (Fin 2) (Fin 2) F →* Matrix Pair Pair F where
  toFun A := A.det⁻¹ • (A ⊗ₖ A)
  map_one' := by
    rw [det_one, inv_one, one_smul, one_kronecker_one]
  map_mul' A B := by
    change (A * B).det⁻¹ • ((A * B) ⊗ₖ (A * B)) =
      (A.det⁻¹ • (A ⊗ₖ A)) * (B.det⁻¹ • (B ⊗ₖ B))
    rw [det_mul, mul_inv, mul_kronecker_mul, smul_mul_assoc, mul_smul_comm, smul_smul]

-- The top-right block imposes the congruence on integral points.
private def blockHom (F : Type*) [Field F] : Matrix Pair Pair F →* Matrix Block Block F where
  toFun T := fromBlocks T ((3 : F)⁻¹ • (T - 1)) 0 1
  map_one' := by
    simp [fromBlocks_one]
  map_mul' A B := by
    change _ = fromBlocks A _ 0 1 * fromBlocks B _ 0 1
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_one,
      mul_smul_comm, Matrix.mul_sub, sub_self, smul_zero, zero_add]
    congr 1
    rw [← smul_add]
    congr 1
    abel

private def rep (F : Type*) [Field F] : GL (Fin 2) F →* GL Block F :=
  Units.map ((blockHom F).comp (tensorHom F))

private abbrev coord {R : Type*} (T : Matrix Pair Pair R) (i j : Pair) : R :=
  T (i.1, j.1) (i.2, j.2)

private def tensorEq (F : Type*) [Field F] (T : Matrix Pair Pair F) : Prop :=
  (∀ i j, coord T i j = coord T j i) ∧
  (∀ i j k l, coord T i j * coord T k l = coord T i l * coord T k j) ∧
  coord T (0,0) (1,1) - coord T (0,1) (1,0) = 1

private theorem coord_tensor {F : Type*} [Field F] (A : Matrix (Fin 2) (Fin 2) F) (i j : Pair) :
    coord (tensorHom F A) i j = (A i.1 i.2 * A j.1 j.2) / A.det := by
  change A.det⁻¹ * (A i.1 i.2 * A j.1 j.2) = _
  rw [div_eq_mul_inv, mul_comm]

private theorem tensorEq_tensor {F : Type*} [Field F] (A : Matrix (Fin 2) (Fin 2) F)
    (hA : A.det ≠ 0) : tensorEq F (tensorHom F A) := by
  constructor
  · intro i j
    simp only [coord_tensor]
    rw [mul_comm (A i.1 i.2)]
  constructor
  · intro i j k l
    simp only [coord_tensor]
    ring
  · simp only [coord_tensor, ← sub_div, ← det_fin_two, div_self hA]

-- A nonzero diagonal pivot recovers a representative over the field of the entries.
private theorem tensorEq_iff_tensor {F : Type*} [Field F] (T : Matrix Pair Pair F) :
    tensorEq F T ↔ ∃ A : Matrix (Fin 2) (Fin 2) F, A.det ≠ 0 ∧ tensorHom F A = T := by
  refine ⟨?_, fun ⟨A,hA,h⟩ ↦ h ▸ tensorEq_tensor A hA⟩
  rintro ⟨hs, hm, hn⟩
  have ⟨p, hp⟩ : ∃ p, coord T p p ≠ 0 := by
    by_contra! hz
    have hall (i j : Pair) : coord T i j = 0 := by
      have he := hm i i j j
      rw [hz i, hz j, zero_mul, ← hs i j] at he
      exact mul_self_eq_zero.mp he.symm
    simp only [hall, sub_self, zero_ne_one] at hn
  let A : Matrix (Fin 2) (Fin 2) F := fun i j ↦ coord T (i,j) p
  have hprod (i j : Pair) : coord T i j * coord T p p = A i.1 i.2 * A j.1 j.2 := by
    rw [hm i j p p, hs p j]
  have hdet : A.det = coord T p p := by
    rw [det_fin_two, ← hprod (0,0) (1,1), ← hprod (0,1) (1,0), ← sub_mul, hn, one_mul]
  refine ⟨A, hdet.symm ▸ hp, ?_⟩
  ext i j
  change coord (tensorHom F A) (i.1, j.1) (i.2, j.2) = _
  rw [coord_tensor, hdet, ← hprod]
  exact mul_div_cancel_right₀ _ hp

private def blockEq {F : Type*} [Field F] (M : Matrix Block Block F) : Prop :=
  (∀ i j, M (.inr i) (.inl j) = 0) ∧
  (∀ i j, M (.inr i) (.inr j) = (1 : Matrix Pair Pair F) i j) ∧
  (∀ i j, 3 * M (.inl i) (.inr j) = M (.inl i) (.inl j) - (1 : Matrix Pair Pair F) i j)

private theorem blockEq_iff_block {F : Type*} [Field F] [CharZero F] (M : Matrix Block Block F) :
    blockEq M ↔ blockHom F M.toBlocks₁₁ = M := by
  constructor
  · rintro ⟨hl, hd, hu⟩
    ext (i|i) (j|j)
    · rfl
    · change (3 : F)⁻¹ * (M (.inl i) (.inl j) - (1 : Matrix Pair Pair F) i j) = _
      rw [← hu i j, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
    · exact (hl i j).symm
    · exact (hd i j).symm
  · intro h
    rw [← h]
    refine ⟨fun i j ↦ rfl, fun i j ↦ rfl, fun i j ↦ ?_⟩
    change (3 : F) * ((3 : F)⁻¹ * (M (.inl i) (.inl j) - (1 : Matrix Pair Pair F) i j)) = _
    rw [← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
    rfl

private theorem image_iff {F : Type*} [Field F] [CharZero F] (M : Matrix Block Block F) :
    (blockEq M ∧ tensorEq F M.toBlocks₁₁) ↔
    ∃ A : GL (Fin 2) F, (rep F A : Matrix Block Block F) = M := by
  constructor
  · rintro ⟨hb, ht⟩
    obtain ⟨A, hAd, hA⟩ := (tensorEq_iff_tensor _).mp ht
    refine ⟨GeneralLinearGroup.mkOfDetNeZero A hAd, ?_⟩
    change blockHom F (tensorHom F A) = M
    rw [hA]
    exact (blockEq_iff_block _).mp hb
  · rintro ⟨A, rfl⟩
    refine ⟨(blockEq_iff_block _).mpr rfl, ?_⟩
    exact tensorEq_tensor _ (GeneralLinearGroup.det_ne_zero A)

private abbrev Poly := MvPolynomial (Block × Block) ℚ

private noncomputable def entry (i j : Block) : Poly := MvPolynomial.X (i,j)
private noncomputable def tCoord (i j : Pair) : Poly := entry (.inl (i.1,j.1)) (.inl (i.2,j.2))
private noncomputable def diagEntry (i j : Pair) : Poly := if i = j then 1 else 0

private noncomputable def equations : Set Poly :=
  Set.range (fun ij : Pair × Pair ↦ entry (.inr ij.1) (.inl ij.2)) ∪
  Set.range (fun ij : Pair × Pair ↦ entry (.inr ij.1) (.inr ij.2) - diagEntry ij.1 ij.2) ∪
  Set.range (fun ij : Pair × Pair ↦ 3 * entry (.inl ij.1) (.inr ij.2) -
    (entry (.inl ij.1) (.inl ij.2) - diagEntry ij.1 ij.2)) ∪
  Set.range (fun ij : Pair × Pair ↦ tCoord ij.1 ij.2 - tCoord ij.2 ij.1) ∪
  Set.range (fun ijkl : Pair × Pair × Pair × Pair ↦
    tCoord ijkl.1 ijkl.2.1 * tCoord ijkl.2.2.1 ijkl.2.2.2 -
    tCoord ijkl.1 ijkl.2.2.2 * tCoord ijkl.2.2.1 ijkl.2.1) ∪
  {tCoord (0,0) (1,1) - tCoord (0,1) (1,0) - 1}

private theorem equations_iff {F : Type*} [Field F] [Algebra ℚ F] (M : Matrix Block Block F) :
    (∀ p ∈ equations, MvPolynomial.aeval (fun ij ↦ M ij.1 ij.2) p = 0) ↔
    blockEq M ∧ tensorEq F M.toBlocks₁₁ := by
  classical
  have hdiag (i j : Pair) : MvPolynomial.aeval (fun ij ↦ M ij.1 ij.2) (diagEntry i j) =
      (1 : Matrix Pair Pair F) i j := by
    by_cases hij : i = j <;> simp [diagEntry, Matrix.one_apply, hij]
  simp only [equations, Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Set.mem_singleton_iff,
    forall_eq, map_sub, map_mul, map_ofNat, map_one, entry, tCoord, MvPolynomial.aeval_X, sub_eq_zero,
    hdiag, Prod.forall, blockEq, tensorEq, coord, Matrix.toBlocks₁₁, Matrix.of_apply]
  tauto

private theorem zeroLocus_iff {F : Type*} [Field F] [CharZero F] [Algebra ℚ F] (M : Matrix Block Block F) :
    M ∈ zeroLocus equations ↔ ∃ A : GL (Fin 2) F, (rep F A : Matrix Block Block F) = M := by
  change (M.det ≠ 0 ∧ (∀ p ∈ equations, MvPolynomial.aeval (fun ij ↦ M ij.1 ij.2) p = 0)) ↔ _
  rw [equations_iff, image_iff]
  exact ⟨And.right, fun ⟨A,hA⟩ ↦
    ⟨hA ▸ GeneralLinearGroup.det_ne_zero (rep F A), A, hA⟩⟩

private theorem group_eq_zeroLocus : matrixSet (rep ℂ).range = zeroLocus equations := by
  ext M
  rw [zeroLocus_iff]
  constructor
  · rintro ⟨_, ⟨A, rfl⟩, rfl⟩
    exact ⟨A, rfl⟩
  · rintro ⟨A, rfl⟩
    exact ⟨rep ℂ A, ⟨A, rfl⟩, rfl⟩

open Polynomial in
private theorem nonsingular_path_connected :
    IsPathConnected {A : Matrix (Fin 2) (Fin 2) ℂ | A.det ≠ 0} := by
  rw [isPathConnected_iff]
  refine ⟨⟨1, by simp⟩, ?_⟩
  intro A hA B hB
  let line : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ A + z • (B - A)
  let l (i j : Fin 2) : ℂ[X] := C (A i j) + X * C ((B - A) i j)
  let p : ℂ[X] := l 0 0 * l 1 1 - l 0 1 * l 1 0
  have heval (z : ℂ) : p.eval z = (line z).det := by
    simp [p, l, line, det_fin_two, Matrix.smul_apply, smul_eq_mul]
  have h0 : line 0 = A := by simp [line]
  have h1 : line 1 = B := by simp [line]
  have hp : p ≠ 0 := by
    intro hp
    exact hA (by simpa [hp, h0] using (heval 0).symm)
  let s : Set ℂ := {z | p.IsRoot z}ᶜ
  have hc : IsPathConnected s :=
    (Polynomial.finite_setOfPred_isRoot hp).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  have hs0 : (0 : ℂ) ∈ s := by simpa [s, Polynomial.IsRoot, heval, h0] using hA
  have hs1 : (1 : ℂ) ∈ s := by simpa [s, Polynomial.IsRoot, heval, h1] using hB
  have hline : Continuous line := by
    apply continuous_matrix
    intro i j
    change Continuous (fun z : ℂ ↦ A i j + z * (B - A) i j)
    fun_prop
  have hpath := ((isPathConnected_iff.mp hc).2 0 hs0 1 hs1).map hline
  rw [h0, h1] at hpath
  apply hpath.mono
  rintro _ ⟨z,hz,rfl⟩
  simpa [s, Polynomial.IsRoot, heval] using hz

private theorem connected_group : IsConnected (zeroLocus (F := ℂ) equations) := by
  let f : Matrix (Fin 2) (Fin 2) ℂ → Matrix Block Block ℂ :=
    (blockHom ℂ).comp (tensorHom ℂ)
  have hset : zeroLocus (F := ℂ) equations = f '' {A | A.det ≠ 0} := by
    ext M
    rw [zeroLocus_iff]
    constructor
    · rintro ⟨A, rfl⟩
      exact ⟨(A : Matrix (Fin 2) (Fin 2) ℂ), GeneralLinearGroup.det_ne_zero A, rfl⟩
    · rintro ⟨A, hA, rfl⟩
      exact ⟨GeneralLinearGroup.mkOfDetNeZero A hA, rfl⟩
  rw [hset]
  apply nonsingular_path_connected.isConnected.image
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  have hT (i j : Pair) : ContinuousOn (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦
      tensorHom ℂ A i j) {A | A.det ≠ 0} := by
    simp only [show ∀ A : Matrix (Fin 2) (Fin 2) ℂ, tensorHom ℂ A i j =
      (A i.1 j.1 * A i.2 j.2) / A.det from fun A ↦ coord_tensor A (i.1,j.1) (i.2,j.2)]
    refine ContinuousOn.div ?_ ?_ (fun _ h ↦ h)
    · exact ((continuous_id.matrix_elem _ _).mul (continuous_id.matrix_elem _ _)).continuousOn
    · have hdet : (det : Matrix (Fin 2) (Fin 2) ℂ → ℂ) =
          fun A ↦ A 0 0 * A 1 1 - A 0 1 * A 1 0 := funext det_fin_two
      rw [hdet]
      exact (((continuous_id.matrix_elem _ _).mul (continuous_id.matrix_elem _ _)).sub
        ((continuous_id.matrix_elem _ _).mul (continuous_id.matrix_elem _ _))).continuousOn
  rcases i with i|i <;> rcases j with j|j
  · exact hT i j
  · exact continuousOn_const.mul ((hT i j).sub continuousOn_const)
  · exact continuousOn_const
  · exact continuousOn_const

private theorem commonZeros_isClosed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Set (MvPolynomial (ι × ι) ℂ)) :
    IsClosed (commonZeros (F := ℂ) P) := by
  have h : commonZeros (F := ℂ) P =
      ⋂ p ∈ P, {A : Matrix ι ι ℂ | MvPolynomial.eval (fun ij ↦ A ij.1 ij.2) p = 0} := by
    ext A
    simp [commonZeros, MvPolynomial.aeval_eq_eval]
  rw [h]
  refine isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ isClosed_eq ?_ continuous_const
  exact p.continuous_eval.comp (continuous_pi fun ij ↦ continuous_id.matrix_elem ij.1 ij.2)

private theorem zariskiConnected_group : zariskiConnected (matrixSet (rep ℂ).range) := by
  rw [group_eq_zeroLocus]
  refine ⟨connected_group.1, fun S T ↦ ?_⟩
  exact isPreconnected_iff_subset_of_disjoint_closed.mp connected_group.2 _ _
    (commonZeros_isClosed S) (commonZeros_isClosed T)

private def badMatrix (F : Type*) [Field F] : Matrix (Fin 2) (Fin 2) F :=
  diagonal ![-1,1]

private theorem bad_det (F : Type*) [Field F] : (badMatrix F).det = -1 := by
  simp [badMatrix]

private def bad (F : Type*) [Field F] : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero (badMatrix F) (by simp [bad_det])

private theorem bad_entry (F : Type*) [Field F] :
    (rep F (bad F) : Matrix Block Block F) (.inl (0,0)) (.inl (0,0)) = -1 := by
  change coord (tensorHom F (badMatrix F)) (0,0) (0,0) = -1
  rw [coord_tensor, bad_det]
  simp [badMatrix]

private theorem tensor_rescale {F : Type*} [Field F] (A : Matrix (Fin 2) (Fin 2) F)
    (hA : A.det ≠ 0) {r : F} (hr : r ≠ 0) :
    tensorHom F (r • A) = tensorHom F A := by
  ext i j
  change coord (tensorHom F (r • A)) (i.1,j.1) (i.2,j.2) =
    coord (tensorHom F A) (i.1,j.1) (i.2,j.2)
  simp only [coord_tensor, Matrix.smul_apply, smul_eq_mul, det_smul, Fintype.card_fin]
  field_simp

private theorem semisimple_group : semisimple (rep ℂ).range := by
  let G := (rep ℂ).range
  let u : SL(2, ℂ) →* G :=
    (rep ℂ).rangeRestrict.comp Matrix.SpecialLinearGroup.toGL
  have hu : Function.Surjective u := by
    rintro ⟨_, A, rfl⟩
    let a : Matrix (Fin 2) (Fin 2) ℂ := A
    have ha : a.det ≠ 0 := GeneralLinearGroup.det_ne_zero A
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq a.det⁻¹ (by decide : 0 < (2 : ℕ))
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hr
      exact ha hr.symm
    have hdet : (r • a).det = 1 := by
      rw [det_smul, Fintype.card_fin, hr, inv_mul_cancel₀ ha]
    refine ⟨⟨r • a, hdet⟩, Subtype.ext (Units.ext ?_)⟩
    change blockHom ℂ (tensorHom ℂ (r • a)) = blockHom ℂ (tensorHom ℂ a)
    rw [tensor_rescale a ha hr0]
  have hker : Subgroup.center SL(2, ℂ) ≤ u.ker := by
    intro A hA
    obtain ⟨r, hr, heq⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hr
    change u A = 1
    apply Subtype.ext
    apply Units.ext
    change blockHom ℂ (tensorHom ℂ (A : Matrix (Fin 2) (Fin 2) ℂ)) = 1
    rw [← heq, show Matrix.scalar (Fin 2) r = r • (1 : Matrix (Fin 2) (Fin 2) ℂ) by
      ext i j
      by_cases h : i = j <;> simp [Matrix.scalar, h],
      tensor_rescale 1 (by simp) hr0, map_one, map_one]
  let v : PSL(2, ℂ) →* G := QuotientGroup.lift _ u hker
  have hv : Function.Surjective v := by
    intro g
    obtain ⟨a, rfl⟩ := hu g
    exact ⟨QuotientGroup.mk a, QuotientGroup.lift_mk' _ hker a⟩
  have : Nontrivial G := by
    refine ⟨⟨⟨rep ℂ (bad ℂ), ⟨bad ℂ, rfl⟩⟩, 1, ?_⟩⟩
    intro h
    have he := congrArg (fun g : G ↦ ((g.val : GL Block ℂ) : Matrix Block Block ℂ)
      (.inl (0,0)) (.inl (0,0))) h
    change (rep ℂ (bad ℂ) : Matrix Block Block ℂ) (.inl (0,0)) (.inl (0,0)) =
      (1 : Matrix Block Block ℂ) (.inl (0,0)) (.inl (0,0)) at he
    rw [bad_entry, Matrix.one_apply_eq] at he
    exact neg_ne_self.mpr one_ne_zero he
  have hc : ∃ a : ℂ, a ≠ 0 ∧ a^2 ≠ 1 :=
    ⟨2, by norm_num, by norm_num⟩
  have : IsSimpleGroup PSL(2, ℂ) := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple' hc
  have : IsSimpleGroup G := IsSimpleGroup.isSimpleGroup_of_surjective v hv
  have : Group.IsPerfect PSL(2, ℂ) := ⟨SL2Simple.PSL_commutator_eq_top hc⟩
  have : Group.IsPerfect G := Group.IsPerfect.ofSurjective hv
  intro N hN hsolv _ _
  rcases hN.eq_bot_or_eq_top with hn | hn
  · exact hn
  · subst N
    have : Group.IsSolvable (⊤ : Subgroup G) := hsolv
    exact False.elim (Group.IsPerfect.not_isSolvable G
      (Group.isSolvable_of_surjective (fun g ↦ ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩ :
        Function.Surjective (⊤ : Subgroup G).subtype)))

private theorem norm_nonnegative_at_real (x : 𝓞 K)
    (h : 0 ≤ Algebra.norm ℤ x) : 0 ≤ realEmb (x : K) := by
  by_contra! hneg
  have hx : (x : K) ≠ 0 := by
    intro hx
    rw [hx, map_zero] at hneg
    exact lt_irrefl 0 hneg
  obtain ⟨c, hc, he⟩ := norm_real_formula (x : K)
  have hn := mul_neg_of_neg_of_pos hneg (hc hx)
  rw [← he, ← Algebra.coe_norm_int x] at hn
  exact not_lt_of_ge (by exact_mod_cast h) hn

private theorem integral_entry_nonneg {M : Matrix Block Block K}
    (hM : M ∈ integralPoints equations) :
    0 ≤ realEmb (M (.inl (0,0)) (.inl (0,0))) := by
  obtain ⟨A,hA⟩ := (zeroLocus_iff M).mp hM.1
  obtain ⟨B,hB⟩ := hM.2
  let a : Matrix (Fin 2) (Fin 2) K := A
  let b : Matrix Block Block (𝓞 K) := B
  have hentry (i j : Block) : (b i j : K) = M i j := congrArg (fun N : Matrix Block Block K ↦ N i j) hB
  have hproduct (i j k l : Fin 2) :
      M (.inl (i,k)) (.inl (j,l)) = a i j * a k l / a.det := by
    rw [← hA]
    exact coord_tensor a (i,j) (k,l)
  have hint (i j k l : Fin 2) :
      ∃ x : 𝓞 K, (x : K) = a i j * a k l / a.det :=
    ⟨b (.inl (i,k)) (.inl (j,l)), (hentry _ _).trans (hproduct i j k l)⟩
  let x := b (.inl (0,0)) (.inl (0,0))
  let z := b (.inl (0,0)) (.inr (0,0))
  have hx : (x : K) = a 0 0 ^ 2 / a.det := by
    rw [pow_two]
    exact (hentry _ _).trans (hproduct 0 0 0 0)
  have hv := ((equations_iff M).mp hM.1.2).1.2.2 (0,0) (0,0)
  rw [Matrix.one_apply_eq, ← hentry, ← hentry] at hv
  have hxz : x = 1 + 3 * z := by
    apply RingOfIntegers.coe_injective
    change (x : K) = algebraMap (𝓞 K) K (1 + 3 * z)
    simp only [map_add, map_mul, map_one, map_ofNat]
    exact eq_add_of_sub_eq' hv.symm
  have hnorm := norm_nonneg_of_congruent_one_square x z hxz
    (norm_square_from_field_matrix a (GeneralLinearGroup.det_ne_zero A) hint x hx)
  rw [← hentry]
  exact norm_nonnegative_at_real x hnorm

private theorem not_dense_projection :
    ¬ (zeroLocus (F := ℝ) equations ⊆
      closure (realEmb.toRingHom.mapMatrix '' integralPoints (K := K) equations)) := by
  intro h
  let q : Block := .inl (0,0)
  let b : Matrix Block Block ℝ := rep ℝ (bad ℝ)
  have hb : b ∈ zeroLocus (F := ℝ) equations := (zeroLocus_iff _).mpr ⟨bad ℝ, rfl⟩
  have hclosed : IsClosed {M : Matrix Block Block ℝ | 0 ≤ M q q} :=
    isClosed_le continuous_const (continuous_id.matrix_elem q q)
  have hsub : realEmb.toRingHom.mapMatrix '' integralPoints (K := K) equations ⊆
      {M : Matrix Block Block ℝ | 0 ≤ M q q} := by
    rintro _ ⟨M, hM, rfl⟩
    exact integral_entry_nonneg hM
  have hn : 0 ≤ b q q := closure_minimal hsub hclosed (h hb)
  change 0 ≤ (rep ℝ (bad ℝ) : Matrix Block Block ℝ) (.inl (0,0)) (.inl (0,0)) at hn
  rw [bad_entry] at hn
  norm_num at hn

end MO483625

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483625.main) := by
  intro h
  open MO483625 in
  exact not_dense_projection (h Block equations (rep ℂ).range group_eq_zeroLocus
    zariskiConnected_group semisimple_group K K_degree not_totally_real
    realEmb.toRingHom)
