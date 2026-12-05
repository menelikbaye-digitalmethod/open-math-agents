import OMAStatements.S_mo_453901

namespace OMA.S_mo_453901

def intSign (t : ZMod 2) : ℤ := if t = 0 then 1 else -1

theorem cast_intSign (t : ZMod 2) : (intSign t : ℝ) = signBit t := by
  by_cases h : t = 0 <;> simp [h, intSign, signBit]

theorem sign_add (a b : ZMod 2) :
    signBit (a + b) = signBit a * signBit b := by
  have h : ∀ u v : ZMod 2, intSign (u + v) = intSign u * intSign v := by decide
  simpa [cast_intSign] using congrArg (fun n : ℤ => (n : ℝ)) (h a b)

theorem walsh_add_left (a b c : V) :
    walsh (a + b) c = walsh a c * walsh b c := by
  unfold walsh
  rw [← sign_add]
  congr 1
  simp [dot, add_mul, add_left_comm, add_assoc]

theorem walsh_add_right (a b c : V) :
    walsh a (b + c) = walsh a b * walsh a c := by
  unfold walsh
  rw [← sign_add]
  congr 1
  simp [dot, mul_add, add_left_comm, add_assoc]

theorem blocks_one : blocks ⟨0, 0, 0⟩ = 1 := by
  ext <;> simp [blocks, walsh, signBit, dot, Matrix.one_apply]

theorem blocks_mul (g h : Extra) : blocks (g * h) = blocks g * blocks h := by
  apply Prod.ext
  · funext k
    change walsh (g.x + h.x) k.1 * walsh (g.y + h.y) k.2 =
      (walsh g.x k.1 * walsh g.y k.2) * (walsh h.x k.1 * walsh h.y k.2)
    rw [walsh_add_left, walsh_add_left]
    ring
  · ext i j
    change (if i = (g.x + h.x) + j then
        signBit (g.z + h.z + dot g.y h.x) * walsh (g.y + h.y) j else 0) =
      ((blocks g).2 * (blocks h).2) i j
    rw [Matrix.mul_apply]
    simp only [blocks, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [add_assoc, walsh_add_left, walsh_add_right, sign_add, sign_add]
    by_cases e : i = g.x + (h.x + j) <;> simp [e, walsh]
    ring

def representation : Extra →* Blocks where
  toFun := blocks
  map_one' := blocks_one
  map_mul' := blocks_mul

noncomputable def transform : MonoidAlgebra ℝ Extra →ₐ[ℝ] Blocks :=
  MonoidAlgebra.lift ℝ Blocks Extra representation

/-- Orthogonality of the eight rows of the binary character table. -/
theorem orthogonal (a b : V) :
    ∑ j : V, walsh a j * walsh b j = if a = b then 8 else 0 := by
  have table : ∀ u v : V, (∑ j : V, intSign (dot u j) * intSign (dot v j)) =
      if u = v then (8 : ℤ) else 0 := by decide
  have h := congrArg (fun n : ℤ => (n : ℝ)) (table a b)
  simpa [Int.cast_sum, Int.cast_ite, cast_intSign, walsh] using h

theorem sign_pair (a b : ZMod 2) : signBit a * signBit b = if a = b then 1 else -1 := by
  have h : ∀ u v : ZMod 2, intSign u * intSign v = if u = v then 1 else -1 := by decide
  simpa [Int.cast_ite, cast_intSign] using congrArg (fun n : ℤ => (n : ℝ)) (h a b)

/-- Scaled Fourier inversion at one group element. -/
noncomputable def recover (g : Extra) : Blocks →ₗ[ℝ] ℝ :=
  (∑ u : V, ∑ v : V, (walsh g.x u * walsh g.y v) •
    ((LinearMap.proj (u, v)) ∘ₗ (LinearMap.fst ℝ _ _))) +
  (8 : ℝ) • ∑ j : V, (signBit g.z * walsh g.y j) •
    ((Matrix.entryLinearMap ℝ ℝ (g.x + j) j) ∘ₗ (LinearMap.snd ℝ _ _))

theorem scalar_orthogonal (g h : Extra) :
    (∑ u : V, ∑ v : V, (walsh g.x u * walsh g.y v) * (blocks h).1 (u, v)) =
      (if g.x = h.x then 8 else 0) * (if g.y = h.y then 8 else 0) := by
  rw [← orthogonal, ← orthogonal, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  dsimp [blocks]
  ring

theorem matrix_orthogonal (g h : Extra) :
    (∑ j : V, (signBit g.z * walsh g.y j) * (blocks h).2 (g.x + j) j) =
      if g.x = h.x then (signBit g.z * signBit h.z) * (if g.y = h.y then 8 else 0) else 0 := by
  by_cases e : g.x = h.x
  · simp only [blocks, e, if_true]
    rw [← orthogonal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp [blocks, e]

theorem recover_blocks (g h : Extra) :
    recover g (blocks h) = if g = h then 128 else 0 := by
  simp only [recover, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply,
    Matrix.entryLinearMap_apply, smul_eq_mul]
  rw [scalar_orthogonal, matrix_orthogonal, sign_pair]
  cases g with
  | mk x y z =>
    cases h with
    | mk u v t =>
      by_cases hx : x = u <;> by_cases hy : y = v <;> by_cases hz : z = t <;>
        norm_num [Extra.mk.injEq, hx, hy, hz]

theorem recover_transform (g : Extra) (f : MonoidAlgebra ℝ Extra) :
    recover g (transform f) = 128 * f.coeff g := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, mul_add]
  | single h r =>
    rw [transform, MonoidAlgebra.lift_single, map_smul]
    change r * recover g (blocks h) = _
    rw [recover_blocks, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases he : g = h <;> simp [he, Ne.symm, mul_comm]

theorem transform_injective : Function.Injective transform := by
  intro a b h
  apply MonoidAlgebra.coeff_injective
  ext g
  have eq := congrArg (recover g) h
  rw [recover_transform, recover_transform] at eq
  linarith

theorem same_dimension :
    Module.finrank ℝ (MonoidAlgebra ℝ Extra) = Module.finrank ℝ Blocks := by
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis Extra ℝ)]
  change Fintype.card Extra = Module.finrank ℝ (((V × V) → ℝ) × Matrix V V ℝ)
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_matrix,
    Module.finrank_self]
  set_option maxRecDepth 9999 in rfl

theorem decomposition :
    ∃ e : MonoidAlgebra ℝ Extra ≃ₐ[ℝ] Blocks,
      ∀ g : Extra, e (MonoidAlgebra.single g (1 : ℝ)) = blocks g := by
  let := Module.Finite.of_basis (MonoidAlgebra.basis Extra ℝ)
  have surj : Function.Surjective transform :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := transform.toLinearMap) same_dimension).mp transform_injective
  refine ⟨AlgEquiv.ofBijective transform ⟨transform_injective, surj⟩, ?_⟩
  intro g
  change MonoidAlgebra.lift ℝ Blocks Extra representation (MonoidAlgebra.single g 1) = _
  simp [representation]

end OMA.S_mo_453901

theorem OMA.solution : type_of% @OMA.S_mo_453901.main := by
  obtain ⟨e, he⟩ := OMA.S_mo_453901.decomposition
  refine ⟨e, he, fun f => ?_⟩
  rw [← MulEquiv.isUnit_map (x := f) e, Prod.isUnit_iff, Pi.isUnit_iff, Matrix.isUnit_iff_isUnit_det]
  simp only [isUnit_iff_ne_zero]
