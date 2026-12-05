import OMAStatements.S_mo_299311
import Mathlib

namespace MO299311
open OMA.S_mo_299311
open scoped InnerProductSpace ComplexConjugate

/-- Hilbert spaces are reflexive. -/
lemma reflexive_of_hilbert (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ E) := by
  intro φ
  let gl : E →ₗ[ℂ] ℂ :=
    { toFun := fun x => conj (φ (InnerProductSpace.toDual ℂ E x))
      map_add' := fun x y => by simp
      map_smul' := fun c x => by
        show conj (φ (InnerProductSpace.toDual ℂ E (c • x))) =
          c * conj (φ (InnerProductSpace.toDual ℂ E x))
        rw [map_smulₛₗ, map_smul, smul_eq_mul, map_mul]
        simp }
  have hb : ∀ x, ‖gl x‖ ≤ ‖φ‖ * ‖x‖ := by
    intro x
    show ‖conj (φ (InnerProductSpace.toDual ℂ E x))‖ ≤ ‖φ‖ * ‖x‖
    rw [RCLike.norm_conj]
    calc ‖φ (InnerProductSpace.toDual ℂ E x)‖ ≤ ‖φ‖ * ‖InnerProductSpace.toDual ℂ E x‖ :=
          φ.le_opNorm _
      _ = ‖φ‖ * ‖x‖ := by rw [LinearIsometryEquiv.norm_map]
  let g : StrongDual ℂ E := LinearMap.mkContinuous gl ‖φ‖ hb
  refine ⟨(InnerProductSpace.toDual ℂ E).symm g, ?_⟩
  ext ℓ
  rw [NormedSpace.dual_def]
  obtain ⟨x, rfl⟩ := (InnerProductSpace.toDual ℂ E).surjective ℓ
  rw [InnerProductSpace.toDual_apply_apply, ← inner_conj_symm,
    InnerProductSpace.toDual_symm_apply]
  show conj (conj (φ (InnerProductSpace.toDual ℂ E x))) = φ (InnerProductSpace.toDual ℂ E x)
  simp

/-- Reflexivity transfers along mutually inverse continuous linear maps. -/
lemma reflexive_transfer {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E →L[ℂ] F) (g : F →L[ℂ] E)
    (hfg : ∀ y, f (g y) = y) (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ E)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ F) := by
  intro Φ
  let pre : StrongDual ℂ E →L[ℂ] StrongDual ℂ F := (ContinuousLinearMap.compL ℂ F E ℂ).flip g
  obtain ⟨x, hx⟩ := hE (Φ.comp pre)
  refine ⟨f x, ?_⟩
  ext m
  rw [NormedSpace.dual_def]
  have h1 : ((m.comp f).comp g) = m := by ext y; simp [hfg]
  have h2 := congrArg (fun Ψ : StrongDual ℂ (StrongDual ℂ E) => Ψ (m.comp f)) hx
  simp only [NormedSpace.dual_def, ContinuousLinearMap.comp_apply] at h2
  change m (f x) = Φ m
  rw [h2]
  congr 1

noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

noncomputable def e (n : ℕ) : H := lp.single 2 n (1 : ℂ)

lemma inner_e (i : ℕ) (x : H) : ⟪e i, x⟫_ℂ = x i := by
  simp [e, lp.inner_single_left]

lemma norm_e0 : ‖e 0‖ = 1 := by
  rw [e, lp.norm_single (by norm_num)]; simp

/-- column operators `x ↦ ⟪e₀, x⟫ v` -/
noncomputable def colLin : H →ₗ[ℂ] (H →L[ℂ] H) where
  toFun v := (innerSL ℂ (e 0)).smulRight v
  map_add' v w := by ext1 x; simp [smul_add]
  map_smul' c v := by ext1 x; simp [smul_smul, mul_comm]

lemma colLin_apply (v x : H) : colLin v x = ⟪e 0, x⟫_ℂ • v := by
  simp [colLin, innerSL_apply_apply]

lemma norm_col (v : H) : ‖colLin v‖ ≤ 1 * ‖v‖ := by
  show ‖(innerSL ℂ (e 0)).smulRight v‖ ≤ 1 * ‖v‖
  rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_e0]

noncomputable def col : H →L[ℂ] (H →L[ℂ] H) := LinearMap.mkContinuous colLin 1 norm_col

lemma col_apply (v x : H) : col v x = ⟪e 0, x⟫_ℂ • v := colLin_apply v x

lemma col_e0 (v : H) : col v (e 0) = v := by
  rw [col_apply, inner_e]; simp [e, lp.single_apply]

noncomputable def A : Submodule ℂ (H →L[ℂ] H) := LinearMap.range (col : H →ₗ[ℂ] (H →L[ℂ] H))

lemma mem_A {a : H →L[ℂ] H} : a ∈ A ↔ col (a (e 0)) = a := by
  constructor
  · rintro ⟨v, rfl⟩
    show col (col v (e 0)) = col v
    rw [col_e0]
  · intro h; exact ⟨a (e 0), h⟩

lemma A_mul : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A := by
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
  refine ⟨⟪e 0, w⟫_ℂ • v, ?_⟩
  ext1 x
  show col (⟪e 0, w⟫_ℂ • v) x = col v (col w x)
  rw [col_apply, col_apply, col_apply, inner_smul_right, smul_smul]

lemma A_closed : IsClosed (A : Set (H →L[ℂ] H)) := by
  have : (A : Set (H →L[ℂ] H)) = {a | col (a (e 0)) = a} := by
    ext a; exact mem_A
  rw [this]
  exact isClosed_eq (col.continuous.comp (ContinuousLinearMap.apply ℂ H (e 0)).continuous)
    continuous_id

noncomputable def fA : H →L[ℂ] A := (col : H →L[ℂ] (H →L[ℂ] H)).codRestrict A (fun v => ⟨v, rfl⟩)
noncomputable def gA : A →L[ℂ] H := (ContinuousLinearMap.apply ℂ H (e 0)).comp A.subtypeL

lemma fg (a : A) : fA (gA a) = a := by
  apply Subtype.ext
  show col (a.1 (e 0)) = a.1
  exact mem_A.mp a.2

lemma gf (v : H) : gA (fA v) = v := col_e0 v

lemma H_not_fd : ¬ FiniteDimensional ℂ H := by
  intro hfd
  have hon : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_e]
    simp [e, lp.single_apply, Pi.single_apply, eq_comm]
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) e hon.linearIndependent

theorem disproof : ¬ (type_of% @OMA.S_mo_299311.main) := by
  intro h
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ A) :=
    reflexive_transfer fA gA fg (reflexive_of_hilbert H)
  have hfd := h H A A_mul A_closed hrefl
  apply H_not_fd
  let L : H ≃ₗ[ℂ] A := LinearEquiv.ofLinear fA.toLinearMap gA.toLinearMap
    (LinearMap.ext fg) (LinearMap.ext gf)
  exact LinearEquiv.finiteDimensional L.symm

end MO299311

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299311.main) := MO299311.disproof
