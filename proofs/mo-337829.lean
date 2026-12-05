import OMAStatements.S_mo_337829
import Mathlib

namespace OMA.S_mo_337829

open Module

private theorem words_span (n : ℕ) :
    Submodule.span ℚ (words ℚ n) = ⊤ := by
  let S := Submodule.span ℚ (words ℚ n)
  have of_mem (i : Fin n) : FreeLieAlgebra.of ℚ i ∈ S :=
    Submodule.subset_span ⟨([], i), rfl⟩
  have gen_closed (i : Fin n) (y : FreeLieAlgebra ℚ (Fin n)) (hy : y ∈ S) :
      ⁅FreeLieAlgebra.of ℚ i, y⁆ ∈ S := by
    refine Submodule.span_induction (p := fun y _ => ⁅FreeLieAlgebra.of ℚ i, y⁆ ∈ S) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨⟨l, j⟩, rfl⟩
      exact Submodule.subset_span ⟨(i :: l, j), rfl⟩
    · simp
    · intro x z _ _ hx hz
      rw [lie_add]
      exact S.add_mem hx hz
    · intro c x _ hx
      rw [lie_smul]
      exact S.smul_mem c hx
  have word_closed (l : List (Fin n)) (j : Fin n)
      (y : FreeLieAlgebra ℚ (Fin n)) (hy : y ∈ S) : ⁅word ℚ l j, y⁆ ∈ S := by
    induction l generalizing y with
    | nil => exact gen_closed j y hy
    | cons i l ih =>
      rw [word, lie_lie]
      exact S.sub_mem (gen_closed i _ (ih y hy)) (ih _ (gen_closed i y hy))
  have bracket_closed (x y : FreeLieAlgebra ℚ (Fin n)) (hx : x ∈ S) (hy : y ∈ S) :
      ⁅x, y⁆ ∈ S := by
    refine Submodule.span_induction (p := fun x _ => ⁅x, y⁆ ∈ S) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨l, j⟩, rfl⟩
      exact word_closed l j y hy
    · simp
    · intro x z _ _ hx hz
      rw [add_lie]
      exact S.add_mem hx hz
    · intro c x _ hx
      rw [smul_lie]
      exact S.smul_mem c hx
  let L : LieSubalgebra ℚ (FreeLieAlgebra ℚ (Fin n)) :=
    { S with lie_mem' := fun hx hy => bracket_closed _ _ hx hy }
  let g : FreeLieAlgebra ℚ (Fin n) →ₗ⁅ℚ⁆ L :=
    FreeLieAlgebra.lift ℚ fun i => ⟨FreeLieAlgebra.of ℚ i, of_mem i⟩
  have hEq : L.incl.comp g = LieHom.id := by
    apply FreeLieAlgebra.hom_ext
    simp [g]
  apply eq_top_iff.mpr
  intro x _
  have hx := DFunLike.congr_fun hEq x
  change (g x : FreeLieAlgebra ℚ (Fin n)) = x at hx
  exact hx ▸ (g x).property

private abbrev LQ := FreeLieAlgebra ℚ (Fin 3)

private noncomputable def triple : Fin 3 → LQ :=
  ![word ℚ [0, 0, 1] 2, word ℚ [1, 0, 0] 2, word ℚ [2, 0, 0] 1]

private def letters : Fin 3 → Fin 4 → Fin 3 :=
  ![![0, 1, 2, 0], ![0, 2, 0, 1], ![0, 1, 0, 2]]

private def generatorMatrix (p : Fin 4 → Fin 3) (i : Fin 3) : Matrix (Fin 5) (Fin 5) ℚ :=
  fun a b => if a.val < 4 ∧ b.val = a.val + 1 ∧ p ⟨a.val % 4, by omega⟩ = i then 1 else 0

private instance : LieRing (Matrix (Fin 5) (Fin 5) ℚ) := LieRing.ofAssociativeRing
private instance : LieAlgebra ℚ (Matrix (Fin 5) (Fin 5) ℚ) := LieAlgebra.ofAssociativeAlgebra

private noncomputable def detect (i : Fin 3) : LQ →ₗ[ℚ] ℚ :=
  (Matrix.entryLinearMap ℚ ℚ 0 4).comp
    (FreeLieAlgebra.lift ℚ (generatorMatrix (letters i))).toLinearMap

private theorem detect_values (i j : Fin 3) :
    detect i (triple j) = if i = j then ![(-2 : ℚ), 2, 2] i else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [detect, triple, word, LieHom.coe_toLinearMap, LieHom.map_lie, FreeLieAlgebra.lift_of_apply,
      LieRing.of_associative_ring_bracket, Matrix.entryLinearMap,
      Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_succ, generatorMatrix, letters] <;> decide +kernel

private theorem triple_independent : LinearIndependent ℚ triple := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have h := congrArg (detect i) hc
  simp only [map_sum, map_smul, map_zero, detect_values, smul_eq_mul] at h
  fin_cases i <;> norm_num [Fin.sum_univ_succ] at h ⊢ <;> linarith

private theorem rationalize_word (n : ℕ) (l : List (Fin n)) (j : Fin n) :
    rationalize n (word ℤ l j) = word ℚ l j := by
  have hof (i : Fin n) : rationalize n (FreeLieAlgebra.of ℤ i) = FreeLieAlgebra.of ℚ i :=
    FreeLieAlgebra.lift_of_apply (R := ℤ) (FreeLieAlgebra.of ℚ) i
  induction l with
  | nil => exact hof j
  | cons i l ih => rw [word, word, LieHom.map_lie, ih, hof]

private theorem half_identity {L : Type*} [LieRing L] (x y z : L) :
    ⁅x, ⁅z, ⁅x, y⁆⁆⁆ + ⁅x, ⁅z, ⁅x, y⁆⁆⁆ =
      ⁅y, ⁅x, ⁅x, z⁆⁆⁆ + ⁅z, ⁅x, ⁅x, y⁆⁆⁆ - ⁅x, ⁅x, ⁅y, z⁆⁆⁆ := by
  have h₁ : ⁅⁅y, x⁆, ⁅x, z⁆⁆ = -⁅⁅x, y⁆, ⁅x, z⁆⁆ := by
    conv_lhs => rw [← lie_skew y x, neg_lie]
  have h₂ : ⁅⁅z, x⁆, ⁅x, y⁆⁆ = ⁅⁅x, y⁆, ⁅x, z⁆⁆ := by
    conv_lhs => rw [← lie_skew z x, neg_lie, lie_skew]
  have h₃ : ⁅y, ⁅x, z⁆⁆ = ⁅x, ⁅y, z⁆⁆ + ⁅z, ⁅x, y⁆⁆ := by
    rw [leibniz_lie x y z, ← lie_skew z ⁅x, y⁆]
    abel
  rw [leibniz_lie y x (⁅x, z⁆), leibniz_lie z x (⁅x, y⁆), h₁, h₂, h₃, lie_add]
  abel

end OMA.S_mo_337829

open OMA.S_mo_337829 Module

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337829.main) := by
  intro h
  classical
  have hs := triple_independent.linearIndepOn_id
  have hsub : Set.range triple ⊆ words ℚ 3 := by
    rintro w ⟨i, rfl⟩
    fin_cases i
    · exact ⟨([0, 0, 1], 2), rfl⟩
    · exact ⟨([1, 0, 0], 2), rfl⟩
    · exact ⟨([2, 0, 0], 1), rfl⟩
  have ht : ⊤ ≤ Submodule.span ℚ (words ℚ 3) := (words_span 3).ge
  let ι := hs.extend hsub
  let B : Basis ι ℚ LQ := Basis.extendLe hs hsub ht
  let j (i : Fin 3) : ι := ⟨triple i, hs.subset_extend hsub ⟨i, rfl⟩⟩
  have hj (i : Fin 3) : B (j i) = triple i := Basis.extendLe_apply_self hs hsub ht _
  have hjinj : Function.Injective j := fun i k e =>
    triple_independent.injective (congrArg Subtype.val e)
  have hwords (i : ι) : B i ∈ words ℚ 3 := by
    rw [show B i = i.val from Basis.extendLe_apply_self hs hsub ht _]
    exact hs.extend_subset hsub i.property
  obtain ⟨C, hC⟩ := h 3 ι B hwords
  let f : FreeLieAlgebra ℤ (Fin 3) →ₗ[ℤ] ℚ :=
    ((B.coord (j 2)).restrictScalars ℤ).comp (rationalize 3).toLinearMap
  let g : FreeLieAlgebra ℤ (Fin 3) →ₗ[ℤ] ℚ :=
    (Int.castAddHom ℚ).toIntLinearMap.comp (C.coord (j 2))
  have hfg : f = g := by
    apply C.ext
    intro i
    simp [f, g, hC i, Basis.coord_apply, Finsupp.single_apply]
  let dZ := word ℤ [0, 2, 0] (1 : Fin 3)
  let dQ := word ℚ [0, 2, 0] (1 : Fin 3)
  have hd : dQ + dQ = B (j 1) + B (j 2) - B (j 0) := by
    simp only [hj, triple]
    exact half_identity (FreeLieAlgebra.of ℚ (0 : Fin 3)) (FreeLieAlgebra.of ℚ 1) (FreeLieAlgebra.of ℚ 2)
  have hcoord := congrArg (B.coord (j 2)) hd
  have h21 : j 2 ≠ j 1 := fun e => (by decide : (2 : Fin 3) ≠ 1) (hjinj e)
  have h20 : j 2 ≠ j 0 := fun e => (by decide : (2 : Fin 3) ≠ 0) (hjinj e)
  simp [Basis.coord_apply, h21, h20] at hcoord
  have hfZ : f dZ = B.coord (j 2) dQ := by
    change B.coord (j 2) (rationalize 3 dZ) = _
    rw [rationalize_word]
  have hIntRat : ((C.coord (j 2) dZ : ℤ) : ℚ) = B.coord (j 2) dQ := by
    rw [← hfZ]
    exact (DFunLike.congr_fun hfg dZ).symm
  have hInt : C.coord (j 2) dZ + C.coord (j 2) dZ = (1 : ℤ) := by
    exact_mod_cast (show ((C.coord (j 2) dZ : ℤ) : ℚ) + ((C.coord (j 2) dZ : ℤ) : ℚ) = 1 by
      rw [hIntRat]
      exact hcoord)
  omega
