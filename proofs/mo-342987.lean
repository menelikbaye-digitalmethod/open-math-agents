import OMAStatements.S_mo_342987

open Set
open scoped BigOperators

namespace WeylPartition

variable {ι V D : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup D] [Module ℝ D] (P : RootPairing ι ℝ V D)

private theorem opposite (i : ι) :
    P.reflection (P.reflectionPerm i i) = P.reflection i := by
  rw [P.reflection_reflectionPerm, ← sq, P.reflection_sq, one_mul]

private theorem positiveRep (p : V →ₗ[ℝ] ℝ) (hp : ∀ i, p (P.root i) ≠ 0) (i : ι) :
    ∃ j, 0 < p (P.root j) ∧ P.reflection j = P.reflection i := by
  rcases lt_or_gt_of_ne (hp i) with hn | hpos
  · exact ⟨P.reflectionPerm i i, by simpa using hn, opposite P i⟩
  · exact ⟨i, hpos, rfl⟩

private theorem conjugate_out (K : Subgroup (V ≃ₗ[ℝ] V)) {i j : ι}
    (hi : P.reflection i ∈ K) (hj : P.reflection j ∉ K) :
    P.reflection (P.reflectionPerm i j) ∉ K := by
  intro h
  apply hj
  have hz := K.mul_mem (K.mul_mem hi h) hi
  rwa [← P.reflection_reflectionPerm, P.reflectionPerm_self] at hz

private def fixedOutside (K : Subgroup (V ≃ₗ[ℝ] V)) : Submodule ℝ V where
  carrier := {v | ∀ i, P.reflection i ∉ K → P.reflection i v = v}
  zero_mem' _ _ := map_zero _
  add_mem' ha hb i hi := by rw [map_add, ha i hi, hb i hi]
  smul_mem' c _ ha i hi := by rw [map_smul, ha i hi]

private theorem invariant (K : Subgroup (V ≃ₗ[ℝ] V)) (i : ι) :
    fixedOutside P K ∈ Module.End.invtSubmodule (P.reflection i) := by
  apply (Module.End.mem_invtSubmodule _).mpr
  intro v hv
  change P.reflection i v ∈ fixedOutside P K
  by_cases hi : P.reflection i ∈ K
  · intro j hj
    have hh := hv (P.reflectionPerm i j) (conjugate_out P K hi hj)
    rw [P.reflection_reflectionPerm] at hh
    simpa [LinearEquiv.mul_apply] using congrArg (P.reflection i) hh
  · simpa only [hv i hi] using hv

end WeylPartition

open WeylPartition

theorem OMA.solution : type_of% @OMA.S_mo_342987.main := by
  classical
  intro ι V D _ _ _ _ _ _ _ P _ _ _ p h hp hh
  dsimp only
  let W := Subgroup.closure (range P.reflection)
  let A := {i : ι | 0 < p (P.root i) ∧ 0 < h (P.root i)}
  let B := {i : ι | 0 < p (P.root i) ∧ h (P.root i) < 0}
  let H := Subgroup.closure (P.reflection '' A)
  let K := Subgroup.closure (P.reflection '' B)
  change H = W ∨ K = W
  have sub (S : Set ι) : Subgroup.closure (P.reflection '' S) ≤ W :=
    Subgroup.closure_mono (fun _ ⟨i, _, hi⟩ => ⟨i, hi⟩)
  have hA {i : ι} (hi : i ∈ A) : P.reflection i ∈ H :=
    Subgroup.subset_closure ⟨i, hi, rfl⟩
  have hB {i : ι} (hi : i ∈ B) : P.reflection i ∈ K :=
    Subgroup.subset_closure ⟨i, hi, rfl⟩
  by_cases hHW : H = W
  · exact Or.inl hHW
  right
  let C := {i : ι | 0 < p (P.root i) ∧ P.reflection i ∉ H}
  have hC : Nonempty C := by
    by_contra! he
    apply hHW
    apply le_antisymm (sub A) ((Subgroup.closure_le _).mpr ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj, e⟩ := positiveRep P p hp i
    rw [← e]
    by_contra hn
    exact isEmptyElim (⟨j, hj, hn⟩ : C)
  have negC {i : ι} (hi : i ∈ C) : h (P.root i) < 0 := by
    rcases lt_or_gt_of_ne (hh i) with hneg | hpos
    · exact hneg
    · exact (hi.2 (hA ⟨hi.1, hpos⟩)).elim
  have stable {i : ι} (hi : i ∈ A) {j : ι} (hj : j ∈ C) : P.reflectionPerm i j ∈ C := by
    let k := P.reflectionPerm i j
    have hk : P.reflection k ∉ H := conjugate_out P H (hA hi) hj.2
    refine ⟨?_, hk⟩
    change 0 < p (P.root k)
    by_contra! hle
    have hneg : p (P.root k) < 0 := lt_of_le_of_ne hle (hp k)
    have ho : P.reflectionPerm k k ∈ C := ⟨by simpa using hneg, by rwa [opposite]⟩
    have hhk : 0 < h (P.root k) := by simpa using negC ho
    have formula (f : V →ₗ[ℝ] ℝ) :
        f (P.root k) = f (P.root j) - P.pairing j i * f (P.root i) := by
      simp [k, P.root_reflectionPerm, P.reflection_apply_root]
    have hcp : 0 < P.pairing j i := by
      by_contra! hcp
      linarith [formula p, hj.1, mul_nonpos_of_nonpos_of_nonneg hcp hi.1.le]
    linarith [formula h, negC hj, mul_pos hcp hi.2]
  let x : V := ∑ j : C, P.root j.val
  have hx : 0 < p x := by
    change 0 < p (∑ j : C, P.root j.val)
    rw [map_sum]
    exact Finset.sum_pos (fun (j : C) _ => j.property.1) Finset.univ_nonempty
  have hfix {i : ι} (hi : i ∈ A) : P.reflection i x = x := by
    let e : C ≃ C := {
      toFun j := ⟨_, stable hi j.property⟩
      invFun j := ⟨_, stable hi j.property⟩
      left_inv j := Subtype.ext (P.reflectionPerm_self i j)
      right_inv j := Subtype.ext (P.reflectionPerm_self i j) }
    change P.reflection i (∑ j : C, P.root j.val) = _
    rw [map_sum]
    exact (show (∑ j : C, P.root (e j).val) = x from e.sum_comp (fun j : C => P.root j.val)) ▸
      (Finset.sum_congr rfl fun j _ => (P.root_reflectionPerm i j.val).symm)
  have hmem : x ∈ fixedOutside P K := by
    intro i hi
    obtain ⟨j, hj, e⟩ := positiveRep P p hp i
    rw [← e] at hi ⊢
    rcases lt_or_gt_of_ne (hh j) with hn | hpos
    · exact (hi (hB ⟨hj, hn⟩)).elim
    · exact hfix ⟨hj, hpos⟩
  have hn : fixedOutside P K ≠ ⊥ := by
    intro he
    rw [he, Submodule.mem_bot] at hmem
    simp [hmem] at hx
  have ht := RootPairing.IsIrreducible.eq_top_of_invtSubmodule_reflection
    (P := P) _ (invariant P K) hn
  apply le_antisymm (sub B) ((Subgroup.closure_le _).mpr ?_)
  rintro _ ⟨i, rfl⟩
  by_contra hi
  have hm : P.root i ∈ fixedOutside P K := ht ▸ Submodule.mem_top
  have he := hm i hi
  rw [P.reflection_apply_self] at he
  have e := congrArg p he
  rw [map_neg] at e
  exact hp i (by linarith)
