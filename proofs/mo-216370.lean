import OMAStatements.S_mo_216370
import Mathlib
open scoped BigOperators
private def unitri {m : ℕ} {F : Type*} [Field F] (A : Matrix (Fin m) (Fin m) F) : Prop :=
  (∀ i j, j < i → A i j = 0) ∧ (∀ i, A i i = 1)
private theorem unitri_one {m : ℕ} {F : Type*} [Field F] :
    unitri (1 : Matrix (Fin m) (Fin m) F) := by
  constructor
  · intro i j h
    simp [ne_of_gt h]
  · intro i
    simp
private theorem unitri_mul {m : ℕ} {F : Type*} [Field F]
    {A B : Matrix (Fin m) (Fin m) F} (ha : unitri A) (hb : unitri B) : unitri (A * B) := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : k < i
    · rw [ha.1 i k h, zero_mul]
    · rw [hb.1 k j (lt_of_lt_of_le hij (le_of_not_gt h)), mul_zero]
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [ha.2, hb.2, mul_one]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [ha.1 i k h, zero_mul]
      · rw [hb.1 k i h, mul_zero]
    · simp
private theorem unitri_inv {m : ℕ} {F : Type*} [Field F]
    (A : Matrix.GeneralLinearGroup (Fin m) F) (ha : unitri A.val) : unitri (A⁻¹).val := by
  have hprod : A.val * (A⁻¹).val = 1 := by
    change (A * A⁻¹).val = (1 : Matrix.GeneralLinearGroup (Fin m) F).val
    rw [mul_inv_cancel]
  have hrow (d : ℕ) : ∀ (i j : Fin m), m - i.val = d → j ≤ i →
      (A⁻¹).val i j = (1 : Matrix (Fin m) (Fin m) F) i j := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i j hi hij
      have he := congrArg (fun M : Matrix (Fin m) (Fin m) F => M i j) hprod
      change (A.val * (A⁻¹).val) i j = _ at he
      rw [Matrix.mul_apply, Finset.sum_eq_single i, ha.2, one_mul] at he
      · exact he
      · intro k _ hk
        rcases lt_or_gt_of_ne hk with h | h
        · rw [ha.1 i k h, zero_mul]
        · have h' : j < k := lt_of_le_of_lt hij h
          have hki : i.val < k.val := h
          rw [ih (m - k.val) (by omega) k j rfl h'.le, Matrix.one_apply,
            if_neg (ne_of_gt h'), mul_zero]
      · simp
  constructor
  · intro i j hij
    rw [hrow _ i j rfl hij.le, Matrix.one_apply, if_neg (ne_of_gt hij)]
  · intro i
    rw [hrow _ i i rfl le_rfl]
    simp
private theorem first_mul {n : ℕ} {F : Type*} [Field F]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (ha : unitri A) (hb : unitri B)
    (i : Fin n) : (A * B) i.castSucc i.succ = A i.castSucc i.succ + B i.castSucc i.succ := by
  classical
  have hc : i.castSucc.val = i.val := rfl
  have hs : i.succ.val = i.val + 1 := rfl
  have hlt : i.castSucc < i.succ := by omega
  have hne : i.castSucc ≠ i.succ := ne_of_lt hlt
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({i.castSucc, i.succ} : Finset (Fin (n + 1))))]
  · rw [Finset.sum_pair hne, ha.2, hb.2, one_mul, mul_one, add_comm]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hk₁ : k.val ≠ i.castSucc.val := fun h => hk.1 (Fin.ext h)
    have hk₂ : k.val ≠ i.succ.val := fun h => hk.2 (Fin.ext h)
    have hor : k < i.castSucc ∨ i.succ < k := by omega
    rcases hor with h | h
    · rw [ha.1 _ _ h, zero_mul]
    · rw [hb.1 _ _ h, mul_zero]
theorem OMA.solution : type_of% @OMA.S_mo_216370.main := by
  classical
  intro p pp F _ _ _ _ n hn
  let U : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) F) := {
    carrier := { A | unitri A.val }
    one_mem' := unitri_one
    mul_mem' := fun ha hb => unitri_mul ha hb
    inv_mem' := fun {A} ha => unitri_inv A ha }
  let f : U →* Multiplicative (Fin n → F) := {
    toFun := fun A => Multiplicative.ofAdd (fun i => A.val.val i.castSucc i.succ)
    map_one' := by
      change (fun i : Fin n => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i.castSucc i.succ) = (fun _ => 0)
      funext i
      exact Matrix.one_apply_ne (by intro h; have := congrArg Fin.val h; simp at this)
    map_mul' := by
      intro A B
      change (fun i : Fin n => (A.val.val * B.val.val) i.castSucc i.succ) =
        (fun i : Fin n => A.val.val i.castSucc i.succ + B.val.val i.castSucc i.succ)
      funext i
      exact first_mul A.property B.property i }
  have hf : Function.Surjective f := by
    intro v
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) F := fun i j =>
      if i = j then 1 else if h : i.val < n ∧ j.val = i.val + 1 then v.toAdd ⟨i.val, h.1⟩ else 0
    have hM : unitri M := by
      constructor
      · intro i j hij
        have hv : j.val < i.val := hij
        have hd : ¬ (i.val < n ∧ j.val = i.val + 1) := by omega
        simp [M, ne_of_gt hij, hd]
      · intro i
        simp [M]
    have hd : M.det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular (show M.IsUpperTriangular from hM.1)]
      simp [hM.2]
    refine ⟨⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hd, hM⟩, ?_⟩
    change (fun i : Fin n => M i.castSucc i.succ) = v.toAdd
    funext i
    have hne : i.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this
    simp [M, hne, i.isLt]
  refine ⟨U, fun A => Iff.rfl, f, fun A i => rfl, hf, ?_⟩
  let C : Set.Ici f.ker ≃o Subgroup (Multiplicative (Fin n → F)) := {
    toFun := fun H => H.val.map f
    invFun := fun K => ⟨K.comap f, by
      intro x hx
      have hx' : f x = 1 := hx
      change f x ∈ K
      rw [hx']
      exact K.one_mem⟩
    left_inv := fun H => Subtype.ext (Subgroup.comap_map_eq_self H.property)
    right_inv := Subgroup.map_comap_eq_self_of_surjective hf
    map_rel_iff' := by
      intro H K
      change H.val.map f ≤ K.val.map f ↔ H.val ≤ K.val
      constructor
      · intro h
        have hc := Subgroup.comap_mono (f := f) h
        simpa only [Subgroup.comap_map_eq_self H.property, Subgroup.comap_map_eq_self K.property] using hc
      · exact Subgroup.map_mono }
  let D : Subgroup (Multiplicative (Fin n → F)) ≃o Submodule (ZMod p) (Fin n → F) :=
    (AddSubgroup.toSubgroup (A := Fin n → F)).symm.trans (AddSubgroup.toZModSubmodule p)
  refine ⟨C.trans D, ?_, ?_⟩
  · intro H
    have h : (H.val.map f).comap f = H.val := Subgroup.comap_map_eq_self H.property
    rw [← h]
    infer_instance
  · intro H A
    change A ∈ H.val ↔ f A ∈ H.val.map f
    rw [← Subgroup.mem_comap, Subgroup.comap_map_eq_self H.property]
