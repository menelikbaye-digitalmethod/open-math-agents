import OMAStatements.S_mo_440759
import Mathlib

open TrivSqZeroExt

def OMA.fpart : DualNumber (ZMod 3) →ₗ[ZMod 3] DualNumber (ZMod 3) where
  toFun x := TrivSqZeroExt.inl x.snd
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

def OMA.W : Submodule (DualNumber (ZMod 3)) (DualNumber (ZMod 3) →ₗ[ZMod 3] DualNumber (ZMod 3)) where
  carrier := {h | (h DualNumber.eps).fst = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    simp [ha, hb]
  zero_mem' := by simp
  smul_mem' := by
    intro c h hh
    simp only [Set.mem_setOf_eq] at *
    simp [hh]

theorem OMA.hs_fst (k : ℕ) (D : ℕ → (DualNumber (ZMod 3) →ₗ[ZMod 3] DualNumber (ZMod 3)))
    (h0 : D 0 = (AlgHom.id (ZMod 3) (DualNumber (ZMod 3))).toLinearMap)
    (hL : ∀ i ≤ k, ∀ a b : DualNumber (ZMod 3),
      D i (a*b) = ∑ j ∈ Finset.range (i+1), D j a * D (i-j) b) :
    ∀ i ≤ k, (D i DualNumber.eps).fst = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases i with _ | m
    · rw [h0]; simp
    · have hL' := hL (m+1) hi DualNumber.eps DualNumber.eps
      rw [DualNumber.eps_mul_eps, map_zero] at hL'
      rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hL'
      have hmid : ∀ j ∈ Finset.range m,
          (D (j+1) DualNumber.eps * D (m + 1 - (j+1)) DualNumber.eps).snd = 0 := by
        intro j hj
        rw [Finset.mem_range] at hj
        have e1 := ih (j+1) (by omega) (by omega)
        have e2 := ih (m - j) (by omega) (by omega)
        have hmj : m + 1 - (j+1) = m - j := by omega
        rw [hmj]
        simp [snd_mul, e1, e2]
      have h3 := congrArg TrivSqZeroExt.snd hL'
      rw [snd_add, snd_add, snd_sum, Finset.sum_eq_zero hmid] at h3
      simp [h0, snd_mul] at h3
      have key : ∀ x : ZMod 3, x + x = 0 → x = 0 := by decide
      exact key _ (by linear_combination -h3)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_440759.main) := by
  intro h
  have hord : OMA.S_mo_440759.orderAtMost (AlgHom.id (ZMod 3) (DualNumber (ZMod 3))) 2 OMA.fpart := by
    simp only [OMA.S_mo_440759.orderAtMost]
    intro a1 a2 a b
    ext <;> simp [OMA.fpart, fst_mul, snd_mul] <;> ring
  have hmem := (h (ZMod 3) (DualNumber (ZMod 3)) (DualNumber (ZMod 3))
    (by rw [ZMod.ringChar_zmod_n]; norm_num)
    (AlgHom.id (ZMod 3) (DualNumber (ZMod 3))) 2 OMA.fpart).mp hord
  have h2 : OMA.fpart ∈ OMA.W := (Submodule.span_le.mpr (by
      rintro hh ⟨k, hk, D, h0, hD, hL⟩
      show (hh DualNumber.eps).fst = 0
      rw [← hD]
      exact OMA.hs_fst k D h0 hL k le_rfl)) hmem
  have h3 : (OMA.fpart DualNumber.eps).fst = 0 := h2
  simp [OMA.fpart] at h3
