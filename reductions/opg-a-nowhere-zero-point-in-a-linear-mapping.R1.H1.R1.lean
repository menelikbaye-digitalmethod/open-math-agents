import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1
import Mathlib

namespace JaegerSmallDimension

open Finset

theorem nowhere_zero_of_small_dimension {F : Type} [Field F] [Fintype F]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (hdet : A.det ≠ 0)
    (hsize : n < Fintype.card F - 1) :
    ∃ x y : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y := by
  classical
  cases n with
  | zero =>
    let v : Fin 0 → F := fun j => Fin.elim0 j
    exact ⟨v, A.mulVec v, fun i => Fin.elim0 i, fun i => Fin.elim0 i, rfl⟩
  | succ r =>
    let U := {z : F // z ≠ 0}
    let X := Fin (r + 1) → U
    let c := Fintype.card U
    have hc : c = Fintype.card F - 1 := by
      dsimp [c, U]
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hrc : r + 1 < c := hc.symm ▸ hsize
    let bad (i : Fin (r + 1)) : Finset X :=
      univ.filter fun x => A.mulVec (fun k => (x k).val) i = 0
    have card_bad (i : Fin (r + 1)) : (bad i).card ≤ c ^ r := by
      obtain ⟨j, hj⟩ : ∃ j, A i j ≠ 0 := by
        by_contra! hz
        exact hdet (Matrix.det_eq_zero_of_row_eq_zero i hz)
      let J := {k : Fin (r + 1) // k ≠ j}
      let project (x : X) : J → U := fun k => x k.val
      have hinj : Set.InjOn project ↑(bad i) := by
        intro x hx y hy heq
        have hx0 := (mem_filter.mp (show x ∈ bad i from hx)).2
        have hy0 := (mem_filter.mp (show y ∈ bad i from hy)).2
        funext k
        by_cases hk : k = j
        · subst k
          change (∑ k, A i k * (x k).val) = 0 at hx0
          change (∑ k, A i k * (y k).val) = 0 at hy0
          rw [← sum_erase_add _ _ (mem_univ j)] at hx0 hy0
          have hsum :
              (∑ k ∈ (univ.erase j), A i k * (x k).val) =
                ∑ k ∈ (univ.erase j), A i k * (y k).val := by
            apply sum_congr rfl
            intro k hkj
            have hxy : x k = y k := congrFun heq ⟨k, (mem_erase.mp hkj).1⟩
            rw [hxy]
          rw [hsum] at hx0
          exact Subtype.ext (mul_left_cancel₀ hj (add_left_cancel (hx0.trans hy0.symm)))
        · exact congrFun heq ⟨k, hk⟩
      have hJ : Fintype.card J = r := by
        dsimp [J]
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
        omega
      calc
        (bad i).card ≤ (univ : Finset (J → U)).card :=
          card_le_card_of_injOn project (fun _ _ => mem_univ _) hinj
        _ = c ^ r := by rw [card_univ, Fintype.card_fun, hJ]
    let covered : Finset X := univ.biUnion bad
    have hcovered : covered.card ≤ (r + 1) * c ^ r := by
      calc
        covered.card ≤ ∑ i, (bad i).card := card_biUnion_le
        _ ≤ ∑ _ : Fin (r + 1), c ^ r := sum_le_sum fun i _ => card_bad i
        _ = _ := by simp
    have htotal : Fintype.card X = c ^ (r + 1) := by
      dsimp [X]
      rw [Fintype.card_fun, Fintype.card_fin]
    have hlt : covered.card < (univ : Finset X).card := by
      rw [card_univ, htotal, pow_succ, mul_comm (c ^ r)]
      exact hcovered.trans_lt (Nat.mul_lt_mul_of_pos_right hrc (pow_pos (by omega) _))
    have hmiss : ∃ x : X, x ∉ covered := by
      by_contra! hall
      have he : covered = univ := by ext x; simp [hall]
      rw [he] at hlt
      exact (lt_irrefl _) hlt
    obtain ⟨x, hx⟩ := hmiss
    let v : Fin (r + 1) → F := fun i => (x i).val
    refine ⟨v, A.mulVec v, fun i => (x i).property, ?_, rfl⟩
    intro i hi
    exact hx (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)

end JaegerSmallDimension


/-!
The large-order statement is the theorem of János Nagy and Péter Pál Pach.
The remaining cases have prime field order at most 61 or exactly 79.
The elementary dimension bound is incorporated in the reduction.
Source: https://doi.org/10.4171/JEMS/1640
-/

namespace OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1

/-- The range of the Nagy–Pach theorem over prime fields. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], 61 < p → p ≠ 79 →
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod p)), IsUnit A.det →
      ∃ x y : Fin n → ZMod p, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

/-- The remaining prime orders and dimensions outside the elementary counting bound. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], 4 ≤ p → (p ≤ 61 ∨ p = 79) →
    ∀ (n : ℕ), p - 1 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) (ZMod p)), IsUnit A.det →
      ∃ x y : Fin n → ZMod p, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

theorem main : H1 → H2 → OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1.H1 := by
  intro large small F _ _ hcard hp n A hA
  by_cases hdim : n < Fintype.card F - 1
  · exact JaegerSmallDimension.nowhere_zero_of_small_dimension A hA.ne_zero hdim
  let p := Fintype.card F
  let : Fact p.Prime := ⟨hp⟩
  let e : ZMod p ≃+* F := ZMod.ringEquivOfPrime F hp rfl
  let B : Matrix (Fin n) (Fin n) (ZMod p) := A.map e.symm
  have hB : IsUnit B.det := by
    change IsUnit ((e.symm.mapMatrix A).det)
    rw [← RingEquiv.map_det]
    exact hA.map e.symm.toRingHom
  have hsol : ∃ x y : Fin n → ZMod p,
      (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ B.mulVec x = y := by
    by_cases hl : 61 < p ∧ p ≠ 79
    · exact large p hl.1 hl.2 n B hB
    · have hsmall : p ≤ 61 ∨ p = 79 := by omega
      exact small p hcard hsmall n (Nat.le_of_not_gt hdim) B hB
  obtain ⟨x, y, hx, hy, hxy⟩ := hsol
  have hmap : B.map e = A := by
    ext i j
    simp [B]
  refine ⟨fun i => e (x i), fun i => e (y i), ?_, ?_, ?_⟩
  · intro i hi
    exact hx i (e.injective (hi.trans e.map_zero.symm))
  · intro i hi
    exact hy i (e.injective (hi.trans e.map_zero.symm))
  · funext i
    have hi := e.toRingHom.map_mulVec B x i
    change e (B.mulVec x i) = (B.map e).mulVec (fun j => e (x j)) i at hi
    rw [hxy, hmap] at hi
    exact hi.symm


end OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1
