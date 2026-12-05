import OMAStatements.S_mo_236677
import Mathlib

namespace OMA.P_mo_236677

open OMA.S_mo_236677

/-- Bit masks of 36 blocks; blocks 2k and 2k+1 are the two teams of one division of the ten
players into two teams of five. -/
def masks : List ℕ := [721, 302, 87, 936, 613, 410, 809, 214, 333, 690, 185, 838, 47, 976, 391,
  632, 307, 716, 157, 866, 789, 234, 539, 484, 587, 436, 369, 654, 457, 566, 677, 346, 899, 124,
  227, 796]

/-- The block with index `i`: the points whose bit is set in the mask. -/
def g (i : Fin 36) : Finset (Fin (2 * 5)) :=
  Finset.univ.filter fun x => (masks.getD i.val 0).testBit x.val

/-- The index of the complementary block. -/
def partner (i : Fin 36) : Fin 36 :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by have := i.isLt; split <;> omega⟩

/-- The sum of the powers of two of the points of a block. -/
def code (s : Finset (Fin (2 * 5))) : ℕ := ∑ x ∈ s, 2 ^ x.val

lemma code_g : ∀ i : Fin 36, code (g i) = masks.getD i.val 0 := by decide

lemma masks_inj : ∀ i j : Fin 36, masks.getD i.val 0 = masks.getD j.val 0 → i = j := by
  decide

lemma g_inj : Function.Injective g := by
  intro i j h
  apply masks_inj
  rw [← code_g i, ← code_g j, h]

lemma card_g : ∀ i : Fin 36, (g i).card = 5 := by decide

lemma deg_g : ∀ x : Fin (2 * 5), (Finset.univ.filter fun i => x ∈ g i).card = 18 := by
  decide

set_option maxRecDepth 10000 in
lemma pair_g : ∀ x y : Fin (2 * 5), x ≠ y →
    (Finset.univ.filter fun i => x ∈ g i ∧ y ∈ g i).card = 8 := by
  decide

lemma compl_g : ∀ i : Fin 36, ∀ x : Fin (2 * 5), x ∈ g (partner i) ↔ x ∉ g i := by
  decide

/-- The design: the image of `g`. -/
def D : Finset (Finset (Fin (2 * 5))) := Finset.univ.image g

lemma card_filter_D (P : Finset (Fin (2 * 5)) → Prop) [DecidablePred P] :
    (D.filter P).card = (Finset.univ.filter fun i => P (g i)).card := by
  unfold D
  rw [Finset.filter_image, Finset.card_image_of_injective _ g_inj]

theorem hD : IsSelfComplementaryDesign 5 D := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold D
    rw [Finset.card_image_of_injective _ g_inj]
    rfl
  · intro b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
    exact card_g i
  · intro x
    rw [card_filter_D]
    exact deg_g x
  · intro x y hxy
    rw [card_filter_D]
    exact pair_g x y hxy
  · intro b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
    refine Finset.mem_image.mpr ⟨partner i, Finset.mem_univ _, ?_⟩
    ext x
    rw [Finset.mem_compl]
    exact compl_g i x

end OMA.P_mo_236677

theorem OMA.solution : type_of% @OMA.S_mo_236677.main := ⟨_, OMA.P_mo_236677.hD⟩
