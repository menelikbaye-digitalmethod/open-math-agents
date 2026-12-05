import OMAStatements.S_mo_362692
import Mathlib

namespace OMA.P_mo_362692

open Finset

/-- chain bound: on the sublattice, g grows by at most the number of added elements -/
lemma chain_bound {E : Type*} [DecidableEq E] (M : Set (Finset E)) (g : Finset E → ℕ)
    (hc : ∀ a ∈ M, ∀ b ∈ M, a ⊂ b → (¬ ∃ c ∈ M, a ⊂ c ∧ c ⊂ b) → (g b = g a ∨ g b = g a + 1)) :
    ∀ n : ℕ, ∀ c ∈ M, ∀ a ∈ M, c ⊆ a → (a \ c).card ≤ n → g a ≤ g c + (a \ c).card := by
  intro n
  induction n with
  | zero =>
    intro c _ a _ hca hn
    have h0 : a \ c = ∅ := card_eq_zero.mp (Nat.le_zero.mp hn)
    have hac : a ⊆ c := sdiff_eq_empty_iff_subset.mp h0
    have : a = c := subset_antisymm hac hca
    subst this
    simp
  | succ n ih =>
    intro c hc' a ha hca hn
    by_cases hEq : c = a
    · subst hEq; simp
    have hss : c ⊂ a := lt_of_le_of_ne hca hEq
    have hpos : 1 ≤ (a \ c).card := by
      rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, sdiff_eq_empty_iff_subset]
      exact hss.2
    by_cases hex : ∃ d ∈ M, c ⊂ d ∧ d ⊂ a
    · obtain ⟨d, hd, hcd, hda⟩ := hex
      have hsum : (a \ d).card + (d \ c).card = (a \ c).card := by
        rw [card_sdiff_of_subset hda.1, card_sdiff_of_subset hcd.1, card_sdiff_of_subset hca]
        have h1 := card_le_card hda.1
        have h2 := card_le_card hcd.1
        omega
      have p1 : 1 ≤ (a \ d).card := by
        rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, sdiff_eq_empty_iff_subset]
        exact hda.2
      have p2 : 1 ≤ (d \ c).card := by
        rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, sdiff_eq_empty_iff_subset]
        exact hcd.2
      have i1 := ih d hd a ha hda.1 (by omega)
      have i2 := ih c hc' d hd hcd.1 (by omega)
      omega
    · rcases hc c hc' a ha hss hex with h | h <;> omega

lemma card_ineq {E : Type*} [DecidableEq E] (a b m1 m2 : Finset E) :
    ((a ∩ b) \ (m1 ∩ m2)).card + ((a ∪ b) \ (m1 ∪ m2)).card ≤ (a \ m1).card + (b \ m2).card := by
  rw [← card_union_add_card_inter, ← card_union_add_card_inter (a \ m1)]
  have h1 : ((a ∩ b) \ (m1 ∩ m2)) ∪ ((a ∪ b) \ (m1 ∪ m2)) ⊆ (a \ m1) ∪ (b \ m2) := by
    intro x
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  have h2 : ((a ∩ b) \ (m1 ∩ m2)) ∩ ((a ∪ b) \ (m1 ∪ m2)) ⊆ (a \ m1) ∩ (b \ m2) := by
    intro x
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  exact Nat.add_le_add (card_le_card h1) (card_le_card h2)

end OMA.P_mo_362692

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_362692.main := by
  intro E _ _ M g h0 _ hlat hsub hmono hcov
  let V : Finset E → Set ℕ := fun a => {n | ∃ m ∈ M, n = g m + (a \ m).card}
  have hne : ∀ a, (V a).Nonempty := fun a => ⟨_, ∅, h0, rfl⟩
  have hmem : ∀ a, ∃ m ∈ M, sInf (V a) = g m + (a \ m).card := fun a => Nat.sInf_mem (hne a)
  have hle : ∀ a, ∀ m ∈ M, sInf (V a) ≤ g m + (a \ m).card :=
    fun a m hm => Nat.sInf_le ⟨m, hm, rfl⟩
  have hmonof : ∀ a b : Finset E, a ⊆ b → sInf (V a) ≤ sInf (V b) := by
    intro a b hab
    obtain ⟨m, hm, e⟩ := hmem b
    have := hle a m hm
    have := card_le_card (sdiff_subset_sdiff hab (subset_refl m))
    omega
  refine ⟨fun a => sInf (V a), ?_, ?_, hmonof, ?_⟩
  · intro a ha
    apply le_antisymm
    · have := hle a a ha
      simpa using this
    · obtain ⟨m, hm, e⟩ := hmem a
      show g a ≤ sInf (V a)
      rw [e]
      have hi := (hlat a ha m hm).1
      have hb := OMA.P_mo_362692.chain_bound M g hcov _ (a ∩ m) hi a ha inter_subset_left le_rfl
      have hg := hmono (a ∩ m) hi m hm inter_subset_right
      have hs : a \ (a ∩ m) = a \ m := by
        ext x; simp only [mem_sdiff, mem_inter]; tauto
      rw [hs] at hb
      omega
  · intro a b
    obtain ⟨m1, hm1, e1⟩ := hmem a
    obtain ⟨m2, hm2, e2⟩ := hmem b
    have hl := hlat m1 hm1 m2 hm2
    have i1 := hle (a ∩ b) (m1 ∩ m2) hl.1
    have i2 := hle (a ∪ b) (m1 ∪ m2) hl.2
    have i3 := hsub m1 hm1 m2 hm2
    have i4 := OMA.P_mo_362692.card_ineq a b m1 m2
    show sInf (V (a ∩ b)) + sInf (V (a ∪ b)) ≤ sInf (V a) + sInf (V b)
    omega
  · intro a b hab hno
    have h1 := hmonof a b hab.1
    obtain ⟨x, hxb, hxa⟩ := exists_of_ssubset hab
    have hins : insert x a = b := by
      by_contra hneq
      apply hno
      refine ⟨insert x a, ssubset_insert hxa, lt_of_le_of_ne ?_ hneq⟩
      exact insert_subset hxb hab.1
    obtain ⟨m, hm, e⟩ := hmem a
    have h2 := hle b m hm
    have h3 : (b \ m).card ≤ (a \ m).card + 1 := by
      rw [← hins]
      calc ((insert x a) \ m).card ≤ (insert x (a \ m)).card := by
            apply card_le_card
            intro y
            simp only [mem_sdiff, mem_insert]
            tauto
        _ ≤ (a \ m).card + 1 := card_insert_le _ _
    show sInf (V b) = sInf (V a) ∨ sInf (V b) = sInf (V a) + 1
    omega
