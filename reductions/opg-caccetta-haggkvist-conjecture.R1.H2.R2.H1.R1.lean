import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2

/-!
# Parity and small-order split for the inverse-nonnegative triangle case

Every vertex in the restricted matrix `M` has at least one positive out-neighbor,
because `(M * M⁻¹) i i = 1 > 0` while `M⁻¹` is entrywise nonnegative. Together
with zero diagonal and antisymmetry of positive entries, this unconditionally
produces a directed triangle whenever `Fintype.card I ≤ 3`. The remaining
`4 ≤ Fintype.card I` regime is split into even (`H1`) and odd (`H2`) matrix order.
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R1

open Finset
open scoped BigOperators Matrix

private lemma exists_pos_out {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℝ)
    (hunit : IsUnit M) (hinv : ∀ i j, 0 ≤ M⁻¹ i j) (i : I) : ∃ j, 0 < M i j := by
  by_contra! h
  have hmul : (M * M⁻¹) i i = 1 := by
    rw [Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hunit), Matrix.one_apply_eq]
  have hsum : ∑ j, M i j * M⁻¹ j i ≤ 0 :=
    sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (h j) (hinv j i)
  rw [Matrix.mul_apply] at hmul
  linarith

private lemma triangle_of_card_le_three {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    (M : Matrix I I ℝ) (hcard : Fintype.card I ≤ 3)
    (hdiag : ∀ i, M i i = 0) (hori : ∀ i j, 0 < M i j → M j i ≤ 0)
    (hout : ∀ i, ∃ j, 0 < M i j) :
    ∃ a b c, 0 < M a b ∧ 0 < M b c ∧ 0 < M c a := by
  let a : I := Classical.arbitrary I
  obtain ⟨b, hab⟩ := hout a
  have hba_ne : b ≠ a := fun h => by rw [h] at hab; linarith [hdiag a]
  obtain ⟨c, hbc⟩ := hout b
  have hcb_ne : c ≠ b := fun h => by rw [h] at hbc; linarith [hdiag b]
  have hca_ne : c ≠ a := fun h => by rw [h] at hbc; linarith [hori a b hab]
  obtain ⟨d, hcd⟩ := hout c
  have hdc_ne : d ≠ c := fun h => by rw [h] at hcd; linarith [hdiag c]
  have hdb_ne : d ≠ b := fun h => by rw [h] at hcd; linarith [hori b c hbc]
  have hda : d = a := by
    by_contra hda_ne
    have h4 : ({a, b, c, d} : Finset I).card = 4 := by
      simp [card_insert_of_notMem, hba_ne.symm, hca_ne.symm, Ne.symm hda_ne,
        hcb_ne.symm, hdb_ne.symm, hdc_ne.symm]
    have hle : ({a, b, c, d} : Finset I).card ≤ Fintype.card I := card_le_univ _
    omega
  subst hda
  exact ⟨a, b, c, hab, hbc, hcd⟩

def H1 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (M : Matrix I I ℝ),
    4 ≤ Fintype.card I → Fintype.card I % 2 = 0 →
    (∀ i, M i i = 0) → (∀ i j, i ≠ j → M i j = -1 ∨ M i j = 2) →
    (∀ i j, 0 < M i j → M j i ≤ 0) →
    IsUnit M → (∀ i j, 0 ≤ M⁻¹ i j) → (∀ i, ∃ j, 0 < M i j) →
    ∃ a b c, 0 < M a b ∧ 0 < M b c ∧ 0 < M c a

def H2 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (M : Matrix I I ℝ),
    4 ≤ Fintype.card I → Fintype.card I % 2 = 1 →
    (∀ i, M i i = 0) → (∀ i j, i ≠ j → M i j = -1 ∨ M i j = 2) →
    (∀ i j, 0 < M i j → M j i ≤ 0) →
    IsUnit M → (∀ i j, 0 ≤ M⁻¹ i j) → (∀ i, ∃ j, 0 < M i j) →
    ∃ a b c, 0 < M a b ∧ 0 < M b c ∧ 0 < M c a

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 I _ _ _ M hdiag hoff hori hunit hinv
  have hout : ∀ i, ∃ j, 0 < M i j := exists_pos_out M hunit hinv
  by_cases hcard : Fintype.card I ≤ 3
  · exact triangle_of_card_le_three M hcard hdiag hori hout
  · have hge : 4 ≤ Fintype.card I := by omega
    rcases Nat.mod_two_eq_zero_or_one (Fintype.card I) with heven | hodd
    · exact h1 I M hge heven hdiag hoff hori hunit hinv hout
    · exact h2 I M hge hodd hdiag hoff hori hunit hinv hout

end OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R1
