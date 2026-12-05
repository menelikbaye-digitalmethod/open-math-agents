import OMAStatements.S_mo_70739
import Mathlib
open OMA.S_mo_70739
private theorem onwalk {α : Type*} {G : SimpleGraph α} (p : α → Plane)
    (h : ∀ a b x, G.Adj a b → p x ∈ segment ℝ (p a) (p b) → x = a ∨ x = b)
    {a b : α} (w : G.Walk a b) (x : α) (hx : p x ∈ support p w.support) : x ∈ w.support := by
  induction w with
  | nil => simpa [support] using hx
  | @cons a b d hab w ih =>
    cases w with
    | nil => simpa [support, SimpleGraph.Walk.support] using h a b x hab (by simpa [support, SimpleGraph.Walk.support] using hx)
    | cons hbc v =>
      simp [support, SimpleGraph.Walk.support, List.zip] at hx
      rcases hx with hx | hx
      · rcases h _ _ _ hab hx with rfl | rfl <;> simp [SimpleGraph.Walk.support]
      · exact List.mem_cons_of_mem _ (ih (by simpa [support, SimpleGraph.Walk.support, List.zip] using hx))

theorem OMA.solution : type_of% @OMA.S_mo_70739.main := by
  classical
  intro α _ _ G p _ h _ c hc iso K hl hr
  let S := K.walk.support.tail.toFinset
  have hs : S.card ≤ K.walk.length := by
    calc S.card ≤ K.walk.support.tail.length := List.toFinset_card_le _
         _ = _ := by simp
  let A := Finset.univ.filter (fun x => p x ∈ K.left)
  let B := Finset.univ.filter (fun x => p x ∈ K.right)
  have sub : Finset.univ ⊆ (A ∪ B) ∪ S := by
    intro x _
    by_cases ha : p x ∈ K.left
    · simp [A, ha]
    by_cases hb : p x ∈ K.right
    · simp [B, hb]
    have hx : p x ∈ support p K.walk.support := by
      by_contra hn
      have : p x ∈ K.left ∪ K.right := K.cover.symm ▸ hn
      exact this.elim ha hb
    have hm := onwalk p h K.walk x hx
    have ht : x ∈ K.walk.support.tail := by
      cases hw : K.walk with
      | nil => have := K.cycle; simp [hw] at this
      | cons had v =>
        simp [hw, SimpleGraph.Walk.support] at hm ⊢
        rcases hm with rfl | hm
        · exact v.end_mem_support
        · exact hm
    simp [S, ht]
  have h1 := Finset.card_le_card sub
  have h2 := Finset.card_union_le (A ∪ B) S
  have h3 := Finset.card_union_le A B
  change 3 * A.card ≤ _ at hl
  change 3 * B.card ≤ _ at hr
  simp only [Finset.card_univ] at h1
  have hh := iso K
  change c * min (A.card : ℝ) (B.card : ℝ) ≤ _ at hh
  have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨K.base⟩
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ Fintype.card α by positivity)
  by_cases hbig : Fintype.card α ≤ 6 * K.walk.length
  · have ht : (1:ℝ) ≤ Fintype.card α := by exact_mod_cast hn
    have hl' : (Fintype.card α : ℝ) ≤ 6 * K.walk.length := by exact_mod_cast hbig
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
    nlinarith [Real.sqrt_nonneg (Fintype.card α), sq_nonneg (Real.sqrt (Fintype.card α) - 1), mul_self_le_mul_self (by positivity : (0:ℝ) ≤ 1) ht]
  · have ha : Fintype.card α ≤ 6 * A.card := by omega
    have hb : Fintype.card α ≤ 6 * B.card := by omega
    have ht : (Fintype.card α : ℝ) / 6 ≤ min (A.card : ℝ) (B.card : ℝ) := by
      apply le_min <;> apply (div_le_iff₀ (by norm_num : (0:ℝ)<6)).mpr <;> first | exact_mod_cast (by omega : Fintype.card α ≤ A.card * 6) | exact_mod_cast (by omega : Fintype.card α ≤ B.card * 6)
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_left ht hc.le]
