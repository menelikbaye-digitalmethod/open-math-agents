import FormalConjectures.Paper.StrongSensitivityConjecture

/-! Work in dimension 4*m, where the two accepting weights are integral.
The original proof is credited to @niclorusso.
Acceptance-layer normalization shortened by @science-prince. -/

open Finset StrongSensitivityConjecture

abbrev ac (m w : ℕ) : Prop := w = 2 * m ∨ w = 2 * m + 1

lemma wf {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    #{j | flip x {i} j} = if x i then #{j | x j} - 1 else #{j | x j} + 1 := by
  have h : ({j | flip x {i} j} : Finset (Fin n)) =
      if x i then ({j | x j} : Finset (Fin n)).erase i else insert i ({j | x j} : Finset (Fin n)) := by
    split <;> ext j <;> by_cases hj : j = i <;> simp_all [StrongSensitivityConjecture.flip]
  rw [h]
  split <;> simp_all [card_erase_of_mem, card_insert_of_notMem]

lemma ni (m : ℕ) (x : Fin (4 * m) → Bool) :
    nisanExample (4 * m) x = true ↔ ac m #{j | x j} := by
  dsimp only [ac]
  simp [nisanExample, show (4 * m : ℚ) / 2 = 2 * m by ring]
  norm_cast

lemma sf (m : ℕ) (x : Fin (4 * m) → Bool) :
    let w := #{j | x j}
    sensitivityAt (nisanExample (4 * m)) x =
      (if (ac m (w - 1) ↔ ac m w) then 0 else w) +
      (if (ac m (w + 1) ↔ ac m w) then 0 else 4 * m - w) := by
  dsimp only
  have k (i : Fin (4 * m)) :
      nisanExample (4 * m) (flip x {i}) ≠ nisanExample (4 * m) x ↔
      (x i = true ∧ ¬(ac m (#{j | x j} - 1) ↔ ac m #{j | x j})) ∨
      (x i = false ∧ ¬(ac m (#{j | x j} + 1) ↔ ac m #{j | x j})) := by
    rw [Ne, Bool.eq_iff_iff, ni, ni, wf]
    cases x i <;> simp
  have hs := card_filter_add_card_filter_not (s := univ) fun j => x j = true
  simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at hs
  unfold sensitivityAt
  simp_rw [k]
  by_cases hA : (ac m (#{j | x j} - 1) ↔ ac m #{j | x j}) <;>
    by_cases hC : (ac m (#{j | x j} + 1) ↔ ac m #{j | x j}) <;>
    simp [hA, hC] <;> omega

theorem OMA.solution : type_of% @StrongSensitivityConjecture.nisanExample_sensitivity := by
  intro n hn hp
  obtain ⟨m, rfl⟩ := hn
  have hd : 4 * m / 2 + 2 = 2 * m + 2 := by omega
  rw [hd]
  apply le_antisymm
  · apply Finset.sup_le
    intro x _
    rw [sf]
    have hw : #{j | x j} ≤ 4 * m := by
      simpa using card_filter_le (univ : Finset (Fin (4 * m))) (fun j => x j = true)
    generalize #{j | x j} = w at hw ⊢
    by_cases hA : (ac m (w - 1) ↔ ac m w) <;>
      by_cases hC : (ac m (w + 1) ↔ ac m w) <;>
      simp only [hA, hC, if_true, if_false] <;>
      simp only [ac] at hA hC <;> omega
  · obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (4 * m))))
      (n := 2 * m + 2) (by simp; omega)
    let x (i : Fin (4 * m)) := decide (i ∈ S)
    have hx : #{j | x j} = 2 * m + 2 := by simp [x, hS]
    calc 2 * m + 2 = sensitivityAt (nisanExample (4 * m)) x := by
          rw [sf]
          rw [hx, if_neg (by unfold ac; omega), if_pos (by unfold ac; omega), add_zero]
      _ ≤ _ := Finset.le_sup (mem_univ x)
