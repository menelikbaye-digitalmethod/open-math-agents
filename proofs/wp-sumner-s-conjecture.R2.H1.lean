import OMAReductions.R_wp_sumner_s_conjecture_R2
import Mathlib

open OMA.S_wp_sumner_s_conjecture

/-! Outdegrees and indegrees sum to `m - 1` at every vertex (`m = 2n - 2`) and have equal totals,
so the outdegrees sum to `m (m - 1) / 2`. If all were below `n - 1` the total would be at most
`m (n - 2) < m (m - 1) / 2`. Map the centre to a vertex `v` of outdegree `≥ n - 1` and the
`n - 1` leaves injectively into its out-neighbourhood. -/

theorem OMA.solution : OMA.R_wp_sumner_s_conjecture_R2.H1 := by
  intro n hn T hT O hO hstar
  classical
  obtain ⟨c, hc⟩ := hstar
  obtain ⟨hirr, htot, hasym⟩ := hT
  have hdeg : ∀ v : Fin (2 * n - 2), (Finset.univ.filter (fun w => T v w)).card +
      (Finset.univ.filter (fun w => T w v)).card = 2 * n - 2 - 1 := by
    intro v
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ w : Fin (2 * n - 2),
        ((if T v w then 1 else 0) + (if T w v then 1 else 0) : ℕ) = if w = v then 0 else 1 := by
      intro w
      by_cases hw : w = v
      · subst hw
        simp [hirr]
      · rcases htot v w (Ne.symm hw) with h | h
        · simp [h, hasym _ _ h, hw]
        · simp [h, hasym _ _ h, hw]
    rw [Finset.sum_congr rfl (fun w _ => h1 w)]
    simp [Finset.sum_ite, Finset.filter_ne']
  have hswap : ∑ v, (Finset.univ.filter (fun w => T v w)).card =
      ∑ v, (Finset.univ.filter (fun w => T w v)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have htotal : 2 * ∑ v, (Finset.univ.filter (fun w => T v w)).card =
      (2 * n - 2) * (2 * n - 2 - 1) := by
    have := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (2 * n - 2)))) rfl
      (fun v _ => hdeg v)
    rw [Finset.sum_add_distrib, ← hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at this
    omega
  obtain ⟨v, hv⟩ : ∃ v : Fin (2 * n - 2), n - 1 ≤ (Finset.univ.filter (fun w => T v w)).card := by
    by_contra hno
    push_neg at hno
    have hle : ∑ v, (Finset.univ.filter (fun w => T v w)).card ≤
        ∑ _v : Fin (2 * n - 2), (n - 2) :=
      Finset.sum_le_sum (fun v _ => by have := hno v; omega)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    have hm : 0 < 2 * n - 2 := by omega
    have h3 : (2 * n - 2) * (2 * n - 2 - 1) ≤ (2 * n - 2) * (2 * (n - 2)) := by
      rw [← htotal]
      nlinarith [hle]
    have := Nat.le_of_mul_le_mul_left h3 hm
    omega
  have hmem : ∀ z : {x : Fin n // x ≠ c}, ∀ e : {x : Fin n // x ≠ c} ↪
      (Finset.univ.filter (fun w => T v w)), T v (e z) := by
    intro z e
    have := (e z).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hc1 : Fintype.card {x : Fin n // x ≠ c} = n - 1 := by
    simp [Fintype.card_subtype, Finset.filter_ne']
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := {x : Fin n // x ≠ c}) (β := (Finset.univ.filter (fun w => T v w)))
    (by rw [hc1, Fintype.card_coe]; exact hv)
  refine ⟨fun x => if h : x = c then v else (e ⟨x, h⟩ : Fin (2 * n - 2)), ?_, ?_⟩
  · intro x y hxy
    dsimp only at hxy
    by_cases hx : x = c <;> by_cases hy : y = c
    · rw [hx, hy]
    · rw [dif_pos hx, dif_neg hy] at hxy
      have := hmem ⟨y, hy⟩ e
      rw [← hxy] at this
      exact absurd this (hirr v)
    · rw [dif_neg hx, dif_pos hy] at hxy
      have := hmem ⟨x, hx⟩ e
      rw [hxy] at this
      exact absurd this (hirr v)
    · rw [dif_neg hx, dif_neg hy] at hxy
      have := e.injective (Subtype.ext hxy)
      exact congrArg Subtype.val this
  · intro x y hxy
    have hxc := hc x y hxy
    have hyc : y ≠ c := by
      intro hyc'
      rw [hxc, hyc'] at hxy
      exact hO.1 _ hxy
    show T (if h : x = c then v else _) (if h : y = c then v else _)
    rw [dif_pos hxc, dif_neg hyc]
    exact hmem ⟨y, hyc⟩ e
