import OMAStatements.S_mo_297733
import Mathlib

open OMA.S_mo_297733

set_option maxRecDepth 20000 in
theorem OMA.solution : type_of% @OMA.S_mo_297733.main := by
  intro n
  constructor
  · intro h
    induction h with
    | base => decide
    | step T hne h hp ih =>
      have all : ∀ U ∈ ({1, 2, 3, 7, 43} : Finset ℕ).powerset, ∏ x ∈ U, x + 1 ∈
          ({2, 3, 4, 8, 44, 7, 15, 87, 22, 130, 302, 43, 259, 603, 904, 1807} : Finset ℕ) := by
        decide
      have hm := all T (Finset.mem_powerset.2 ih)
      generalize ∏ x ∈ T, x + 1 = m at hm hp ⊢
      fin_cases hm <;> first | decide | (norm_num at hp)
  · intro hn
    have key : ∀ (T : Finset ℕ) (m : ℕ), T.Nonempty → (∀ x ∈ T, Reach x) →
        ∏ x ∈ T, x + 1 = m → m.Prime → Reach m := by
      intro T m a b e p
      subst e
      exact Reach.step T a b p
    have h1 : Reach 1 := Reach.base
    have h2 : Reach 2 := key {1} 2 (by simp) (by simp [h1]) rfl (by norm_num)
    have h3 : Reach 3 := key {2} 3 (by simp) (by simp [h2]) rfl (by norm_num)
    have h7 : Reach 7 := key {2, 3} 7 (by simp) (by simp [h2, h3]) rfl (by norm_num)
    have h43 : Reach 43 := key {2, 3, 7} 43 (by simp) (by simp [h2, h3, h7]) rfl (by norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> assumption
