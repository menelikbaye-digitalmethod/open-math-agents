import OMAStatements.S_mo_309589
import Mathlib

open OMA.S_mo_309589

theorem OMA.solution : type_of% @OMA.S_mo_309589.main := by
  intro W B I L _ _ _ _ _ _ wt a e f ε φ p he hf hp hw inv hu hd ha hs orbit gen
  constructor
  · intro b
    have localEq (x : B) (i : I) : (e i x = none ∨ f i x = none) ↔ (ε i x : ℤ) + φ i x = |p i x| := by
      rw [he, hf, hp, abs_eq_max_neg]
      omega
    simp_rw [localEq]
  · intro h prim w i
    obtain ⟨g, hg⟩ := gen h prim
    obtain eq | ⟨u, _, j, hj⟩ := (hg h .refl).cases_tail
    · subst g
      have bound (y : B) (path : Path f h y) : wt y ≤ wt h := by
        have reach := hg y path
        clear path
        induction reach with
        | refl => exact le_rfl
        | tail _ step ih =>
          obtain ⟨k, hk⟩ := step
          rw [hd _ _ _ hk]
          exact (sub_le_self _ (ha k).le).trans ih
      rcases hs w⁻¹ i with pos | neg
      · left
        cases H : e i (w • h) with
        | none => rfl
        | some c =>
          have path : Path f h c := (orbit w h).tail (Or.inr ⟨i, (inv _ _ _).mp H⟩)
          have t := bound _ (path.trans (orbit w⁻¹ c))
          rw [hw, hu _ _ _ H, smul_add, hw, inv_smul_smul] at t
          exact False.elim ((not_lt_of_ge t) (lt_add_of_pos_right _ pos))
      · right
        cases H : f i (w • h) with
        | none => rfl
        | some c =>
          have path : Path f h c := (orbit w h).tail (Or.inl ⟨i, H⟩)
          have t := bound _ (path.trans (orbit w⁻¹ c))
          rw [hw, hd _ _ _ H, smul_sub, hw, inv_smul_smul] at t
          have hh : wt h < wt h - w⁻¹ • a i :=
            lt_sub_iff_add_lt.mpr (by simpa [add_comm] using add_lt_add_left neg (wt h))
          exact False.elim ((not_lt_of_ge t) hh)
    · have bad := (inv j h u).mpr hj
      rw [prim] at bad
      contradiction
