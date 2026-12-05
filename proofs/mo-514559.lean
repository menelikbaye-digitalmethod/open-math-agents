import OMAStatements.S_mo_514559

open OMA.S_mo_514559

namespace OMA.P_mo_514559

private def f (x y z : ℕ) : ℕ :=
  min (min (x + y) (x + z)) (min (y + z) ((x + y + z) / 2))

private lemma f_lt_of_isMove {x y z x' y' z' : ℕ} (h : IsMove x y z x' y' z') :
    f x' y' z' < f x y z := by
  unfold IsMove at h
  unfold f
  omega

private lemma f_symm_xy (x y z : ℕ) : f x y z = f y x z := by
  unfold f; omega

private lemma f_symm_yz (x y z : ℕ) : f x y z = f x z y := by
  unfold f; omega

private lemma isMove_symm_xy {x y z x' y' z' : ℕ} (h : IsMove x y z x' y' z') :
    IsMove y x z y' x' z' := by
  unfold IsMove at *; omega

private lemma isMove_symm_yz {x y z x' y' z' : ℕ} (h : IsMove x y z x' y' z') :
    IsMove x z y x' z' y' := by
  unfold IsMove at *; omega

private lemma exists_move_of_lt_sorted {x y z v : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hv : v < f x y z) :
    ∃ x' y' z', IsMove x y z x' y' z' ∧ f x' y' z' = v := by
  have h1 : v < x + y := by unfold f at hv; omega
  have h2 : v < (x + y + z) / 2 := by unfold f at hv; omega
  by_cases hvx : v < x
  · refine ⟨x, 0, v, ?_, ?_⟩
    · unfold IsMove; omega
    · unfold f; omega
  · by_cases hvy : v < y
    · refine ⟨x, v - x, v, ?_, ?_⟩
      · unfold IsMove; omega
      · unfold f; omega
    · by_cases hvz : v < z
      · by_cases hveq : v + 1 = x + y
        · refine ⟨x - 1, y, x + y - 1, ?_, ?_⟩
          · unfold IsMove; omega
          · unfold f; omega
        · refine ⟨v + 1 - y, y - 1, z, ?_, ?_⟩
          · unfold IsMove; omega
          · unfold f; omega
      · refine ⟨2 * v - z - (y - 1), y - 1, z, ?_, ?_⟩
        · unfold IsMove; omega
        · unfold f; omega

private lemma exists_move_of_lt {x y z v : ℕ} (hv : v < f x y z) :
    ∃ x' y' z', IsMove x y z x' y' z' ∧ f x' y' z' = v := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact exists_move_of_lt_sorted hxy hyz hv
    · rcases le_total x z with hxz | hzx
      · obtain ⟨a, b, c, hm, hf⟩ := exists_move_of_lt_sorted hxz hzy (by rw [f_symm_yz]; exact hv)
        exact ⟨a, c, b, isMove_symm_yz hm, by rw [f_symm_yz]; exact hf⟩
      · obtain ⟨a, b, c, hm, hf⟩ := exists_move_of_lt_sorted hzx hxy
          (by rw [f_symm_xy, f_symm_yz]; exact hv)
        exact ⟨b, c, a, isMove_symm_yz (isMove_symm_xy hm), by rw [f_symm_yz, f_symm_xy]; exact hf⟩
  · rcases le_total x z with hxz | hzx
    · obtain ⟨a, b, c, hm, hf⟩ := exists_move_of_lt_sorted hyx hxz (by rw [f_symm_xy]; exact hv)
      exact ⟨b, a, c, isMove_symm_xy hm, by rw [f_symm_xy]; exact hf⟩
    · rcases le_total y z with hyz | hzy
      · obtain ⟨a, b, c, hm, hf⟩ := exists_move_of_lt_sorted hyz hzx
          (by rw [f_symm_yz, f_symm_xy]; exact hv)
        exact ⟨c, a, b, isMove_symm_xy (isMove_symm_yz hm), by rw [f_symm_xy, f_symm_yz]; exact hf⟩
      · obtain ⟨a, b, c, hm, hf⟩ := exists_move_of_lt_sorted hzy hyx
          (by rw [f_symm_xy, f_symm_yz, f_symm_xy]; exact hv)
        exact ⟨c, b, a, isMove_symm_xy (isMove_symm_yz (isMove_symm_xy hm)),
          by rw [f_symm_xy, f_symm_yz, f_symm_xy]; exact hf⟩

private lemma isNimberFunction_f : IsNimberFunction f := by
  intro x y z
  refine ⟨fun x' y' z' hm => Nat.ne_of_lt (f_lt_of_isMove hm), fun v hv => exists_move_of_lt hv⟩

private lemma isMove_sum_lt {x y z x' y' z' : ℕ} (h : IsMove x y z x' y' z') :
    x' + y' + z' < x + y + z := by
  unfold IsMove at h; omega

private lemma eq_of_isNimberFunction {g h : ℕ → ℕ → ℕ → ℕ}
    (hg : IsNimberFunction g) (hh : IsNimberFunction h) : ∀ x y z, g x y z = h x y z := by
  suffices key : ∀ s x y z, x + y + z = s → g x y z = h x y z from
    fun x y z => key (x + y + z) x y z rfl
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro x y z hs
    rcases lt_trichotomy (g x y z) (h x y z) with hlt | heq | hgt
    · obtain ⟨x', y', z', hm, hval⟩ := (hh x y z).2 (g x y z) hlt
      have hih : g x' y' z' = h x' y' z' := ih _ (by have := isMove_sum_lt hm; omega) x' y' z' rfl
      exact absurd (hih.trans hval) ((hg x y z).1 x' y' z' hm)
    · exact heq
    · obtain ⟨x', y', z', hm, hval⟩ := (hg x y z).2 (h x y z) hgt
      have hih : g x' y' z' = h x' y' z' := ih _ (by have := isMove_sum_lt hm; omega) x' y' z' rfl
      exact absurd (hih.symm.trans hval) ((hh x y z).1 x' y' z' hm)

end OMA.P_mo_514559

theorem OMA.solution : type_of% @OMA.S_mo_514559.main := by
  intro g
  constructor
  · intro hg
    exact OMA.P_mo_514559.eq_of_isNimberFunction hg OMA.P_mo_514559.isNimberFunction_f
  · intro hgf
    have hfun : g = OMA.P_mo_514559.f := by
      funext x y z
      exact hgf x y z
    rw [hfun]
    exact OMA.P_mo_514559.isNimberFunction_f
