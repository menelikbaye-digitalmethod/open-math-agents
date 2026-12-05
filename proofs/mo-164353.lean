import OMAStatements.S_mo_164353
import Mathlib

open OMA.S_mo_164353 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_164353.main := by
  intro f a b hab hf d
  refine ⟨fun ε _ => ⟨fun ⟨p, hp, hpx⟩ =>
    ⟨p - C ε, p + C ε, by rwa [natDegree_sub_C], by rwa [natDegree_add_C],
      fun x hx => by have := abs_lt.1 (hpx x hx); simp; constructor <;> linarith,
      fun x hx => by have := abs_lt.1 (hpx x hx); simp; constructor <;> linarith⟩,
    fun ⟨l, u, hl, hu, hs, hg⟩ => ⟨C 2⁻¹ * (l + u),
      (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le hl hu),
      fun x hx => by simp; rw [abs_lt]; constructor <;> linarith [(hs x hx).1, (hs x hx).2, (hg x hx).1, (hg x hx).2]⟩⟩,
    fun l u hl hu hs => ?_⟩
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.2 hab
  obtain ⟨x1, hx1, hm1⟩ := isCompact_Icc.exists_isMinOn hne (hf.sub l.continuous.continuousOn)
  obtain ⟨x2, hx2, hm2⟩ := isCompact_Icc.exists_isMinOn hne (u.continuous.continuousOn.sub hf)
  let δ := min (f x1 - l.eval x1) (u.eval x2 - f x2) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.2 (hs x1 hx1).1) (sub_pos.2 (hs x2 hx2).2))
  refine ⟨δ, hδ, by rwa [natDegree_add_C], by rwa [natDegree_sub_C], fun y hy => ?_⟩
  simp only [eval_add, eval_sub, eval_C]
  exact ⟨by linarith [hδ, show 2 * δ ≤ f x1 - l.eval x1 by dsimp [δ]; linarith [min_le_left (f x1 - l.eval x1) (u.eval x2 - f x2)], show f x1 - l.eval x1 ≤ f y - l.eval y from isMinOn_iff.1 hm1 y hy],
    by linarith [hδ, show 2 * δ ≤ u.eval x2 - f x2 by dsimp [δ]; linarith [min_le_right (f x1 - l.eval x1) (u.eval x2 - f x2)], show u.eval x2 - f x2 ≤ u.eval y - f y from isMinOn_iff.1 hm2 y hy]⟩
