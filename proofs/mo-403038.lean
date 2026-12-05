import OMAStatements.S_mo_403038
import Mathlib

-- Problem: mo-403038, is there a member of the family
--   x^2 + (x^2 + 1)(a x^8 + b x^6 + c x^5 + d x^4 + e x^3 + f x^2 + g),  a < 0 < g,
-- with ten distinct real roots?
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- Yes: a = -1/25000, b = 1/64, c = e = -4/25, d = 1/2, f = -65/64, g = 1/25000.
-- (Found from ten roots u_j, -1/u_j with u_j = cot(t_j / 2), sum t_j = 3 pi / 2 and
-- sum cot t_j = 0, then rounded; only the sign pattern below is used.)
-- The polynomial F has alternating signs at -100, -1, -3/10, -1/5, -1/10, 0, 1, 33/10, 5, 10,
-- 100, so the intermediate value theorem gives ten roots in ten disjoint intervals. Since F has
-- degree at most 10 and is not zero, these are all its roots.

namespace l

open Polynomial

noncomputable def F (x : ℝ) : ℝ :=
  x ^ 2 + (x ^ 2 + 1) * ((-1 / 25000) * x ^ 8 + (1 / 64) * x ^ 6 + (-4 / 25) * x ^ 5 +
    (1 / 2) * x ^ 4 + (-4 / 25) * x ^ 3 + (-65 / 64) * x ^ 2 + 1 / 25000)

lemma n : Continuous F := by
  unfold F
  fun_prop

lemma k (u v : ℝ) (B : u < v) (h : F u * F v < 0) : ∃ x, u < x ∧ x < v ∧ F x = 0 := by
  have I : F u ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at h
    exact lt_irrefl _ h
  rcases lt_or_gt_of_ne I with hu | hu
  · have hv : 0 < F v := by
      by_contra hneg
      have h1 : F v ≤ 0 := not_lt.mp hneg
      have h2 := mul_nonneg_of_nonpos_of_nonpos hu.le h1
      linarith
    obtain ⟨x, hx, z⟩ := intermediate_value_Ioo B.le n.continuousOn ⟨hu, hv⟩
    exact ⟨x, hx.1, hx.2, z⟩
  · have hv : F v < 0 := by
      by_contra hneg
      have h1 : 0 ≤ F v := not_lt.mp hneg
      have h2 := mul_nonneg hu.le h1
      linarith
    obtain ⟨x, hx, z⟩ := intermediate_value_Ioo' B.le n.continuousOn ⟨hv, hu⟩
    exact ⟨x, hx.1, hx.2, z⟩

noncomputable def p : ℝ[X] :=
  X ^ 2 + (X ^ 2 + 1) * (C (-1 / 25000) * X ^ 8 + C (1 / 64) * X ^ 6 + C (-4 / 25) * X ^ 5 +
    C (1 / 2) * X ^ 4 + C (-4 / 25) * X ^ 3 + C (-65 / 64) * X ^ 2 + C (1 / 25000))

lemma m (x : ℝ) : p.eval x = F x := by
  simp [p, F]

lemma t : p.natDegree ≤ 10 := by
  unfold p
  compute_degree

lemma q : p ≠ 0 := by
  intro h
  have h0 := m 0
  rw [h] at h0
  simp [F] at h0

lemma E : ∃ r : Fin 10 → ℝ, Function.Injective r ∧ ∀ x : ℝ, F x = 0 ↔ ∃ j, r j = x := by
  obtain ⟨x0, l0, u0, h0⟩ := k (-100) (-1) (by norm_num) (by unfold F; norm_num)
  obtain ⟨x1, l1, u1, h1⟩ := k (-1) (-3 / 10) (by norm_num) (by unfold F; norm_num)
  obtain ⟨x2, l2, u2, h2⟩ := k (-3 / 10) (-1 / 5) (by norm_num) (by unfold F; norm_num)
  obtain ⟨x3, l3, u3, h3⟩ := k (-1 / 5) (-1 / 10) (by norm_num) (by unfold F; norm_num)
  obtain ⟨x4, l4, u4, h4⟩ := k (-1 / 10) 0 (by norm_num) (by unfold F; norm_num)
  obtain ⟨x5, l5, u5, h5⟩ := k 0 1 (by norm_num) (by unfold F; norm_num)
  obtain ⟨x6, l6, u6, h6⟩ := k 1 (33 / 10) (by norm_num) (by unfold F; norm_num)
  obtain ⟨x7, l7, u7, h7⟩ := k (33 / 10) 5 (by norm_num) (by unfold F; norm_num)
  obtain ⟨x8, l8, u8, h8⟩ := k 5 10 (by norm_num) (by unfold F; norm_num)
  obtain ⟨x9, l9, u9, h9⟩ := k 10 100 (by norm_num) (by unfold F; norm_num)
  obtain ⟨r, hr⟩ : ∃ r : Fin 10 → ℝ, r = ![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] := ⟨_, rfl⟩
  have w : StrictMono r := by
    intro i j G
    rw [hr]
    fin_cases i <;> fin_cases j <;> simp at G ⊢ <;> linarith
  have s : Function.Injective r := w.injective
  have o : ∀ j, F (r j) = 0 := by
    intro j
    rw [hr]
    fin_cases j
    exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  have D : ∀ j, r j ∈ p.roots := by
    intro j
    rw [Polynomial.mem_roots q, Polynomial.IsRoot, m]
    exact o j
  have y : (Finset.univ.image r).card = 10 := by
    rw [Finset.card_image_of_injective _ s]
    simp
  have A : Finset.univ.image r ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr (D j)
  have H : p.roots.toFinset.card ≤ 10 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans t)
  have J : Finset.univ.image r = p.roots.toFinset :=
    Finset.eq_of_subset_of_card_le A (by rw [y]; exact H)
  refine ⟨r, s, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have hx' : x ∈ p.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots q, Polynomial.IsRoot, m]
      exact hx
    rw [← J] at hx'
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hx'
    exact ⟨j, hj⟩
  · rintro ⟨j, rfl⟩
    exact o j

end l

theorem OMA.solution : type_of% @OMA.S_mo_403038.main := by
  refine ⟨-1 / 25000, 1 / 64, -4 / 25, 1 / 2, -4 / 25, -65 / 64, 1 / 25000, by norm_num,
    by norm_num, ?_⟩
  exact l.E
