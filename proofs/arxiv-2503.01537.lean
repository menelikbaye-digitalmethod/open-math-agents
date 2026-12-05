import OMAStatements.S_arxiv_2503_01537
import Mathlib

namespace OMA.S_arxiv_2503_01537

private lemma part1 :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Finset E) (r : ℝ) (y : E),
      (∀ x ∈ S, ‖x‖ = r) → (nstar S y = 1 ∨ nstar S y = 2) → Astar S y = 0 := by
  classical
  intro E _ _ S r y hnorm hcard
  have hT_sub : closest S y ⊆ S := Finset.filter_subset _ S
  rcases hcard with h1 | h2
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    unfold Astar bar
    rw [ha]
    simp
  · obtain ⟨a, b, hab, hTab⟩ := Finset.card_eq_two.mp h2
    have ha_mem : a ∈ S := hT_sub (hTab ▸ Finset.mem_insert_self a {b})
    have hb_mem : b ∈ S := hT_sub (hTab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hna : ‖a‖ = r := hnorm a ha_mem
    have hnb : ‖b‖ = r := hnorm b hb_mem
    have hbar : bar (closest S y) = ((2 : ℝ)⁻¹) • (a + b) := by
      unfold bar
      rw [hTab, Finset.card_pair hab, Finset.sum_pair hab]
      norm_num
    have hinner_ab : inner ℝ (a + b) (a - b) = 0 := by
      rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm b a, hna, hnb]
      ring
    have ha_sub : a - bar (closest S y) = ((2 : ℝ)⁻¹) • (a - b) := by
      rw [hbar, smul_add, smul_sub]
      module
    have hb_sub : b - bar (closest S y) = -(((2 : ℝ)⁻¹) • (a - b)) := by
      rw [hbar, smul_add, smul_sub]
      module
    have hi1 : inner ℝ (bar (closest S y)) (a - bar (closest S y)) = 0 := by
      rw [ha_sub, hbar, inner_smul_left, inner_smul_right, hinner_ab]
      simp
    have hi2 : inner ℝ (bar (closest S y)) (b - bar (closest S y)) = 0 := by
      rw [hb_sub, hbar, inner_neg_right, inner_smul_left, inner_smul_right, hinner_ab]
      simp
    unfold Astar
    rw [hTab, Finset.sum_pair hab, ← hTab, hi1, hi2]
    simp

private noncomputable def e1 : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![1, 0]
private noncomputable def e2 : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![0, 1]
private noncomputable def me1 : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![-1, 0]

private lemma norm_e1 : ‖e1‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [e1, Fin.sum_univ_two]

private lemma norm_e2 : ‖e2‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [e2, Fin.sum_univ_two]

private lemma norm_me1 : ‖me1‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [me1, Fin.sum_univ_two]

private lemma e1_ne_e2 : e1 ≠ e2 := by
  intro h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  simp [e1, e2] at this

private lemma e1_ne_me1 : e1 ≠ me1 := by
  intro h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  simp [e1, me1] at this
  norm_num at this

private lemma e2_ne_me1 : e2 ≠ me1 := by
  intro h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  simp [e2, me1] at this

private lemma part2 :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      (∀ x ∈ S, ‖x‖ = r) ∧ nstar S y = 3 ∧ Astar S y ≠ 0 := by
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {e1, e2, me1}
  refine ⟨S, 1, 0, ?_, ?_, ?_⟩
  · intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact norm_e1
    · exact norm_e2
    · exact norm_me1
  · have hcl : closest S 0 = S := by
      unfold closest
      rw [Finset.filter_eq_self]
      intro x hx x' hx'
      simp only [zero_sub, norm_neg]
      have hx1 : ‖x‖ = 1 := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> [exact norm_e1; exact norm_e2; exact norm_me1]
      have hx'1 : ‖x'‖ = 1 := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl <;> [exact norm_e1; exact norm_e2; exact norm_me1]
      rw [hx1, hx'1]
    unfold nstar
    rw [hcl]
    simp [S, e1_ne_e2, e1_ne_me1, e2_ne_me1]
  · have hcl : closest S 0 = S := by
      unfold closest
      rw [Finset.filter_eq_self]
      intro x hx x' hx'
      simp only [zero_sub, norm_neg]
      have hx1 : ‖x‖ = 1 := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> [exact norm_e1; exact norm_e2; exact norm_me1]
      have hx'1 : ‖x'‖ = 1 := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl <;> [exact norm_e1; exact norm_e2; exact norm_me1]
      rw [hx1, hx'1]
    have hcard : S.card = 3 := by simp [S, e1_ne_e2, e1_ne_me1, e2_ne_me1]
    have hnotmem : e1 ∉ ({e2, me1} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      simp [e1_ne_e2, e1_ne_me1]
    have hbar0 : (bar S) 0 = 0 := by
      unfold bar
      rw [hcard]
      simp only [S, Finset.sum_insert hnotmem, Finset.sum_pair e2_ne_me1, PiLp.smul_apply,
        PiLp.add_apply, smul_eq_mul]
      simp [e1, e2, me1]
    have hbar1 : (bar S) 1 = 1 / 3 := by
      unfold bar
      rw [hcard]
      simp only [S, Finset.sum_insert hnotmem, Finset.sum_pair e2_ne_me1, PiLp.smul_apply,
        PiLp.add_apply, smul_eq_mul]
      simp [e1, e2, me1]
    have hinner : ∀ u v : EuclideanSpace ℝ (Fin 2),
        inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
      intro u v
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [mul_comm]
    have hcoord : (Astar S 0) 1 = 2 / 27 := by
      unfold Astar
      rw [hcl, hcard]
      simp only [S, Finset.sum_insert (show e1 ∉ ({e2, me1} : Finset _) by simp [e1_ne_e2, e1_ne_me1]),
        Finset.sum_pair e2_ne_me1, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
        smul_eq_mul, hinner, hbar0, hbar1]
      simp [e1, e2, me1]
      norm_num
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
    rw [hcoord] at h1
    simp at h1

private lemma main_proof :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Finset E) (r : ℝ) (y : E),
      (∀ x ∈ S, ‖x‖ = r) → (nstar S y = 1 ∨ nstar S y = 2) → Astar S y = 0) ∧
    (∃ (S : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      (∀ x ∈ S, ‖x‖ = r) ∧ nstar S y = 3 ∧ Astar S y ≠ 0) :=
  ⟨part1, part2⟩

end OMA.S_arxiv_2503_01537

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_01537.main := OMA.S_arxiv_2503_01537.main_proof
