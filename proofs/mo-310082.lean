import OMAStatements.S_mo_310082
import Mathlib

open OMA.S_mo_310082
variable {V S : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [AddCommGroup S] [Module ℝ S] {I : Type*} [Fintype I]
private theorem reduceDR (e : OrthonormalBasis I ℝ V) (c : V →ₗ[ℝ] Module.End ℝ S)
    (R : V →ₗ[ℝ] V) (h : ∀ x y, inner ℝ (R x) y = inner ℝ x (R y)) (P : V →ₗ[ℝ] S) :
    dr e c R P = (2 : ℝ) • ∑ i, c (e i) (P (R (e i))) := by
  unfold dr
  simp only [smul_add, Finset.sum_add_distrib]
  rw [two_smul]
  have one : ∑ i, ∑ j, inner ℝ (R (e i)) (e j) • c (e i) (P (e j)) = ∑ i, c (e i) (P (R (e i))) := by
    apply Finset.sum_congr rfl
    intro i _
    conv_rhs => rw [← e.sum_repr' (R (e i))]
    simp only [map_sum, map_smul, real_inner_comm (R (e i))]
  rw [one]
  congr 1
  rw [Finset.sum_comm, ← one]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h, real_inner_comm (R (e i))]

private theorem diag {J : Type*} [Fintype J] (e : OrthonormalBasis I ℝ V) (f : OrthonormalBasis J ℝ V)
    (c : V →ₗ[ℝ] Module.End ℝ S) (Q : V →ₗ[ℝ] S) :
    ∑ i, c (e i) (Q (e i)) = ∑ j, c (f j) (Q (f j)) := by
  calc
    _ = ∑ i, ∑ j, inner ℝ (f j) (e i) • c (e i) (Q (f j)) := by
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => arg 2; rw [← f.sum_repr' (e i)]
      simp only [map_sum, map_smul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have hj := congrArg (fun v => c v (Q (f j))) (e.sum_repr' (f j))
      simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, real_inner_comm (f j)] using hj

theorem OMA.solution : type_of% @OMA.S_mo_310082.main := by
  intro V S _ _ _ _ _ _ _ I _ J _ e f c R h hc
  have sq (ξ : V) : ((2 : ℝ) • c (R ξ)) * ((2 : ℝ) • c (R ξ)) = (-4 * ‖R ξ‖ ^ 2 : ℝ) • (1 : Module.End ℝ S) := by
    rw [smul_mul_assoc, mul_smul_comm, hc, smul_smul, smul_smul]
    congr 1
    ring
  refine ⟨?_, ?_, ?_, sq, ?_⟩
  · intro P
    rw [reduceDR e c R h, reduceDR f c R h]
    exact congrArg ((2 : ℝ) • ·) (diag e f c (P.comp R))
  · intro a ha P
    rw [reduceDR e c R h, ha]
    simp [Finset.smul_sum, mul_smul]
  · intro ξ s
    let P : V →ₗ[ℝ] S := (innerSL ℝ ξ).toLinearMap.smulRight s
    have hp (v : V) : P v = inner ℝ v ξ • s := by simp [P, real_inner_comm v ξ]
    simp_rw [← hp]
    rw [reduceDR e c R h]
    simp only [hp, h, map_smul, LinearMap.smul_apply]
    apply congrArg ((2 : ℝ) • ·)
    have he := congrArg (fun v => c v s) (e.sum_repr' (R ξ))
    simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] using he
  · constructor
    · intro hu
      have hi : Function.Injective R := by
        apply (LinearMap.ker_eq_bot).mp
        apply LinearMap.ker_eq_bot'.mpr
        intro x hx
        by_contra hn
        simpa [hx] using hu x hn
      exact ⟨hi, LinearMap.surjective_of_injective hi⟩
    · intro hb ξ hn
      have hne : R ξ ≠ 0 := fun hh => hn (hb.1 (hh.trans R.map_zero.symm))
      let a : ℝ := -4 * ‖R ξ‖ ^ 2
      have ha : a ≠ 0 := by dsimp [a]; positivity
      let T := (2 : ℝ) • c (R ξ)
      have ht : T * T = a • 1 := sq ξ
      exact ⟨⟨T, a⁻¹ • T, by rw [mul_smul_comm, ht, smul_smul, inv_mul_cancel₀ ha, one_smul], by rw [smul_mul_assoc, ht, smul_smul, inv_mul_cancel₀ ha, one_smul]⟩, rfl⟩
