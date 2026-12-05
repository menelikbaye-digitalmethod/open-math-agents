import OMAStatements.S_arxiv_2602_07220
import Mathlib

open OMA.S_arxiv_2602_07220 Set Metric MeasureTheory
open scoped InnerProductSpace

private theorem width_translate {n : ℕ} (a : Space n) (K : Set (Space n)) :
    meanWidth ((fun x => x + a) '' K) = meanWidth K := by
  unfold meanWidth
  apply integral_congr_ae
  filter_upwards with u
  unfold directionalWidth
  congr 1
  ext r
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hr⟩
    exact ⟨x, hx, y, hy, by simpa only [add_sub_add_right_eq_sub] using hr⟩
  · rintro ⟨x, hx, y, hy, hr⟩
    exact ⟨x + a, ⟨x, hx, rfl⟩, y + a, ⟨y, hy, rfl⟩,
      by simpa only [add_sub_add_right_eq_sub] using hr⟩

private theorem symplectic_pretranslate {n : ℕ} {f : Space n → Space n}
    (hf : IsSymplectic f) (a : Space n) : IsSymplectic (fun x => f (x + a)) := by
  obtain ⟨hf, ⟨g, hg, hL, hR⟩, hω⟩ := hf
  have ht : ContDiff ℝ ⊤ (fun x : Space n => x + a) := contDiff_id.add contDiff_const
  refine ⟨hf.comp ht, ⟨fun y => g y - a, hg.sub contDiff_const, ?_, ?_⟩, ?_⟩
  · intro x
    change g (f (x + a)) - a = x
    rw [hL (x + a), add_sub_cancel_right]
  · intro y
    change f (g y - a + a) = y
    rw [sub_add_cancel, hR y]
  · intro x v w
    change symplecticForm (fderiv ℝ (f ∘ fun y => y + a) x v)
      (fderiv ℝ (f ∘ fun y => y + a) x w) = _
    have ht' : fderiv ℝ (fun y : Space n => y + a) x = ContinuousLinearMap.id ℝ _ := by
      exact (fderiv_add_const (f := id) a).trans fderiv_id
    rw [fderiv_comp x ((hf.differentiable (by simp)).differentiableAt)
      ((ht.differentiable (by simp)).differentiableAt), ht']
    exact hω (x + a) v w

private theorem minimal_translate {n : ℕ} {K : Set (Space n)}
    (h : MinimalWidth K) (a : Space n) : MinimalWidth ((fun x => x + a) '' K) := by
  intro f hf
  rw [width_translate, Set.image_image]
  exact h _ (symplectic_pretranslate hf a)

private theorem rotate_neg {n : ℕ} (x : Space n) : rotate (fun _ => (-1 : ℂ)) x = -x := by
  apply WithLp.ofLp_injective
  funext i
  change (-1 : ℂ) * x.ofLp i = -(x.ofLp i)
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2602_07220.main) := by
  intro h
  let a : Space 1 := WithLp.toLp 2 (fun _ => (1 : ℂ))
  have ha : a ≠ 0 := by
    intro hz
    have hi := congrArg (fun x : Space 1 => x.ofLp (0 : Fin 1)) hz
    change (1 : ℂ) = 0 at hi
    exact one_ne_zero hi
  have hr : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let B := closedBall (0 : Space 1) ‖a‖
  have hB : MinimalWidth B := by
    apply (h 1 (by decide) B (isCompact_closedBall _ _) (convex_closedBall _ _) ?_).mpr
    · refine ⟨LinearIsometryEquiv.refl ℂ _, ?_⟩
      change Toric (id '' B)
      rw [Set.image_id]
      intro z hz
      have hnorm (x : Space 1) : ‖rotate z x‖ = ‖x‖ := by
        simp [rotate, EuclideanSpace.norm_eq, hz]
      have hz' (i : Fin 1) : ‖(z i)⁻¹‖ = 1 := by simp [norm_inv, hz]
      have hnorm' (x : Space 1) : ‖rotate (fun i => (z i)⁻¹) x‖ = ‖x‖ := by
        simp [rotate, EuclideanSpace.norm_eq, hz']
      ext x
      simp only [Set.mem_image, B, mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rwa [hnorm]
      · intro hx
        refine ⟨rotate (fun i => (z i)⁻¹) x, by rwa [hnorm'], ?_⟩
        apply WithLp.ofLp_injective
        funext i
        change z i * ((z i)⁻¹ * x.ofLp i) = x.ofLp i
        have hzi : z i ≠ 0 := by
          intro he
          have hi := hz i
          rw [he, norm_zero] at hi
          exact zero_ne_one hi
        rw [← mul_assoc, mul_inv_cancel₀ hzi, one_mul]
    · rw [interior_closedBall _ hr.ne']
      exact ⟨0, mem_ball_self hr⟩
  have himg : (fun x => x + a) '' B = closedBall a ‖a‖ := by
    ext x
    simp only [Set.mem_image, B, mem_closedBall, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨x - a, hx, sub_add_cancel _ _⟩
  have hA := minimal_translate hB a
  rw [himg] at hA
  have hi : (interior (closedBall a ‖a‖)).Nonempty := by
    rw [interior_closedBall _ hr.ne']
    exact ⟨a, mem_ball_self hr⟩
  obtain ⟨Q, hQ⟩ := (h 1 (by decide) _ (isCompact_closedBall _ _) (convex_closedBall _ _) hi).mp hA
  have haA : a ∈ closedBall a ‖a‖ := mem_closedBall_self hr.le
  have hh : Q (-a) ∈ Q '' closedBall a ‖a‖ := by
    rw [← hQ (fun _ => (-1 : ℂ)) (by simp)]
    exact ⟨Q a, ⟨a, haA, rfl⟩, by rw [rotate_neg, map_neg]⟩
  obtain ⟨x, hx, he⟩ := hh
  have hn : -a ∈ closedBall a ‖a‖ := Q.injective he ▸ hx
  rw [mem_closedBall, dist_eq_norm, sub_eq_add_neg, ← neg_add, norm_neg, ← two_smul ℝ, norm_smul] at hn
  norm_num at hn
  linarith
