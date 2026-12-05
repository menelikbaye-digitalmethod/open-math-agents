import OMAStatements.S_mo_453995

open OMA.S_mo_453995 Set Metric
open scoped NNReal

namespace OMA.S_mo_453995

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compactly supported homeomorphism carrying the origin to a specified point. -/
private theorem move_origin [ProperSpace E] [Nontrivial E] (p : E) :
    ∃ (h : E ≃ₜ E) (K : Set E), h 0 = p ∧ IsCompact K ∧ EqOn h id Kᶜ := by
  let r : ℝ := 2 * (‖p‖ + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  let v : E := r⁻¹ • p
  let bump (x : E) : ℝ := max (r - ‖x‖) 0
  let F (x : E) : E := x + bump x • v
  have hnorm : ‖v‖ ≤ 1 / 2 := by
    rw [show ‖v‖ = ‖p‖ / r by
      simp [v, norm_smul, Real.norm_eq_abs, abs_of_pos hr, div_eq_inv_mul]]
    apply (div_le_iff₀ hr).2
    dsimp [r]
    linarith
  have happrox : ApproximatesLinearOn F
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ (1 / 2) := by
    intro x _ y _
    rw [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
    have heq : F x - F y - (x - y) = (bump x - bump y) • v := by
      simp only [F, sub_smul]
      abel
    have hbump : |bump x - bump y| ≤ ‖x - y‖ := by
      calc
        |bump x - bump y| ≤ |(r - ‖x‖) - (r - ‖y‖)| := abs_max_sub_max_le_abs _ _ _
        _ = |‖x‖ - ‖y‖| := by rw [show r - ‖x‖ - (r - ‖y‖) = -(‖x‖ - ‖y‖) by ring, abs_neg]
        _ ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    rw [heq, norm_smul, Real.norm_eq_abs]
    change |bump x - bump y| * ‖v‖ ≤ (1 / 2 : ℝ) * ‖x - y‖
    calc
      |bump x - bump y| * ‖v‖ ≤ ‖x - y‖ * ‖v‖ := mul_le_mul_of_nonneg_right hbump (norm_nonneg _)
      _ ≤ ‖x - y‖ * (1 / 2) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
      _ = (1 / 2) * ‖x - y‖ := mul_comm _ _
  have hsmall : Subsingleton E ∨ (1 / 2 : ℝ≥0) <
      ‖(((ContinuousLinearEquiv.refl ℝ E).symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊⁻¹ := by
    right
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.nnnorm_id, inv_one]
    norm_num
  let h := ApproximatesLinearOn.toHomeomorph F happrox hsmall
  refine ⟨h, closedBall 0 r, ?_, isCompact_closedBall _ _, ?_⟩
  · change F 0 = p
    simp [F, bump, v, hr.le, smul_smul, ne_of_gt hr]
  · intro x hx
    have hx' : r ≤ ‖x‖ := by
      have : ¬ dist x 0 ≤ r := fun hx' => hx (mem_closedBall.2 hx')
      simpa using (le_of_lt (lt_of_not_ge this))
    change F x = x
    simp [F, bump, max_eq_right (sub_nonpos.2 hx')]

private def FixesNearOrigin (f : E ≃ₜ E) : Prop :=
  ∃ U : Set E, IsOpen U ∧ (0 : E) ∈ U ∧ EqOn f id U

/-- Conjugating a factor makes it fix a neighborhood of the origin and changes it only
on a compact set. -/
private theorem move_fixed_open [ProperSpace E] [Nontrivial E] {f : E ≃ₜ E}
    (hf : FixesOpen f) : ∃ g : E ≃ₜ E, FixesNearOrigin g ∧
      ∃ K : Set E, IsCompact K ∧ EqOn g f Kᶜ := by
  obtain ⟨U, hU, ⟨p, hp⟩, hfix⟩ := hf
  obtain ⟨h, K, hp', hK, hId⟩ := move_origin p
  let g : E ≃ₜ E := h.symm * f * h
  refine ⟨g, ⟨h ⁻¹' U, hU.preimage h.continuous, ?_, ?_⟩,
    K ∪ f ⁻¹' K, hK.union (f.isCompact_preimage.2 hK), ?_⟩
  · change h 0 ∈ U
    rwa [hp']
  · intro x hx
    change h.symm (f (h x)) = x
    have heq : f (h x) = h x := hfix hx
    rw [heq, h.symm_apply_apply]
  · intro x hx
    change h.symm (f (h x)) = f x
    have hxK : x ∈ Kᶜ := fun hm => hx (Or.inl hm)
    have hfxK : f x ∈ Kᶜ := fun hm => hx (Or.inr hm)
    have hxId : h x = x := hId hxK
    have hfxId : h (f x) = f x := hId hfxK
    rw [hxId]
    exact h.injective (by rw [h.apply_symm_apply, hfxId])

/-- A product of open-fixing factors agrees off a compact set with one homeomorphism
that fixes a neighborhood of the origin. -/
private theorem product_agrees [ProperSpace E] [Nontrivial E] (factors : List (E ≃ₜ E))
    (hfix : ∀ f ∈ factors, FixesOpen f) : ∃ g : E ≃ₜ E, FixesNearOrigin g ∧
      ∃ K : Set E, IsCompact K ∧ EqOn g factors.prod Kᶜ := by
  induction factors with
  | nil =>
    exact ⟨1, ⟨univ, isOpen_univ, mem_univ _, fun _ _ => rfl⟩,
      ∅, isCompact_empty, fun _ _ => rfl⟩
  | cons f factors ih =>
    obtain ⟨a, ⟨U, hU, h0U, ha⟩, K, hK, ha'⟩ := move_fixed_open (hfix f (List.mem_cons_self))
    obtain ⟨b, ⟨V, hV, h0V, hb⟩, L, hL, hb'⟩ := ih (fun g hg => hfix g (List.mem_cons_of_mem _ hg))
    let c := factors.prod
    refine ⟨a * b, ⟨U ∩ V, hU.inter hV, ⟨h0U, h0V⟩, ?_⟩,
      L ∪ c ⁻¹' K, hL.union (c.isCompact_preimage.2 hK), ?_⟩
    · intro x hx
      change a (b x) = x
      have heq : b x = x := hb hx.2
      rw [heq]
      exact ha hx.1
    · intro x hx
      change a (b x) = f (c x)
      have hxL : x ∈ Lᶜ := fun hm => hx (Or.inl hm)
      have hcxK : c x ∈ Kᶜ := fun hm => hx (Or.inr hm)
      rw [hb' hxL]
      exact ha' hcxK

/-- Any homeomorphism admitting a stable decomposition admits one with two factors. -/
private theorem has_two_factors [ProperSpace E] [Nontrivial E] {f : E ≃ₜ E} {k : ℕ}
    (hf : HasDecomposition f k) : HasDecomposition f 2 := by
  obtain ⟨_, factors, _, rfl, hfix⟩ := hf
  obtain ⟨g, ⟨U, hU, h0U, hg⟩, K, hK, heq⟩ := product_agrees factors hfix
  have hgfix : FixesOpen g := ⟨U, hU, ⟨0, h0U⟩, hg⟩
  let h : E ≃ₜ E := factors.prod * g.symm
  have hh : FixesOpen h := by
    have hnonempty : Kᶜ.Nonempty := ssubset_univ_iff_nonempty_compl.1
      (ssubset_of_subset_of_ne (subset_univ K) hK.ne_univ)
    refine ⟨g.symm ⁻¹' Kᶜ, hK.isClosed.isOpen_compl.preimage g.symm.continuous, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hnonempty
      exact ⟨g x, by simpa only [mem_preimage, g.symm_apply_apply] using hx⟩
    · intro y hy
      change factors.prod (g.symm y) = y
      rw [← heq hy, g.apply_symm_apply]
  refine ⟨by decide, [h, g], rfl, ?_, ?_⟩
  · change factors.prod * g⁻¹ * (g * 1) = factors.prod
    simp [mul_assoc]
  · simp [hh, hgfix]

end OMA.S_mo_453995

/-- In every positive dimension, two is a uniform upper bound on minimal length. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453995.main) := by
  intro hunbounded
  have bounded (n : ℕ) (hn : 0 < n) (f : Rn n ≃ₜ Rn n) (k : ℕ)
      (hk : IsLeast {j | HasDecomposition f j} k) : k ≤ 2 := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact hk.2 (has_two_factors hk.1)
  obtain ⟨f, k, _, hk, hlarge⟩ := hunbounded 2 (by decide) 2
  exact (not_lt_of_ge (bounded 2 (by decide) f k hk)) hlarge
