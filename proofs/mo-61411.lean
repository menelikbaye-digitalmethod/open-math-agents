import OMAStatements.S_mo_61411

open Filter Topology

namespace LocalSection

lemma no_square_root (s : Circle → Circle) (hs : Continuous s)
    (hroot : ∀ z, s z ^ 2 = z) : False := by
  let r : ℝ → Circle := fun t => s (Circle.exp (2 * t)) / Circle.exp t
  have hc : Continuous r :=
    (hs.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))).div'
      Circle.exp.continuous
  have hr (t : ℝ) : r t ^ 2 = 1 := by
    dsimp [r]
    rw [div_pow, hroot, show Circle.exp (2 * t) = Circle.exp t ^ 2 by
      simpa only [Nat.cast_ofNat] using Circle.exp_natCast_mul t 2, div_self']
  have hd : IsDiscrete ({(1 : Circle), -1} : Set Circle) :=
    ((Set.finite_singleton (-1 : Circle)).insert 1).isDiscrete
  have hm : Set.MapsTo r Set.univ ({(1 : Circle), -1} : Set Circle) := by
    intro t _
    have h := congrArg (fun z : Circle => (z : ℂ)) (hr t)
    simp only [Circle.coe_pow, Circle.coe_one] at h
    rcases sq_eq_one_iff.mp h with h | h
    · exact Or.inl (Circle.coe_injective (by simpa using h))
    · exact Or.inr (Circle.coe_injective (by simpa using h))
  have he : r 0 = r Real.pi :=
    isPreconnected_univ.constant_of_mapsTo hd hc.continuousOn hm (Set.mem_univ _) (Set.mem_univ _)
  have hv : s 1 = s 1 / Circle.exp Real.pi := by
    simpa [r, Circle.exp_two_pi] using he
  exact Circle.exp_pi_ne_one (by
    have h := (eq_div_iff_mul_eq').mp hv
    exact mul_left_cancel (h.trans (mul_one (s 1)).symm))

noncomputable def square : (ℕ → Circle) →* (ℕ → Circle) where
  toFun g := g ^ 2
  map_one' := one_pow _
  map_mul' g h := mul_pow g h _

lemma square_continuous : Continuous square :=
  continuous_id.pow 2

lemma square_surjective : Function.Surjective square := by
  intro g
  refine ⟨fun i => Circle.exp (Complex.arg (g i : ℂ) / 2), ?_⟩
  funext i
  change Circle.exp (Complex.arg (g i : ℂ) / 2) ^ 2 = g i
  have h := Circle.exp_natCast_mul (Complex.arg (g i : ℂ) / 2) 2
  norm_num only [Nat.cast_ofNat] at h
  rw [← h, show 2 * (Complex.arg (g i : ℂ) / 2) = Complex.arg (g i : ℂ) by ring, Circle.exp_arg]

lemma full_coordinate (U : Set (ℕ → Circle)) (hU : U ∈ 𝓝 1) :
    ∃ i : ℕ, ∀ z : Circle, Function.update (1 : ℕ → Circle) i z ∈ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, V, hV, hsub⟩ := hU
  obtain ⟨i, hi⟩ := I.exists_notMem
  refine ⟨i, fun z => hsub ?_⟩
  intro j hj
  rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
  exact mem_of_mem_nhds (hV j)

lemma continuous_coordinate (i : ℕ) :
    Continuous (fun z : Circle => Function.update (1 : ℕ → Circle) i z) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    exact continuous_id
  · simp only [Function.update_of_ne h]
    exact continuous_const

end LocalSection

open LocalSection in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_61411.main) := by
  classical
  intro h
  let G := ℕ → Circle
  let H : Subgroup G := square.ker
  let q : G → G ⧸ H := QuotientGroup.mk
  let Q : G →* G ⧸ H := QuotientGroup.mk' H
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hH : IsClosed (H : Set G) :=
    isClosed_singleton.preimage square_continuous
  obtain ⟨N, f, hN, hf, hsection⟩ := h G H hH
  have hquot : IsQuotientMap square :=
    square_continuous.isClosedMap.isQuotientMap square_continuous square_surjective
  let invQ : G → G ⧸ H := fun g => q (Classical.choose (square_surjective g))
  have h_invQ (g : G) : invQ (square g) = q g := by
    change Q _ = Q g
    apply QuotientGroup.eq_iff_div_mem.mpr
    change square (_ / g) = 1
    rw [map_div, Classical.choose_spec (square_surjective (square g)), div_self']
  have h_invQ_cont : Continuous invQ :=
    hquot.continuous_iff.mpr (show Continuous fun g => invQ (square g) by simpa only [h_invQ] using hq)
  have hpre : invQ ⁻¹' N ∈ 𝓝 (1 : G) := by
    have he : invQ 1 = 1 := by
      have he := h_invQ 1
      change invQ (square 1) = Q 1 at he
      simpa only [map_one] using he
    exact h_invQ_cont.continuousAt (he ▸ hN)
  obtain ⟨i, hi⟩ := full_coordinate _ hpre
  let s : Circle → Circle := fun z => f (invQ (Function.update (1 : G) i z)) i
  apply no_square_root s ((continuous_apply i).comp (hf.comp (h_invQ_cont.comp (continuous_coordinate i))))
  intro z
  have he := hsection _ (hi z)
  let w := Function.update (1 : G) i z
  change Q (f (invQ w)) = Q (Classical.choose (square_surjective w)) at he
  have hk := QuotientGroup.eq_iff_div_mem.mp he
  change square (f (invQ w) / Classical.choose (square_surjective w)) = 1 at hk
  rw [map_div, Classical.choose_spec (square_surjective w), div_eq_one] at hk
  simpa [square, w, s] using congrFun hk i
