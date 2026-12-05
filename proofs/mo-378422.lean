import OMAStatements.S_mo_378422

-- Problem: C*-algebras whose nontrivial projections form a nonempty compact connected set (MathOverflow 378422)
-- Upstream: formal-conjectures statements/mo-378422.lean (declaration OMA.S_mo_378422.main)
-- Example: A = ℂ × C₀(ℝ, ℂ). An idempotent of C₀(ℝ, ℂ) takes only the values 0 and 1, is continuous on
-- the connected line and tends to 0 at infinity, so it is 0; hence the only non trivial projection
-- is (1, 0), and the set is a point. A is commutative, so it is not isomorphic to M_2(ℂ).

namespace OMA.P_mo_378422

open Set

theorem idem_zero (g : ZeroAtInftyContinuousMap ℝ ℂ) (h : g * g = g) : g = 0 := by
  have hpt : ∀ x, g x = 0 ∨ g x = 1 := by
    intro x
    have hx : g x * g x = g x := by
      have := congrArg (fun k : ZeroAtInftyContinuousMap ℝ ℂ => k x) h
      simpa using this
    have : g x * (g x - 1) = 0 := by linear_combination hx
    rcases mul_eq_zero.1 this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linear_combination h1)
  by_contra hne
  obtain ⟨a, ha⟩ : ∃ a, g a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (ZeroAtInftyContinuousMap.ext hall)
  have ha1 : g a = 1 := (hpt a).resolve_left ha
  have hev : ∀ᶠ x in Filter.cocompact ℝ, ‖g x‖ < 1 / 2 := by
    have ht := (ZeroAtInftyContinuousMapClass.zero_at_infty g).norm
    rw [norm_zero] at ht
    exact ht.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨b, hb⟩ := hev.exists
  have hb0 : g b = 0 := by
    rcases hpt b with h | h
    · exact h
    · rw [h] at hb; norm_num at hb
  have hcont : Continuous (fun x => (g x).re) := Complex.continuous_re.comp g.continuous
  obtain ⟨c, hc⟩ := intermediate_value_univ b a hcont
    (show (1 / 2 : ℝ) ∈ Icc (g b).re (g a).re by rw [hb0, ha1]; norm_num)
  rcases hpt c with h | h <;> simp only [h, Complex.zero_re, Complex.one_re] at hc <;> norm_num at hc

noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

noncomputable def g0 : ZeroAtInftyContinuousMap ℝ ℂ where
  toFun x := ((bump x : ℝ) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp bump.continuous
  zero_at_infty' := (bump.hasCompactSupport.comp_left Complex.ofReal_zero).is_zero_at_infty

theorem g0_ne : g0 ≠ 0 := by
  intro h
  have := congrArg (fun k : ZeroAtInftyContinuousMap ℝ ℂ => k 0) h
  have h1 : bump 0 = 1 := bump.one_of_mem_closedBall (by simp [bump])
  simp [g0, h1] at this

theorem P_eq : {p : ℂ × ZeroAtInftyContinuousMap ℝ ℂ | IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧
    ¬ (∀ a : ℂ × ZeroAtInftyContinuousMap ℝ ℂ, p * a = a ∧ a * p = a)} = {(1, 0)} := by
  ext ⟨z, g⟩
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨-, hidem, hne, -⟩
    rw [Prod.ext_iff] at hidem
    simp only [Prod.fst_mul, Prod.snd_mul] at hidem
    have hg : g = 0 := idem_zero g hidem.2
    have hz : z * (z - 1) = 0 := by linear_combination hidem.1
    rcases mul_eq_zero.1 hz with h0 | h1
    · exact absurd (by rw [h0, hg]; rfl) hne
    · rw [hg, show z = 1 by linear_combination h1]
  · rintro h
    rw [Prod.ext_iff] at h
    obtain ⟨hz, hg⟩ := h
    simp only at hz hg
    subst hz hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [IsSelfAdjoint, Prod.ext_iff]; simp
    · rw [Prod.ext_iff]; simp
    · intro h; rw [Prod.ext_iff] at h; simp at h
    · intro h
      have := (h (0, g0)).1
      rw [Prod.ext_iff] at this
      simp only [Prod.mk_mul_mk, mul_zero, zero_mul] at this
      exact g0_ne this.2.symm

end OMA.P_mo_378422

open OMA.P_mo_378422 in
theorem OMA.solution : type_of% @OMA.S_mo_378422.main := by
  refine ⟨ℂ × ZeroAtInftyContinuousMap ℝ ℂ, inferInstance, ?_⟩
  dsimp only
  rw [P_eq]
  refine ⟨?_, Set.singleton_nonempty _, isCompact_singleton, isConnected_singleton⟩
  rintro ⟨f, hf⟩
  obtain ⟨x, hx⟩ := hf.2 !![0, 1; 0, 0]
  obtain ⟨y, hy⟩ := hf.2 !![0, 0; 1, 0]
  have hxy : f (x * y) = f (y * x) := by rw [mul_comm]
  rw [map_mul, map_mul, hx, hy] at hxy
  have := congrFun (congrFun hxy 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this
