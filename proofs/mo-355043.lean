import OMAStatements.S_mo_355043

open OMA.S_mo_355043

namespace OMA.X_mo_355043

private theorem supporting {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : PointedCone ℝ E) (ν : E → ℝ)
    (hgen : ∀ x, ∃ a ∈ P, ∃ b ∈ P, x = a - b)
    (hn : IsMonotoneConeNorm P ν) (x : E) (hx : x ∈ P) :
    ∃ f : E →ₗ[ℝ] ℝ, (∀ y ∈ P, 0 ≤ f y ∧ f y ≤ ν y) ∧ f x = ν x := by
  have hzero : ν 0 = 0 := (hn.eq_zero_iff 0 P.zero_mem).2 rfl
  by_cases hx0 : x = 0
  · refine ⟨0, fun y hy => ⟨by simp, by simpa using hn.nonneg y hy⟩, ?_⟩
    simp [hx0, hzero]
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℝ hx0
  let C : PointedCone ℝ (E × ℝ) :=
    { carrier := {z | ∃ a ∈ P, ∃ b ∈ P, z.1 = a - b ∧ ν a ≤ z.2}
      zero_mem' := ⟨0, P.zero_mem, 0, P.zero_mem, by simp, by simp [hzero]⟩
      smul_mem' := by
        rintro ⟨c, hc⟩ z ⟨a, ha, b, hb, hab, hr⟩
        exact ⟨c • a, P.smul_mem hc ha, c • b, P.smul_mem hc hb,
          by change c • z.1 = _; rw [hab, smul_sub],
          by change ν (c • a) ≤ c * z.2; rw [hn.smul c hc a ha]; gcongr⟩
      add_mem' := by
        rintro z w ⟨a, ha, b, hb, hab, hr⟩ ⟨a', ha', b', hb', hab', hr'⟩
        exact ⟨a + a', P.add_mem ha ha', b + b', P.add_mem hb hb',
          by change z.1 + w.1 = _; rw [hab, hab', add_sub_add_comm],
          (hn.add_le a ha a' ha').trans (add_le_add hr hr')⟩ }
  let f : E →ₗ[ℝ] ℝ := ν x • l
  let F := (-f).toPMap (ℝ ∙ x) |>.coprod ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).toPMap ⊤)
  have F_apply (z : F.domain) : F z = z.val.2 - f z.val.1 := by
    simp [F, sub_eq_neg_add]
  have hpos (z : F.domain) (hz : z.val ∈ C) : 0 ≤ F z := by
    obtain ⟨a, ha, b, hb, hab, hr⟩ := hz
    have hspan : z.val.1 ∈ ℝ ∙ x := z.property.1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
    have hfx : f z.val.1 = c * ν x := by
      rw [← hc, map_smul]
      simp [f, hl]
    rw [F_apply, hfx, sub_nonneg]
    by_cases h : 0 ≤ c
    · have he : a - c • x = b := by rw [hc, hab]; abel
      rw [← hn.smul c h x hx]
      exact (hn.mono _ (P.smul_mem h hx) a ha (he ▸ hb)).trans hr
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (hn.nonneg x hx)).trans
        ((hn.nonneg a ha).trans hr)
  have hcofinal (z : E × ℝ) : ∃ w : F.domain, w.val + z ∈ C := by
    obtain ⟨a, ha, b, hb, hab⟩ := hgen z.1
    refine ⟨⟨(0, ν a - z.2), ⟨Submodule.zero_mem _, trivial⟩⟩, a, ha, b, hb, ?_, ?_⟩
    · simpa using hab
    · change ν a ≤ ν a - z.2 + z.2
      linarith
  obtain ⟨G, hG, hGc⟩ := riesz_extension C F hpos hcofinal
  have hGr (r : ℝ) : G (0, r) = r := by
    have h := hG ⟨(0, r), ⟨Submodule.zero_mem _, trivial⟩⟩
    simpa [F_apply] using h
  have hGx : G (x, 0) = -ν x := by
    have h := hG ⟨(x, 0), ⟨Submodule.mem_span_singleton_self x, trivial⟩⟩
    simpa [F_apply, f, hl] using h
  let g := -G.comp (LinearMap.inl ℝ E ℝ)
  refine ⟨g, fun y hy => ⟨?_, ?_⟩, ?_⟩
  · have hmem : (-y, 0) ∈ C := ⟨0, P.zero_mem, y, hy, by simp, by simp [hzero]⟩
    have he : G (-y, 0) = -G (y, 0) := by
      simpa using G.map_neg (y, 0)
    simpa [g, he] using hGc (-y, 0) hmem
  · have hmem : (y, ν y) ∈ C := ⟨y, hy, 0, P.zero_mem, by simp, le_rfl⟩
    have he : G (y, ν y) = G (y, 0) + ν y := by
      calc
        G (y, ν y) = G ((y, 0) + (0, ν y)) := by simp
        _ = G (y, 0) + ν y := by rw [map_add, hGr]
    have h := hGc (y, ν y) hmem
    rw [he] at h
    change -G (y, 0) ≤ ν y
    linarith
  · simp [g, hGx]

end OMA.X_mo_355043

open OMA.X_mo_355043

theorem OMA.solution : type_of% @OMA.S_mo_355043.main := by
  intro E _ _ P ν _ hgen hn x hx
  obtain ⟨g, hg, hgx⟩ := supporting P ν hgen hn x hx
  have hgmem : g ∈ positiveDualUnitBall P ν :=
    ⟨fun y hy => (hg y hy).1, fun y hy h => (hg y hy).2.trans h⟩
  let S := (fun f : E →ₗ[ℝ] ℝ => f x) '' positiveDualUnitBall P ν
  have hmem : ν x ∈ S := ⟨g, hgmem, hgx⟩
  have hupper : ∀ y ∈ S, y ≤ ν x := by
    rintro y ⟨f, hf, rfl⟩
    by_cases hν : ν x = 0
    · have hx0 := (hn.eq_zero_iff x hx).1 hν
      subst x
      simpa using hn.nonneg 0 P.zero_mem
    · have hp := lt_of_le_of_ne (hn.nonneg x hx) (Ne.symm hν)
      have hscale : ν ((ν x)⁻¹ • x) = 1 := by
        rw [hn.smul _ (inv_nonneg.mpr hp.le) x hx, inv_mul_cancel₀ hν]
      have h := hf.2 _ (P.smul_mem (inv_nonneg.mpr hp.le) hx) hscale.le
      rw [map_smul, smul_eq_mul] at h
      simpa using (inv_mul_le_iff₀ hp).mp h
  exact le_antisymm (csSup_le ⟨ν x, hmem⟩ hupper) (le_csSup ⟨ν x, hupper⟩ hmem)
