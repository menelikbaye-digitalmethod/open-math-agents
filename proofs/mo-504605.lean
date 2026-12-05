import OMAStatements.S_mo_504605
import Mathlib

open OMA.S_mo_504605

private def line (a b t : I) : I :=
  ⟨(1 - t.val) * a.val + t.val * b.val, by
    have ha0 := a.property.1
    have ha1 := a.property.2
    have hb0 := b.property.1
    have hb1 := b.property.2
    have ht0 := t.property.1
    have ht1 := t.property.2
    change 0 ≤ (1 - t.val) * a.val + t.val * b.val ∧ _ ≤ 1
    have ht' : 0 ≤ 1 - t.val := sub_nonneg.mpr ht1
    constructor
    · exact add_nonneg (mul_nonneg ht' ha0) (mul_nonneg ht0 hb0)
    · calc
        _ ≤ (1 - t.val) * 1 + t.val * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left ha1 ht') (mul_le_mul_of_nonneg_left hb1 ht0)
        _ = 1 := by ring⟩

private theorem line_cont (a b : I) : Continuous (line a b) := by
  unfold line
  apply Continuous.subtype_mk
  fun_prop

private theorem line_mono {a b : I} (h : a ≤ b) : Monotone (line a b) := by
  intro s t hst
  change (1 - s.val) * a.val + s.val * b.val ≤ (1 - t.val) * a.val + t.val * b.val
  change a.val ≤ b.val at h
  change s.val ≤ t.val at hst
  nlinarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h)]

private theorem line_zero (a b : I) : line a b endpoint0 = a := by
  apply Subtype.ext
  simp [line, endpoint0]

private theorem line_one (a b : I) : line a b endpoint1 = b := by
  apply Subtype.ext
  simp [line, endpoint1]

private theorem reaches_iff (a b : Square) : Reaches a b ↔ a ≤ b := by
  constructor
  · rintro ⟨γ, ⟨_, hm⟩, h0, h1⟩
    rw [← h0, ← h1]
    apply hm
    change (0 : ℝ) ≤ 1
    norm_num
  · intro h
    refine ⟨fun t => (line a.1 b.1 t, line a.2 b.2 t), ⟨(line_cont _ _).prodMk (line_cont _ _), ?_⟩, ?_, ?_⟩
    · intro s t hst
      exact ⟨line_mono h.1 hst, line_mono h.2 hst⟩
    · simp [line_zero]
    · simp [line_one]

private theorem pres_mono {g : Square → Square}
    (hg : ∀ γ : I → Square, Directed γ → Directed (g ∘ γ)) : Monotone g := by
  intro a b hab
  obtain ⟨γ, hd, h0, h1⟩ := (reaches_iff a b).mpr hab
  exact (reaches_iff (g a) (g b)).mp ⟨g ∘ γ, hg γ hd, congrArg g h0, congrArg g h1⟩

theorem OMA.solution : type_of% @OMA.S_mo_504605.main := by
  refine ⟨reaches_iff, ?_⟩
  let p : Square := (⟨1 / 4, by norm_num⟩, OMA.S_mo_504605.midpoint)
  have hp : p ≠ OMA.S_mo_504605.center := by
    intro h
    have h' := congrArg (fun z : Square => z.1.val) h
    change (1 / 4 : ℝ) = 1 / 2 at h'
    norm_num at h'
  refine ⟨p, ?_, hp, ?_⟩
  · norm_num [OMA.S_mo_504605.interior, OMA.S_mo_504605.midpoint, p]
  · rintro ⟨f, hf, hg, hfix, hfp⟩
    let e : Square ≃o Square :=
      { toEquiv := f.toEquiv
        map_rel_iff' := by
          intro a b
          change f a ≤ f b ↔ a ≤ b
          constructor
          · intro h
            simpa using (pres_mono hg h)
          · intro h
            exact pres_mono hf h }
    let q : Square := (p.1, endpoint0)
    let r : Square := (endpoint0, p.2)
    have hq : e q = q := hfix q (Or.inr (Or.inr (Or.inl rfl)))
    have hr : e r = r := hfix r (Or.inl rfl)
    have hpjoin : q ⊔ r = p := by
      apply Prod.ext
      · change p.1 ⊔ endpoint0 = p.1
        exact sup_eq_left.mpr p.1.property.1
      · change endpoint0 ⊔ p.2 = p.2
        exact sup_eq_right.mpr p.2.property.1
    have he : e p = p := by
      calc
        e p = e (q ⊔ r) := congrArg e hpjoin.symm
        _ = e q ⊔ e r := e.map_sup q r
        _ = p := by rw [hq, hr, hpjoin]
    exact hp (he.symm.trans hfp)
