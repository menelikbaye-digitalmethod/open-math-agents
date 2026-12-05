import OMAStatements.S_mo_310981

open OMA.S_mo_310981

private theorem center_spec (w : Point → ℝ) (p q r : Point) (h : cross p q r ≠ 0)
    (o : Point) : o = weightedCenter w p q r ↔
      powerDistance w o p = powerDistance w o q ∧
      powerDistance w o p = powerDistance w o r := by
  have hn : 2 * cross p q r ≠ 0 := mul_ne_zero (by norm_num) h
  have hcalc (a b : Point) :
      powerDistance w o a = powerDistance w o b ↔
        2 * ((b.1-a.1)*o.1 + (b.2-a.2)*o.2) = sqNorm b - w b - (sqNorm a - w a) := by
    unfold powerDistance sqNorm
    constructor <;> intro H <;> linarith only [H]
  rw [hcalc p q, hcalc p r, Prod.ext_iff]
  dsimp only [weightedCenter]
  constructor
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂]
    constructor <;> field_simp [hn] <;> unfold cross <;> ring
  · rintro ⟨h₁,h₂⟩
    constructor <;> apply (eq_div_iff hn).mpr <;> unfold cross
    · linear_combination (r.2-p.2) * h₁ - (q.2-p.2) * h₂
    · linear_combination (q.1-p.1) * h₂ - (r.1-p.1) * h₁

private theorem power_change (w : Point → ℝ) (p q r o : Point) (t : ℝ) :
    powerDistance w (line o (outerNormal p q) t) r -
      powerDistance w (line o (outerNormal p q) t) p =
    powerDistance w o r - powerDistance w o p + 2 * t * cross p q r := by
  unfold powerDistance line outerNormal cross
  dsimp
  ring

private theorem point_on_bisector (w : Point → ℝ) (p q o z : Point) (hpq : p ≠ q)
    (h₁ : powerDistance w o p = powerDistance w o q)
    (h₂ : powerDistance w z p = powerDistance w z q) :
    ∃ t, z = line o (outerNormal p q) t := by
  have hbar : (q.1-p.1)*(z.1-o.1) = -(q.2-p.2)*(z.2-o.2) := by
    unfold powerDistance at h₁ h₂
    linear_combination (h₂ - h₁) / 2
  by_cases hy : q.2 = p.2
  · have hx : p.1 - q.1 ≠ 0 := by
      intro hx
      exact hpq (Prod.ext (sub_eq_zero.mp hx) hy.symm)
    have hz : z.1 = o.1 := by
      rw [hy, sub_self, neg_zero, zero_mul] at hbar
      exact sub_eq_zero.mp ((mul_eq_zero.mp hbar).resolve_left (fun h ↦ hx (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)))
    refine ⟨(z.2-o.2)/(p.1-q.1), ?_⟩
    apply Prod.ext
    · simpa [line, outerNormal, hy] using hz
    · dsimp [line, outerNormal]
      field_simp
      ring
  · have hn : q.2-p.2 ≠ 0 := sub_ne_zero.mpr hy
    refine ⟨(z.1-o.1)/(q.2-p.2), ?_⟩
    apply Prod.ext
    · dsimp [line, outerNormal]
      field_simp
      ring
    · dsimp [line, outerNormal]
      field_simp
      linear_combination hbar

private theorem ray_spec (P : Set Point) (w : Point → ℝ) (p q o : Point) (hpq : p ≠ q)
    (h0 : o ∈ dualEdge P w p q) (hside : ∀ r ∈ P, 0 ≤ cross p q r)
    (hstrict : ∃ r ∈ P, 0 < cross p q r ∧ powerDistance w o p = powerDistance w o r) :
    dualEdge P w p q = line o (outerNormal p q) '' Set.Ici 0 := by
  ext z
  constructor
  · intro hz
    obtain ⟨t, rfl⟩ := point_on_bisector w p q o z hpq h0.1 hz.1
    refine ⟨t, ?_, rfl⟩
    obtain ⟨r, hr, hc, hw⟩ := hstrict
    have H := hz.2 r hr
    rw [← sub_nonneg, power_change, ← hw, sub_self, zero_add] at H
    change 0 ≤ t
    linarith only [nonneg_of_mul_nonneg_left H hc]
  · rintro ⟨t, ht, rfl⟩
    have ht' : 0 ≤ t := ht
    constructor
    · have h := power_change w p q q o t
      simp only [← h0.1, sub_self, cross] at h
      linarith only [h]
    · intro r hr
      rw [← sub_nonneg, power_change]
      exact add_nonneg (sub_nonneg.mpr (h0.2 r hr))
        (mul_nonneg (by positivity) (hside r hr))

private theorem side_from_ray (P : Set Point) (w : Point → ℝ) (p q o : Point)
    (h : ∀ t : ℝ, 0 ≤ t → line o (outerNormal p q) t ∈ dualEdge P w p q)
    (r : Point) (hr : r ∈ P) : 0 ≤ cross p q r := by
  by_contra! hneg
  let d := powerDistance w o r - powerDistance w o p
  have hd : 0 ≤ d := by
    have H := (h 0 le_rfl).2 r hr
    exact sub_nonneg.mpr (by simpa [line] using H)
  let a := -(2 * cross p q r)
  have ha : 0 < a := by dsimp [a]; linarith
  let t := (d+1)/a
  have ht : 0 ≤ t := div_nonneg (by linarith) ha.le
  have hta : t * a = d+1 := div_mul_cancel₀ _ ha.ne'
  have H := (h t ht).2 r hr
  rw [← sub_nonneg, power_change] at H
  change 0 ≤ d + 2*t*cross p q r at H
  dsimp [a] at hta
  nlinarith only [H, hta]

private theorem slab_spec (o d l u t : ℝ) (h : l ≤ u) :
    t ∈ slab o d l u ↔ l ≤ o+t*d ∧ o+t*d ≤ u := by
  rcases lt_trichotomy d 0 with hd | hd | hd
  · have he : (u-o)/d ≤ (l-o)/d := div_le_div_of_nonpos_of_le hd.le (sub_le_sub_right h _)
    simp only [slab, if_neg hd.ne, min_eq_right he, max_eq_left he, Set.mem_Icc]
    rw [div_le_iff_of_neg hd, le_div_iff_of_neg hd]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  · subst d
    by_cases h₀ : l ≤ o ∧ o ≤ u <;> simp [slab, h₀]
  · have he : (l-o)/d ≤ (u-o)/d := div_le_div_of_nonneg_right (sub_le_sub_right h _) hd.le
    simp only [slab, if_neg hd.ne', min_eq_left he, max_eq_right he, Set.mem_Icc]
    rw [div_le_iff₀ hd, le_div_iff₀ hd]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

private theorem side_spec (o d l u t : ℝ) :
    t ∈ sideTimes o d l u ↔ o+t*d = l ∨ o+t*d = u := by
  by_cases hd : d = 0
  · subst d
    by_cases h₀ : o = l ∨ o = u <;> simp [sideTimes, h₀]
  · simp only [sideTimes, hd, if_false, Set.mem_ofPred_eq, eq_div_iff hd]
    constructor <;> rintro (h₁ | h₂)
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith

theorem OMA.solution : type_of% @OMA.S_mo_310981.main := by
  refine ⟨center_spec, ray_spec, side_from_ray, ?_, ?_⟩
  · intro o d l u h1 h2
    have hclip (t : ℝ) : t ∈ clipped o d l u ↔ 0 ≤ t ∧ inBox l u (line o d t) := by
      simp only [clipped, Set.mem_inter_iff, Set.mem_Ici, slab_spec _ _ _ _ _ h1,
        slab_spec _ _ _ _ _ h2, inBox, line]
      tauto
    refine ⟨hclip, fun t ↦ ?_⟩
    simp only [boundaryTimes, Set.mem_inter_iff, hclip, Set.mem_union, side_spec,
      onBoxBoundary, line]
    tauto
  · intro w m p r
    unfold powerDistance sqNorm
    constructor <;> intro h <;> linear_combination h
