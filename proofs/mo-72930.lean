import OMAStatements.S_mo_72930

/- References:
Igor Belegradek and Tom Goodwillie, What is the normalizer of the circle in the diffeomorphism group of the 2-sphere?, 2011, https://mathoverflow.net/questions/72930
Hassler Whitney, Differentiable even functions, 1943, https://metaphor.ethz.ch/x/2025/hs/401-3005-00L/texts/classic/whitney_1943_even_fns.pdf
-/

open scoped ContDiff Manifold
open scoped Topology
open Filter MeasureTheory
open scoped intervalIntegral
open Set OMA.S_mo_72930

namespace Mo72930Proof

abbrev SD := S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2

theorem normSq (v : R3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

theorem memSphere (v : R3) :
    v ∈ Metric.sphere (0 : R3) 1 ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
  rw [normSq, one_pow]

theorem sphereSq (p : S2) : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 :=
  (memSphere _).mp p.2

theorem height_mem (p : S2) : p.1 2 ∈ Icc (-1 : ℝ) 1 := by
  have hh := sphereSq p
  constructor <;> by_contra! h
  · nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1), mul_pos (by linarith : 0 < -1 - p.1 2) (by linarith : 0 < 1 - p.1 2)]
  · nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1), mul_pos (by linarith : 0 < p.1 2 - 1) (by linarith : 0 < p.1 2 + 1)]

theorem sphere_ext {p q : S2} (h₀ : p.1 0 = q.1 0) (h₁ : p.1 1 = q.1 1)
    (h₂ : p.1 2 = q.1 2) : p = q := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

noncomputable def latitudePoint (z : ℝ) (hz : z ∈ Icc (-1) 1) : S2 :=
  ⟨mkR3 (Real.sqrt (1 - z ^ 2)) 0 z, by
    have hn : 0 ≤ 1 - z ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ 1 + z by linarith [hz.1])]
    apply (memSphere _).mpr
    change Real.sqrt (1 - z ^ 2) ^ 2 + 0 ^ 2 + z ^ 2 = 1
    nlinarith [Real.sq_sqrt hn]⟩

lemma eqOn_Icc_of_eqOn_Ioo {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc (-1) 1)) (hv : ContinuousOn v (Icc (-1) 1))
    (he : EqOn u v (Ioo (-1) 1)) :
    EqOn u v (Icc (-1) 1) := by
  intro z hz
  have hcl : closure (Ioo (-1 : ℝ) 1) = Icc (-1) 1 :=
    closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)
  have hI : Ioo (-1 : ℝ) 1 ⊆ Icc (-1) 1 := Ioo_subset_Icc_self
  let point : Icc (-1 : ℝ) 1 := ⟨z, hz⟩
  let int : Set (Icc (-1 : ℝ) 1) := Subtype.val ⁻¹' Ioo (-1) 1
  have himage : Subtype.val '' int = Ioo (-1) 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hI hx⟩, hx, rfl⟩
  have hmem : point ∈ closure int := by
    apply closure_subtype.mpr
    change z ∈ closure (Subtype.val '' int)
    rwa [himage, hcl]
  have hclosed : IsClosed {x : Icc (-1 : ℝ) 1 | u x = v x} :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hu)
      (continuousOn_iff_continuous_domRestrict.mp hv)
  have hsub : int ⊆ {x : Icc (-1 : ℝ) 1 | u x = v x} := fun x hx => he hx
  exact closure_minimal hsub hclosed hmem

theorem poleData_unique
    (a₁ b₁ ψ₁ a₂ b₂ ψ₂ : ℝ → ℝ) (g : S2 → S2)
    (h₁ : IsPoleFixingData a₁ b₁ ψ₁) (h₂ : IsPoleFixingData a₂ b₂ ψ₂)
    (hf₁ : HasFormula g a₁ b₁ ψ₁) (hf₂ : HasFormula g a₂ b₂ ψ₂) :
    ∀ z ∈ Icc (-1) 1, a₁ z = a₂ z ∧ b₁ z = b₂ z ∧ ψ₁ z = ψ₂ z := by
  have interior : ∀ z ∈ Ioo (-1) 1, a₁ z = a₂ z ∧ b₁ z = b₂ z := by
    intro z hz
    have hpos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.2 (by
      nlinarith [mul_pos (sub_pos.mpr hz.2) (show 0 < 1 + z by linarith [hz.1])])
    let p := latitudePoint z (Ioo_subset_Icc_self hz)
    obtain ⟨ha₁, hb₁, _⟩ := hf₁ p
    obtain ⟨ha₂, hb₂, _⟩ := hf₂ p
    change (g p : R3) 0 = a₁ z * Real.sqrt (1 - z ^ 2) - b₁ z * 0 at ha₁
    change (g p : R3) 0 = a₂ z * Real.sqrt (1 - z ^ 2) - b₂ z * 0 at ha₂
    change (g p : R3) 1 = b₁ z * Real.sqrt (1 - z ^ 2) + a₁ z * 0 at hb₁
    change (g p : R3) 1 = b₂ z * Real.sqrt (1 - z ^ 2) + a₂ z * 0 at hb₂
    simp only [mul_zero, sub_zero, add_zero] at ha₁ ha₂ hb₁ hb₂
    exact ⟨mul_right_cancel₀ hpos.ne' (ha₁.symm.trans ha₂),
      mul_right_cancel₀ hpos.ne' (hb₁.symm.trans hb₂)⟩
  intro z hz
  refine ⟨eqOn_Icc_of_eqOn_Ioo h₁.1.continuousOn h₂.1.continuousOn
    (fun w hw => (interior w hw).1) hz,
    eqOn_Icc_of_eqOn_Ioo h₁.2.1.continuousOn h₂.2.1.continuousOn
    (fun w hw => (interior w hw).2) hz, ?_⟩
  let p := latitudePoint z hz
  exact (hf₁ p).2.2.symm.trans (hf₂ p).2.2


theorem rot_coord (θ : ℝ) (p : S2) :
    (rot θ p).1 0 = p.1 0 * Real.cos θ - p.1 1 * Real.sin θ ∧
    (rot θ p).1 1 = p.1 0 * Real.sin θ + p.1 1 * Real.cos θ ∧
    (rot θ p).1 2 = p.1 2 := ⟨rfl, rfl, rfl⟩

theorem reflect_coord (ε δ : Bool) (p : S2) :
    (signReflect ε δ p).1 0 = p.1 0 ∧
    (signReflect ε δ p).1 1 = (if ε then -p.1 1 else p.1 1) ∧
    (signReflect ε δ p).1 2 = (if δ then -p.1 2 else p.1 2) := by
  cases ε <;> cases δ <;> exact ⟨rfl, rfl, rfl⟩

theorem reflect_sq (ε δ : Bool) (p : S2) :
    signReflect ε δ (signReflect ε δ p) = p := by
  obtain ⟨hx, hy, hz⟩ := reflect_coord ε δ p
  obtain ⟨hx', hy', hz'⟩ := reflect_coord ε δ (signReflect ε δ p)
  apply sphere_ext
  · exact hx'.trans hx
  · rw [hy', hy]
    cases ε <;> simp
  · rw [hz', hz]
    cases δ <;> simp

theorem reflect_rot (ε δ : Bool) (θ : ℝ) (p : S2) :
    signReflect ε δ (rot θ p) = rot (if ε then -θ else θ) (signReflect ε δ p) := by
  obtain ⟨hx, hy, hz⟩ := reflect_coord ε δ p
  obtain ⟨ha, hb, hc⟩ := reflect_coord ε δ (rot θ p)
  obtain ⟨h0, h1, h2⟩ := rot_coord θ p
  obtain ⟨h0', h1', h2'⟩ := rot_coord (if ε then -θ else θ) (signReflect ε δ p)
  apply sphere_ext
  · rw [ha, h0, h0', hx, hy]
    cases ε <;> simp [Real.cos_neg, Real.sin_neg]
  · rw [hb, h1, h1', hx, hy]
    cases ε <;> simp [Real.cos_neg, Real.sin_neg] <;> ring
  · rw [hc, h2, h2', hz]

theorem formula_commutes (g : S2 → S2) {a b ψ : ℝ → ℝ} (h : HasFormula g a b ψ)
    (θ : ℝ) (p : S2) : g (rot θ p) = rot θ (g p) := by
  obtain ⟨h0, h1, h2⟩ := rot_coord θ p
  obtain ⟨ha, hb, hc⟩ := h p
  obtain ⟨ha', hb', hc'⟩ := h (rot θ p)
  obtain ⟨h0', h1', h2'⟩ := rot_coord θ (g p)
  apply sphere_ext
  · rw [ha', h0', h0, h1, h2, ha, hb]
    ring
  · rw [hb', h1', h0, h1, h2, ha, hb]
    ring
  · rw [hc', h2', hc, h2]

theorem formula_signed_commutes (f : SD) {ε δ : Bool} {a b ψ : ℝ → ℝ}
    (h : HasFormula (f.trans (signReflect ε δ)) a b ψ) (θ : ℝ) (p : S2) :
    f (rot θ p) = rot (if ε then -θ else θ) (f p) := by
  apply (signReflect ε δ).injective
  have hh := formula_commutes (f.trans (signReflect ε δ)) h θ p
  change signReflect ε δ (f (rot θ p)) = rot θ (signReflect ε δ (f p)) at hh
  change signReflect ε δ (f (rot θ p)) = signReflect ε δ (rot (if ε then -θ else θ) (f p))
  rw [hh, reflect_rot]
  cases ε <;> simp

theorem formula_normalizes (f : SD) {ε δ : Bool} {a b ψ : ℝ → ℝ}
    (h : HasFormula (f.trans (signReflect ε δ)) a b ψ) : normalizesSO2 f := by
  have hf (θ : ℝ) : f.symm.trans ((rot θ).trans f) = rot (if ε then -θ else θ) := by
    apply Diffeomorph.ext
    intro p
    change f (rot θ (f.symm p)) = _
    rw [formula_signed_commutes f h, Diffeomorph.apply_symm_apply]
  ext q
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨_, (hf θ).symm⟩
  · rintro ⟨θ, rfl⟩
    refine ⟨if ε then -θ else θ, ?_⟩
    change f.symm.trans ((rot (if ε then -θ else θ)).trans f) = rot θ
    rw [hf]
    cases ε <;> simp

noncomputable def north : S2 := latitudePoint 1 (by norm_num)
noncomputable def equator : S2 := latitudePoint 0 (by norm_num)

theorem formula_sign_unique (f : SD) {s t : Bool × Bool}
    (hs : ∃ a b ψ : ℝ → ℝ, IsPoleFixingData a b ψ ∧
      HasFormula (f.trans (signReflect s.1 s.2)) a b ψ)
    (ht : ∃ a b ψ : ℝ → ℝ, IsPoleFixingData a b ψ ∧
      HasFormula (f.trans (signReflect t.1 t.2)) a b ψ) : s = t := by
  rcases hs with ⟨a, b, ψ, hψ, hs⟩
  rcases ht with ⟨c, d, φ, hφ, ht⟩
  apply Prod.ext
  · have h := (formula_signed_commutes f hs (Real.pi / 2) (f.symm equator)).symm.trans
      (formula_signed_commutes f ht (Real.pi / 2) (f.symm equator))
    rw [Diffeomorph.apply_symm_apply] at h
    have hy := congrArg (fun p : S2 => p.1 1) h
    rw [(rot_coord _ _).2.1, (rot_coord _ _).2.1] at hy
    have e0 : equator.1 0 = 1 := by change Real.sqrt (1 - (0 : ℝ)^2) = 1; norm_num
    have e1 : equator.1 1 = 0 := rfl
    rcases s with ⟨i, j⟩
    rcases t with ⟨k, l⟩
    cases i <;> cases k <;>
      simp [e0, e1, Real.sin_pi_div_two, Real.sin_neg] at hy ⊢ <;> norm_num at hy
  · have hs₁ := (hs north).2.2
    have ht₁ := (ht north).2.2
    change (signReflect s.1 s.2 (f north)).1 2 = ψ 1 at hs₁
    change (signReflect t.1 t.2 (f north)).1 2 = φ 1 at ht₁
    rw [(reflect_coord _ _ _).2.2, hψ.2.2.2.2.1] at hs₁
    rw [(reflect_coord _ _ _).2.2, hφ.2.2.2.2.1] at ht₁
    rcases s with ⟨i, j⟩
    rcases t with ⟨k, l⟩
    cases j <;> cases l <;> simp at hs₁ ht₁ ⊢ <;> linarith

theorem formula_map_unique (f g : SD) (ε δ : Bool) (a b ψ : ℝ → ℝ)
    (hf : HasFormula (f.trans (signReflect ε δ)) a b ψ)
    (hg : HasFormula (g.trans (signReflect ε δ)) a b ψ) : f = g := by
  apply Diffeomorph.ext
  intro p
  apply (signReflect ε δ).injective
  exact sphere_ext ((hf p).1.trans (hg p).1.symm)
    ((hf p).2.1.trans (hg p).2.1.symm) ((hf p).2.2.trans (hg p).2.2.symm)


abbrev heights : Set ℝ := Icc (-1) 1
theorem minusOneLtOne : (-1 : ℝ) < 1 := by norm_num

theorem smooth_mkR3_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Set E} {a b c : E → ℝ}
    (ha : ContDiffOn ℝ ∞ a u) (hb : ContDiffOn ℝ ∞ b u) (hc : ContDiffOn ℝ ∞ c u) :
    ContDiffOn ℝ ∞ (fun x => mkR3 (a x) (b x) (c x)) u := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp_contDiffOn
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem smooth_mkR3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun x => mkR3 (a x) (b x) (c x)) :=
  contDiffOn_univ.mp (smooth_mkR3_on ha.contDiffOn hb.contDiffOn hc.contDiffOn)

theorem smooth_coord (i : Fin 3) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p : S2 => p.1 i) := by
  have : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (EuclideanSpace.proj i).contDiff.contMDiff.comp (contMDiff_coe_sphere (n := 2))

theorem smooth_sphere_formula (g : S2 → S2) {a b ψ : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a heights) (hb : ContDiffOn ℝ ∞ b heights)
    (hψ : ContDiffOn ℝ ∞ ψ heights) (h : HasFormula g a b ψ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ g := by
  have : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let S : Set R3 := {v | v 2 ∈ heights}
  have coord (i : Fin 3) : ContDiffOn ℝ ∞ (fun v : R3 => v i) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn
  have hac := ha.comp (coord 2) (fun _ h => h)
  have hbc := hb.comp (coord 2) (fun _ h => h)
  have hψc := hψ.comp (coord 2) (fun _ h => h)
  have hxyz := smooth_mkR3_on ((hac.mul (coord 0)).sub (hbc.mul (coord 1)))
    ((hbc.mul (coord 0)).add (hac.mul (coord 1))) hψc
  have hm := contMDiffOn_iff_contDiffOn.mpr hxyz
  have hcomp := hm.comp ((contMDiff_coe_sphere (n := 2)).contMDiffOn (s := univ))
    (fun (p : S2) _ => height_mem p)
  have hval : ContMDiff (𝓡 2) 𝓘(ℝ, R3) ∞ (fun p : S2 => (g p).1) := by
    apply contMDiffOn_univ.mp
    apply hcomp.congr
    intro p hp
    obtain ⟨hx, hy, hz⟩ := h p
    ext i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  exact hval.codRestrict_sphere (fun p => (g p).2)

theorem height_mono {a b ψ : ℝ → ℝ}
    (h : IsPoleFixingData a b ψ) : StrictMonoOn ψ heights := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) h.2.2.1.continuousOn
  intro z hz
  rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz)]
  exact h.2.2.2.2.2.1 z (interior_subset hz)

theorem height_mapsTo {ψ : ℝ → ℝ} (h : StrictMonoOn ψ heights) (h₁ : ψ (-1) = -1)
    (h₂ : ψ 1 = 1) : MapsTo ψ heights heights := by
  intro x hx
  have l : (-1 : ℝ) ∈ heights := ⟨le_rfl, minusOneLtOne.le⟩
  have r : (1 : ℝ) ∈ heights := ⟨minusOneLtOne.le, le_rfl⟩
  have hl := h.monotoneOn l hx hx.1
  have hr := h.monotoneOn hx r hx.2
  exact ⟨h₁ ▸ hl, h₂ ▸ hr⟩

theorem height_denom_pos {a b ψ : ℝ → ℝ}
    (h : IsPoleFixingData a b ψ) (z : ℝ) (hz : z ∈ heights) :
    0 < a z ^ 2 + b z ^ 2 := by
  rcases h with ⟨ha, hb, hψ, hlo, hhi, hpos, hlen⟩
  have huid := uniqueDiffOn_Icc minusOneLtOne z hz
  have ID : HasDerivWithinAt id 1 heights z := (hasDerivAt_id z).hasDerivWithinAt
  have hderive {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q heights) :
      HasDerivWithinAt q (derivWithin q heights z) heights z :=
    ((hq z hz).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hl := (((hderive ha).pow 2).add ((hderive hb).pow 2)).mul
    ((hasDerivWithinAt_const z heights (1 : ℝ)).sub (ID.pow 2))
  have hr := (hasDerivWithinAt_const z heights (1 : ℝ)).sub ((hderive hψ).pow 2)
  have he := (hl.congr_of_mem (f₁ := fun x => 1 - ψ x ^ 2) (fun x hx => (hlen x hx).symm) hz).derivWithin huid
  change derivWithin ((fun _ : ℝ => (1 : ℝ)) - ψ ^ 2) heights z = _ at he
  rw [hr.derivWithin huid] at he
  have hv := hpos z hz
  rcases eq_or_lt_of_le hz.1 with e | e
  · subst z
    rw [hlo] at he
    norm_num [id] at he
    linarith
  rcases eq_or_lt_of_le hz.2 with e' | e'
  · subst z
    rw [hhi] at he
    norm_num [id] at he
    linarith
  have hm := height_mono ⟨ha, hb, hψ, hlo, hhi, hpos, hlen⟩
  have a₀ := hm (show (-1 : ℝ) ∈ heights from ⟨le_rfl, minusOneLtOne.le⟩) hz e
  have a₁ := hm hz (show (1 : ℝ) ∈ heights from ⟨minusOneLtOne.le, le_rfl⟩) e'
  rw [hlo] at a₀
  rw [hhi] at a₁
  have hp : 0 < 1 - ψ z ^ 2 := by nlinarith [mul_pos (sub_pos.mpr a₁) (by linarith : 0 < 1 + ψ z)]
  have hz' : 0 ≤ 1 - z ^ 2 := by nlinarith [mul_pos (sub_pos.mpr e') (by linarith : 0 < 1 + z)]
  rw [← hlen z hz] at hp
  by_contra! hneg
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hneg hz')) hp


noncomputable def sphereFormula {a b ψ : ℝ → ℝ}
    (h : ∀ z ∈ heights, (a z ^ 2 + b z ^ 2) * (1 - z ^ 2) = 1 - ψ z ^ 2)
    (p : S2) : S2 :=
  ⟨mkR3 (a (p.1 2) * p.1 0 - b (p.1 2) * p.1 1)
    (b (p.1 2) * p.1 0 + a (p.1 2) * p.1 1) (ψ (p.1 2)), by
      apply (memSphere _).mpr
      change (_ - _) ^ 2 + (_ + _) ^ 2 + ψ (p.1 2) ^ 2 = 1
      calc
        _ = (a (p.1 2) ^ 2 + b (p.1 2) ^ 2) * (p.1 0 ^ 2 + p.1 1 ^ 2) + ψ (p.1 2) ^ 2 := by ring
        _ = 1 := by
          have he : p.1 0 ^ 2 + p.1 1 ^ 2 = 1 - p.1 2 ^ 2 := by linarith [sphereSq p]
          rw [he, h _ (height_mem p)]
          ring⟩

theorem sphereFormula_spec {a b ψ : ℝ → ℝ}
    (h : ∀ z ∈ heights, (a z ^ 2 + b z ^ 2) * (1 - z ^ 2) = 1 - ψ z ^ 2) :
    HasFormula (sphereFormula h) a b ψ := fun _ => ⟨rfl, rfl, rfl⟩

theorem height_inverse {a b ψ : ℝ → ℝ} (h : IsPoleFixingData a b ψ) :
    ∃ φ : ℝ → ℝ, MapsTo ψ heights heights ∧ MapsTo φ heights heights ∧
      LeftInvOn φ ψ heights ∧ RightInvOn φ ψ heights ∧ ContDiffOn ℝ ∞ φ heights := by
  classical
  have hmono := height_mono h
  have h₁ := h.2.2.2.1
  have h₂ := h.2.2.2.2.1
  have hmaps := height_mapsTo hmono h₁ h₂
  let P : heights → heights := fun x => ⟨ψ x, hmaps x.2⟩
  have hP : Function.Bijective P := by
    constructor
    · intro x y e
      exact Subtype.ext (hmono.injOn x.2 y.2 (congrArg Subtype.val e))
    · intro y
      have hy := y.2
      have hy' : (y : ℝ) ∈ Icc (ψ (-1)) (ψ 1) := by rwa [h₁,h₂]
      obtain ⟨x, hx, he⟩ := intermediate_value_Icc minusOneLtOne.le h.2.2.1.continuousOn hy'
      exact ⟨⟨x,hx⟩, Subtype.ext he⟩
  let e := Equiv.ofBijective P hP
  let φ : ℝ → ℝ := fun x => if hx : x ∈ heights then (e.symm ⟨x,hx⟩).1 else 0
  have hφ {x : ℝ} (hx : x ∈ heights) : φ x = (e.symm ⟨x,hx⟩).1 := dif_pos hx
  have hfmap : MapsTo φ heights heights := fun x hx => hφ hx ▸ (e.symm ⟨x,hx⟩).2
  have hleft : LeftInvOn φ ψ heights := by
    intro x hx
    rw [hφ (hmaps hx)]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)
  have hright : RightInvOn φ ψ heights := by
    intro x hx
    rw [hφ hx]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
  refine ⟨φ, hmaps, hfmap, hleft, hright, ?_⟩
  have hco : Continuous e := (continuousOn_iff_continuous_domRestrict.mp h.2.2.1.continuousOn).subtype_mk _
  let : CompactSpace heights := isCompact_iff_compactSpace.mp isCompact_Icc
  let H := hco.homeoOfEquivCompactToT2
  have hcont : ContinuousOn φ heights := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert continuous_subtype_val.comp H.symm.continuous using 1
    ext x
    exact hφ x.2
  have hdiff := h.2.2.1
  have hpos := h.2.2.2.2.2.1
  have hder {x : ℝ} (hx : x ∈ heights) :
      HasDerivWithinAt φ (derivWithin ψ heights (φ x))⁻¹ heights x := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hp : Tendsto φ (𝓝[heights \ {x}] x) (𝓝[heights \ {φ x}] (φ x)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(hcont x hx).mono sdiff_subset, ?_⟩
      filter_upwards [eventually_mem_nhdsWithin (a := x) (s := heights \ {x})] with y hy
      refine ⟨hfmap hy.1, ?_⟩
      intro ee
      apply hy.2
      rw [mem_singleton_iff] at ee ⊢
      calc
        y = ψ (φ y) := (hright hy.1).symm
        _ = ψ (φ x) := congrArg ψ ee
        _ = x := hright hx
    have hdp := (((hdiff (φ x) (hfmap hx)).differentiableWithinAt (by simp)).hasDerivWithinAt)
    have hw := (hasDerivWithinAt_iff_tendsto_slope.mp hdp).comp hp
    refine (hw.inv₀ (hpos _ (hfmap hx)).ne').congr' ?_
    filter_upwards [eventually_mem_nhdsWithin (a := x) (s := heights \ {x})] with y hy
    change (slope ψ (φ x) (φ y))⁻¹ = slope φ x y
    simp [slope_def_field, hright hx, hright hy.1, inv_div]
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => simpa [contDiffOn_zero] using hcont
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc minusOneLtOne)]
    refine ⟨fun x hx => (hder hx).differentiableWithinAt, by simp, ?_⟩
    have hdInfty := hdiff.derivWithin (uniqueDiffOn_Icc minusOneLtOne)
      (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
    have hD := contDiffOn_infty.mp hdInfty n
    have hc := hD.comp ih hfmap
    apply (hc.inv (fun x hx => (hpos _ (hfmap hx)).ne')).congr
    intro x hx
    exact (hder hx).derivWithin (uniqueDiffOn_Icc minusOneLtOne x hx)


theorem inverse_matrix (a b x y : ℝ) (hd : a ^ 2 + b ^ 2 ≠ 0) :
    (a / (a ^ 2 + b ^ 2)) * (a*x-b*y) - (-b / (a ^ 2 + b ^ 2)) * (b*x+a*y) = x ∧
    (-b / (a ^ 2 + b ^ 2)) * (a*x-b*y) + (a / (a ^ 2 + b ^ 2)) * (b*x+a*y) = y := by
  constructor <;> field_simp <;> ring

theorem matrix_inverse (a b x y : ℝ) (hd : a ^ 2 + b ^ 2 ≠ 0) :
    a * ((a / (a ^ 2 + b ^ 2))*x-(-b / (a ^ 2 + b ^ 2))*y) -
      b * ((-b / (a ^ 2 + b ^ 2))*x+(a / (a ^ 2 + b ^ 2))*y) = x ∧
    b * ((a / (a ^ 2 + b ^ 2))*x-(-b / (a ^ 2 + b ^ 2))*y) +
      a * ((-b / (a ^ 2 + b ^ 2))*x+(a / (a ^ 2 + b ^ 2))*y) = y := by
  constructor <;> field_simp <;> ring

theorem formula_exists {a b ψ : ℝ → ℝ} (h : IsPoleFixingData a b ψ) :
    ∃ g : SD, HasFormula g a b ψ := by
  obtain ⟨φ, hm, hφm, hleft, hright, hφ⟩ := height_inverse h
  have hd := height_denom_pos h
  let q := fun z => a z ^ 2 + b z ^ 2
  let A := fun z => a (φ z) / q (φ z)
  let B := fun z => -b (φ z) / q (φ z)
  have hlen := h.2.2.2.2.2.2
  have hlen' (z : ℝ) (hz : z ∈ heights) :
      (A z ^ 2 + B z ^ 2) * (1 - z ^ 2) = 1 - φ z ^ 2 := by
    have hp : q (φ z) * (1 - φ z ^ 2) = 1 - z ^ 2 := by
      simpa only [hright hz] using hlen (φ z) (hφm hz)
    simp only [A, B, ← hp]
    have hne : q (φ z) ≠ 0 := (hd _ (hφm hz)).ne'
    have he : (a (φ z) / q (φ z)) ^ 2 + (-b (φ z) / q (φ z)) ^ 2 = 1 / q (φ z) := by
      field_simp [hne]
      unfold q
      ring
    rw [he]
    field_simp [hne]
  let g := sphereFormula hlen
  let k := sphereFormula hlen'
  have hg := sphereFormula_spec hlen
  have hk := sphereFormula_spec hlen'
  have hinvL (p : S2) : k (g p) = p := by
    obtain ⟨hx,hy,hz⟩ := hg p
    obtain ⟨hx',hy',hz'⟩ := hk (g p)
    have hzφ := hleft (height_mem p)
    have he := inverse_matrix (a (p.1 2)) (b (p.1 2)) (p.1 0) (p.1 1) (hd _ (height_mem p)).ne'
    apply sphere_ext
    · rw [hx', hz]; dsimp only [A, B]; rw [hzφ, hx, hy]
      exact he.1
    · rw [hy', hz]; dsimp only [A, B]; rw [hzφ, hx, hy]
      exact he.2
    · rw [hz', hz, hzφ]
  have hinvR (p : S2) : g (k p) = p := by
    obtain ⟨hx,hy,hz⟩ := hk p
    obtain ⟨hx',hy',hz'⟩ := hg (k p)
    have hzψ := hright (height_mem p)
    have he := matrix_inverse (a (φ (p.1 2))) (b (φ (p.1 2)))
      (p.1 0) (p.1 1) (hd _ (hφm (height_mem p))).ne'
    apply sphere_ext
    · rw [hx', hz, hx, hy]
      exact he.1
    · rw [hy', hz, hx, hy]
      exact he.2
    · rw [hz', hz, hzψ]
  have ha := h.1
  have hb := h.2.1
  have ha' := ha.comp hφ hφm
  have hb' := hb.comp hφ hφm
  have hq' := ((ha.pow 2).add (hb.pow 2)).comp hφ hφm
  have hden (x : ℝ) (hx : x ∈ heights) : q (φ x) ≠ 0 := (hd _ (hφm hx)).ne'
  have hg' := smooth_sphere_formula g ha hb h.2.2.1 hg
  have hk' := smooth_sphere_formula k (ha'.div hq' hden) (hb'.neg.div hq' hden) hφ hk
  exact ⟨⟨⟨g,k,hinvL,hinvR⟩,hg',hk'⟩, hg⟩

theorem signed_formula_exists (ε δ : Bool) {a b ψ : ℝ → ℝ}
    (h : IsPoleFixingData a b ψ) :
    ∃! f : SD, normalizesSO2 f ∧ HasFormula (f.trans (signReflect ε δ)) a b ψ := by
  obtain ⟨g,hg⟩ := formula_exists h
  let f := g.trans (signReflect ε δ)
  have hf : HasFormula (f.trans (signReflect ε δ)) a b ψ := by
    intro p
    have hval : (f.trans (signReflect ε δ)) p = g p := reflect_sq ε δ (g p)
    simpa only [hval] using hg p
  exact ⟨f, ⟨formula_normalizes f hf, hf⟩, fun g' hg' => formula_map_unique g' f ε δ a b ψ hg'.2 hf⟩

abbrev Plane := ℝ × ℝ

noncomputable def radSq (u : Plane) : ℝ := u.1 ^ 2 + u.2 ^ 2

theorem radSq0 (u : Plane) : 0 ≤ radSq u := by
  unfold radSq
  positivity

theorem radDen (u : Plane) : 1 + radSq u ≠ 0 := by linarith [radSq0 u]

noncomputable def poleChart (e : ℝ) (he : e ^ 2 = 1) (u : Plane) : S2 :=
  ⟨mkR3 (2*u.1/(1+radSq u)) (2*u.2/(1+radSq u)) (e*(1-radSq u)/(1+radSq u)), by
    apply (memSphere _).mpr
    change (2*u.1/(1+radSq u))^2 + (2*u.2/(1+radSq u))^2 +
      (e*(1-radSq u)/(1+radSq u))^2 = 1
    field_simp [radDen u]
    unfold radSq
    linear_combination (1 - (u.1 ^ 2 + u.2 ^ 2))^2 * he⟩

theorem chart_coord (e : ℝ) (he : e ^ 2 = 1) (u : Plane) :
    (poleChart e he u).1 0 = 2*u.1/(1+radSq u) ∧
    (poleChart e he u).1 1 = 2*u.2/(1+radSq u) ∧
    (poleChart e he u).1 2 = e*(1-radSq u)/(1+radSq u) := ⟨rfl,rfl,rfl⟩

theorem smooth_chart (e : ℝ) (he : e ^ 2 = 1) :
    ContMDiff 𝓘(ℝ, Plane) (𝓡 2) ∞ (poleChart e he) := by
  have : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hr : ContDiff ℝ ∞ radSq := (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  have hden := (contDiff_const (c := (1 : ℝ))).add hr
  have hx := ((contDiff_const (c := (2 : ℝ))).mul contDiff_fst).div hden radDen
  have hy := ((contDiff_const (c := (2 : ℝ))).mul contDiff_snd).div hden radDen
  have hz := ((contDiff_const (c := e)).mul ((contDiff_const (c := (1 : ℝ))).sub hr)).div hden radDen
  exact (smooth_mkR3 hx hy hz).contMDiff.codRestrict_sphere (fun u => (poleChart e he u).2)

noncomputable def chartBack (e : ℝ) (p : S2) : Plane :=
  (p.1 0 / (1 + e * p.1 2), p.1 1 / (1 + e * p.1 2))

theorem smooth_back (e : ℝ) {p : S2} (hp : 1 + e * p.1 2 ≠ 0) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, Plane) ∞ (chartBack e) p := by
  let G : R3 → Plane := fun v => (v 0 / (1 + e * v 2), v 1 / (1 + e * v 2))
  have coord (i : Fin 3) : ContDiff ℝ ∞ (fun v : R3 => v i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hd := (contDiff_const (c := (1 : ℝ))).add ((contDiff_const (c := e)).mul (coord 2))
  have hG : ContDiffAt ℝ ∞ G p.1 :=
    ((coord 0).contDiffAt.div hd.contDiffAt hp).prodMk ((coord 1).contDiffAt.div hd.contDiffAt hp)
  have : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (contMDiffAt_iff_contDiffAt.mpr hG).comp p ((contMDiff_coe_sphere (n := 2)) p)

theorem back_chart (e : ℝ) (he : e ^ 2 = 1) (u : Plane) :
    chartBack e (poleChart e he u) = u := by
  obtain ⟨h0,h1,h2⟩ := chart_coord e he u
  have hden : 1 + e * (poleChart e he u).1 2 = 2 / (1 + radSq u) := by
    rw [h2]
    field_simp [radDen u]
    linear_combination (1-radSq u) * he
  apply Prod.ext
  · change (poleChart e he u).1 0 / (1 + e * (poleChart e he u).1 2) = _
    rw [h0, hden]
    field_simp [radDen u]
  · change (poleChart e he u).1 1 / (1 + e * (poleChart e he u).1 2) = _
    rw [h1, hden]
    field_simp [radDen u]

theorem chart_back (e : ℝ) (he : e ^ 2 = 1) {p : S2} (hp : 1 + e * p.1 2 ≠ 0) :
    poleChart e he (chartBack e p) = p := by
  have hs := sphereSq p
  have hrad : radSq (chartBack e p) = (1 - e * p.1 2) / (1 + e * p.1 2) := by
    unfold radSq chartBack
    dsimp
    field_simp [hp]
    linear_combination hs + p.1 2 ^ 2 * he
  have hden : 1 + radSq (chartBack e p) = 2 / (1 + e * p.1 2) := by
    rw [hrad]
    field_simp [hp]
    ring
  obtain ⟨h0,h1,h2⟩ := chart_coord e he (chartBack e p)
  apply sphere_ext
  · rw [h0,hden]
    change 2 * (p.1 0 / _) / _ = _
    field_simp [hp]
  · rw [h1,hden]
    change 2 * (p.1 1 / _) / _ = _
    field_simp [hp]
  · rw [h2,hden,hrad]
    field_simp [hp]
    linear_combination 2 * p.1 2 * he

noncomputable def planeRot (θ : ℝ) : Plane →L[ℝ] Plane :=
  ((Real.cos θ • ContinuousLinearMap.fst ℝ ℝ ℝ) -
    (Real.sin θ • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
  ((Real.sin θ • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (Real.cos θ • ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem planeRot_coord (θ : ℝ) (u : Plane) :
    (planeRot θ u).1 = Real.cos θ * u.1 - Real.sin θ * u.2 ∧
    (planeRot θ u).2 = Real.sin θ * u.1 + Real.cos θ * u.2 := ⟨rfl,rfl⟩

theorem radSq_rot (θ : ℝ) (u : Plane) : radSq (planeRot θ u) = radSq u := by
  unfold radSq
  rw [(planeRot_coord _ _).1,(planeRot_coord _ _).2]
  linear_combination (u.1 ^ 2 + u.2 ^ 2) * Real.cos_sq_add_sin_sq θ

theorem chart_rot (e : ℝ) (he : e ^ 2 = 1) (θ : ℝ) (u : Plane) :
    poleChart e he (planeRot θ u) = rot θ (poleChart e he u) := by
  obtain ⟨h0,h1,h2⟩ := chart_coord e he u
  obtain ⟨h0',h1',h2'⟩ := chart_coord e he (planeRot θ u)
  obtain ⟨g0,g1,g2⟩ := rot_coord θ (poleChart e he u)
  have hh := radDen u
  apply sphere_ext
  · rw [h0',radSq_rot,(planeRot_coord _ _).1,g0,h0,h1]
    field_simp
  · rw [h1',radSq_rot,(planeRot_coord _ _).2,g1,h0,h1]
    field_simp
  · rw [h2',radSq_rot,g2,h2]

theorem back_rot (e : ℝ) (θ : ℝ) (p : S2) :
    chartBack e (rot θ p) = planeRot θ (chartBack e p) := by
  obtain ⟨h0,h1,h2⟩ := rot_coord θ p
  have h (x y c s d : ℝ) : (x*c-y*s)/d = c*(x/d)-s*(y/d) := by ring
  apply Prod.ext
  · change (rot θ p).1 0 / (1 + e * (rot θ p).1 2) = _
    rw [h0,h2,(planeRot_coord _ _).1]
    exact h _ _ _ _ _
  · change (rot θ p).1 1 / (1 + e * (rot θ p).1 2) = _
    rw [h1,h2,(planeRot_coord _ _).2]
    change (_ * _ + _ * _) / _ = _ * (_ / _) + _ * (_ / _)
    ring


def IsPole (p : S2) : Prop := p.1 0 = 0 ∧ p.1 1 = 0

theorem pole_sq {p : S2} (h : IsPole p) : (p.1 2)^2 = 1 := by
  simpa [h.1,h.2] using sphereSq p

theorem pole_fixed {p : S2} (h : IsPole p) (θ : ℝ) : rot θ p = p := by
  obtain ⟨h0,h1,h2⟩ := rot_coord θ p
  exact sphere_ext (by simp [h0,h.1,h.2]) (by simp [h1,h.1,h.2]) h2

theorem pole_of_fixed {p : S2} (h : rot Real.pi p = p) : IsPole p := by
  have hx := congrArg (fun p : S2 => p.1 0) h
  have hy := congrArg (fun p : S2 => p.1 1) h
  simp only [(rot_coord _ _).1, (rot_coord _ _).2.1, Real.cos_pi, Real.sin_pi] at hx hy
  exact ⟨by linarith, by linarith⟩

theorem normalizer_conj {f : SD} (hf : normalizesSO2 f) (θ : ℝ) :
    ∃ φ : ℝ, ∀ p : S2, f (rot θ p) = rot φ (f p) := by
  have hm : f.symm.trans ((rot θ).trans f) ∈ Set.range rot := by
    rw [← hf]
    exact ⟨θ,rfl⟩
  obtain ⟨φ,hφ⟩ := hm
  refine ⟨φ, fun p => ?_⟩
  have eql := congrArg (fun g : SD => g (f p)) hφ
  change rot φ (f p) = f (rot θ (f.symm (f p))) at eql
  simpa only [Diffeomorph.symm_apply_apply] using eql.symm

theorem normalizer_pole {f : SD} (hf : normalizesSO2 f) {p : S2} (hp : IsPole p) :
    IsPole (f p) := by
  have hm : rot Real.pi ∈ Set.range (fun θ => f.symm.trans ((rot θ).trans f)) := by
    rw [hf]
    exact ⟨_,rfl⟩
  obtain ⟨θ,hθ⟩ := hm
  have eql := congrArg (fun g : SD => g (f p)) hθ
  change f (rot θ (f.symm (f p))) = rot Real.pi (f p) at eql
  exact pole_of_fixed (by simpa only [Diffeomorph.symm_apply_apply, pole_fixed hp] using eql.symm)

theorem pole_chart_zero (e : ℝ) (he : e ^ 2 = 1) :
    IsPole (poleChart e he 0) ∧ (poleChart e he 0).1 2 = e := by
  obtain ⟨h0,h1,h2⟩ := chart_coord e he 0
  simp [radSq] at h0 h1 h2
  exact ⟨⟨h0,h1⟩,h2⟩

theorem plane_deriv (f : SD) (p : S2) (hp : IsPole p) (hq : IsPole (f p)) :
    ∃ L : Plane →L[ℝ] Plane, Function.Injective L ∧
      ∀ θ φ, (∀ p : S2, f (rot θ p) = rot φ (f p)) →
        ∀ u : Plane, L (planeRot θ u) = planeRot φ (L u) := by
  let e := p.1 2
  let d := (f p).1 2
  let C := poleChart e (pole_sq hp)
  let D := poleChart d (pole_sq hq)
  let F := chartBack d ∘ f ∘ C
  let G := chartBack e ∘ f.symm ∘ D
  have hC : C 0 = p := by
    obtain ⟨⟨h0,h1⟩,h2⟩ := pole_chart_zero e (pole_sq hp)
    exact sphere_ext (h0.trans hp.1.symm) (h1.trans hp.2.symm) h2
  have hD : D 0 = f p := by
    obtain ⟨⟨h0,h1⟩,h2⟩ := pole_chart_zero d (pole_sq hq)
    exact sphere_ext (h0.trans hq.1.symm) (h1.trans hq.2.symm) h2
  have hd : 1 + d * (f p).1 2 ≠ 0 := by
    change 1 + d*d ≠ 0
    nlinarith [sq_nonneg d]
  have he : 1 + e * p.1 2 ≠ 0 := by
    change 1 + e*e ≠ 0
    nlinarith [sq_nonneg e]
  have hF : ContDiffAt ℝ ∞ F 0 := by
    apply ContMDiffAt.contDiffAt
    apply ContMDiffAt.comp 0 _ ((f.contMDiff.comp (smooth_chart e (pole_sq hp))) 0)
    change ContMDiffAt _ _ _ (chartBack d) (f (C 0))
    rw [hC]
    exact smooth_back d hd
  have hG : ContDiffAt ℝ ∞ G 0 := by
    apply ContMDiffAt.contDiffAt
    apply ContMDiffAt.comp 0 _ ((f.symm.contMDiff.comp (smooth_chart d (pole_sq hq))) 0)
    change ContMDiffAt _ _ _ (chartBack e) (f.symm (D 0))
    rw [hD, Diffeomorph.symm_apply_apply]
    exact smooth_back e he
  have hF0 : F 0 = 0 := by
    change chartBack d (f (C 0)) = 0
    rw [hC]
    apply Prod.ext
    · change (f p).1 0 / _ = 0
      rw [hq.1, zero_div]
    · change (f p).1 1 / _ = 0
      rw [hq.2, zero_div]
  have hf' := (hF.differentiableAt (by simp)).hasFDerivAt
  have hg' := (hG.differentiableAt (by simp)).hasFDerivAt
  have ht : HasFDerivAt G (fderiv ℝ G 0) (F 0) := hF0.symm ▸ hg'
  have hcomp := ht.comp 0 hf'
  have hnear : ∀ᶠ u in 𝓝 (0 : Plane), 1 + d * (f (C u)).1 2 ≠ 0 := by
    have hcont : Continuous (fun u : Plane => 1 + d * (f (C u)).1 2) := continuous_const.add (continuous_const.mul
      ((smooth_coord 2).continuous.comp (f.continuous.comp (smooth_chart e (pole_sq hp)).continuous)))
    apply hcont.continuousAt.eventually_ne
    rwa [hC]
  have heq : id =ᶠ[𝓝 (0 : Plane)] G ∘ F := by
    filter_upwards [hnear] with u hu
    change u = chartBack e (f.symm (D (chartBack d (f (C u)))))
    rw [show D (chartBack d (f (C u))) = f (C u) from chart_back d (pole_sq hq) hu,
      Diffeomorph.symm_apply_apply]
    exact (back_chart e (pole_sq hp) u).symm
  have hu := (hcomp.congr_of_eventuallyEq heq).unique (hasFDerivAt_id (0 : Plane))
  refine ⟨fderiv ℝ F 0, fun u v huv => ?_, fun θ φ hθ u => ?_⟩
  · have eq := congrArg (fun A : Plane →L[ℝ] Plane => A u) hu
    have eq' := congrArg (fun A : Plane →L[ℝ] Plane => A v) hu
    change (fderiv ℝ G 0) ((fderiv ℝ F 0) u) = u at eq
    change (fderiv ℝ G 0) ((fderiv ℝ F 0) v) = v at eq'
    exact eq.symm.trans ((congrArg (fderiv ℝ G 0) huv).trans eq')
  · have eq : F ∘ planeRot θ = planeRot φ ∘ F := by
      funext u
      change chartBack d (f (C (planeRot θ u))) = planeRot φ (chartBack d (f (C u)))
      rw [show C (planeRot θ u) = rot θ (C u) from chart_rot e (pole_sq hp) θ u, hθ, back_rot]
    have hf'' : HasFDerivAt F (fderiv ℝ F 0) (planeRot θ 0) := by rwa [map_zero]
    have lhs := hf''.comp 0 (planeRot θ).hasFDerivAt
    have rhs := ((planeRot φ).hasFDerivAt (x := F 0)).comp 0 hf'
    rw [eq] at lhs
    exact congrArg (fun A : Plane →L[ℝ] Plane => A u) (lhs.unique rhs)


theorem plane_square_quarter (u : Plane) :
    planeRot (Real.pi/2) (planeRot (Real.pi/2) u) = -u := by
  apply Prod.ext <;> simp [(planeRot_coord _ _).1, (planeRot_coord _ _).2,
    Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem plane_rot_inj {θ φ : ℝ} {u : Plane} (hu : u ≠ 0)
    (h : planeRot θ u = planeRot φ u) :
    Real.cos θ = Real.cos φ ∧ Real.sin θ = Real.sin φ := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [(planeRot_coord _ _).1, (planeRot_coord _ _).2] at hx hy
  have hn : u.1^2 + u.2^2 ≠ 0 := by
    intro he
    apply hu
    exact Prod.ext (by change u.1 = 0; nlinarith [sq_nonneg u.2]) (by change u.2 = 0; nlinarith [sq_nonneg u.1])
  constructor
  · apply (mul_left_inj' hn).mp
    linear_combination u.1*hx + u.2*hy
  · apply (mul_left_inj' hn).mp
    linear_combination u.1*hy - u.2*hx

theorem plane_rot_square (θ : ℝ) (u : Plane) :
    planeRot θ (planeRot θ u) = planeRot (θ+θ) u := by
  apply Prod.ext <;> simp only [(planeRot_coord _ _).1, (planeRot_coord _ _).2,
    Real.cos_add, Real.sin_add] <;> ring

theorem normalizer_rotation_sign {f : SD} (hf : normalizesSO2 f) :
    ∃ ε : Bool, ∀ θ p, f (rot θ p) = rot (if ε then -θ else θ) (f p) := by
  have hnp : IsPole north := by
    constructor
    · change √(1 - (1 : ℝ)^2) = 0
      norm_num
    · rfl
  obtain ⟨L, hL, hd⟩ := plane_deriv f north hnp (normalizer_pole hf hnp)
  let u : Plane := (1,0)
  let w := L u
  have hw : w ≠ 0 := by
    intro e
    have en : u = 0 := hL (e.trans (map_zero L).symm)
    have e₁ : (1 : ℝ) = 0 := congrArg Prod.fst en
    norm_num at e₁
  obtain ⟨φ, hφ⟩ := normalizer_conj hf (Real.pi/2)
  have hsq : planeRot (φ+φ) w = planeRot Real.pi w := by
    rw [← plane_rot_square, ← hd _ _ hφ u, ← hd _ _ hφ (planeRot (Real.pi/2) u),
      plane_square_quarter, map_neg]
    apply Prod.ext <;> simp [(planeRot_coord _ _).1,(planeRot_coord _ _).2,Real.cos_pi,Real.sin_pi,w]
  have hcos := (plane_rot_inj hw hsq).1
  rw [Real.cos_add, Real.cos_pi] at hcos
  have hφc : Real.cos φ = 0 := by
    have hh : Real.cos φ ^ 2 = 0 := by
      nlinarith only [hcos, Real.cos_sq_add_sin_sq φ]
    exact (sq_eq_zero_iff).mp hh
  have hφs : Real.sin φ = -1 ∨ Real.sin φ = 1 := by
    have hh := Real.cos_sq_add_sin_sq φ
    rw [hφc] at hh
    have he : (Real.sin φ - 1) * (Real.sin φ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp he with h | h
    · right; linarith
    · left; linarith
  let ε : Bool := decide (Real.sin φ = -1)
  have hsin : Real.sin φ = if ε then -1 else 1 := by
    rcases hφs with h | h
    · simp [ε,h]
    · simp [ε,h]
  refine ⟨ε, fun θ p => ?_⟩
  obtain ⟨ψ,hψ⟩ := normalizer_conj hf θ
  have hcomb : planeRot θ u = Real.cos θ • u + Real.sin θ • planeRot (Real.pi/2) u := by
    apply Prod.ext <;> simp [u, (planeRot_coord _ _).1, (planeRot_coord _ _).2,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hwrot : planeRot ψ w = Real.cos θ • w + Real.sin θ • planeRot φ w := by
    change planeRot ψ (L u) = _
    rw [← hd _ _ hψ u, hcomb, map_add, map_smul, map_smul, hd _ _ hφ u]
  have ht : planeRot ψ w = planeRot (if ε then -θ else θ) w := by
    rw [hwrot]
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,(planeRot_coord _ _).1,(planeRot_coord _ _).2,hφc,hsin] <;>
      cases ε <;> simp [Real.cos_neg, Real.sin_neg] <;> ring
  obtain ⟨hc,hs⟩ := plane_rot_inj hw ht
  rw [hψ p]
  obtain ⟨x,y,z⟩ := rot_coord ψ (f p)
  obtain ⟨x',y',z'⟩ := rot_coord (if ε then -θ else θ) (f p)
  exact sphere_ext (by rw [x,x',hc,hs]) (by rw [y,y',hc,hs]) (z.trans z'.symm)

noncomputable def south : S2 := latitudePoint (-1) (by norm_num)

theorem isPole_north_south {p : S2} (hp : IsPole p) : p = north ∨ p = south := by
  have hn : north.1 0 = 0 := by change √(1 - (1 : ℝ)^2) = 0; norm_num
  have hs : south.1 0 = 0 := by change √(1 - (-1 : ℝ)^2) = 0; norm_num
  have hsq := pole_sq hp
  have hc : (p.1 2 - 1) * (p.1 2 + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hc with h | h
  · exact Or.inl (sphere_ext (hp.1.trans hn.symm) hp.2 (by change _ = (1 : ℝ); linarith))
  · exact Or.inr (sphere_ext (hp.1.trans hs.symm) hp.2 (by change _ = (-1 : ℝ); linarith))

theorem normalize_flags {f : SD} (hf : normalizesSO2 f) :
    ∃ ε δ : Bool, let g := f.trans (signReflect ε δ)
      g north = north ∧ g south = south ∧ ∀ θ p, g (rot θ p) = rot θ (g p) := by
  obtain ⟨ε, he⟩ := normalizer_rotation_sign hf
  have hn : IsPole north := ⟨by change √(1 - (1 : ℝ)^2) = 0; norm_num, rfl⟩
  have hs : IsPole south := ⟨by change √(1 - (-1 : ℝ)^2) = 0; norm_num, rfl⟩
  have hne : north ≠ south := by
    intro e
    have hh : (1 : ℝ) = -1 := congrArg (fun p : S2 => p.1 2) e
    norm_num at hh
  have hN := isPole_north_south (normalizer_pole hf hn)
  have hS := isPole_north_south (normalizer_pole hf hs)
  have hinj : f north ≠ f south := fun h => hne (f.injective h)
  have hcomm (δ : Bool) (θ : ℝ) (p : S2) :
      (f.trans (signReflect ε δ)) (rot θ p) = rot θ ((f.trans (signReflect ε δ)) p) := by
    change signReflect ε δ (f (rot θ p)) = rot θ (signReflect ε δ (f p))
    rw [he, reflect_rot]
    cases ε <;> simp
  rcases hN with hN | hN
  · have hS' := hS.resolve_left (fun heq => hinj (hN.trans heq.symm))
    refine ⟨ε, false, ?_, ?_, hcomm false⟩
    · change signReflect ε false (f north) = north
      rw [hN]
      exact sphere_ext (reflect_coord _ _ _).1 (by simp [(reflect_coord _ _ _).2.1, hn.2])
        ((reflect_coord _ _ _).2.2)
    · change signReflect ε false (f south) = south
      rw [hS']
      exact sphere_ext (reflect_coord _ _ _).1 (by simp [(reflect_coord _ _ _).2.1,hs.2])
        ((reflect_coord _ _ _).2.2)
  · have hS' := hS.resolve_right (fun heq => hinj (hN.trans heq.symm))
    refine ⟨ε, true, ?_, ?_, hcomm true⟩
    · change signReflect ε true (f north) = north
      rw [hN]
      apply sphere_ext
      · rw [(reflect_coord _ _ _).1, hs.1, hn.1]
      · simp [(reflect_coord _ _ _).2.1, hn.2, hs.2]
      · rw [(reflect_coord _ _ _).2.2]
        change -(-1 : ℝ) = 1
        norm_num
    · change signReflect ε true (f south) = south
      rw [hS']
      apply sphere_ext
      · rw [(reflect_coord _ _ _).1, hn.1, hs.1]
      · simp [(reflect_coord _ _ _).2.1, hn.2, hs.2]
      · exact (reflect_coord _ _ _).2.2

abbrev Sym (r : ℝ) := Ioo (-r) r
abbrev Pos (r : ℝ) := Ico 0 r
noncomputable abbrev unitMeasure := volume.restrict (Ioc (0 : ℝ) 1)

theorem mul_mem_sym {r x t : ℝ} (hx : x ∈ Sym r) (ht : t ∈ Icc (0 : ℝ) 1) :
    x * t ∈ Sym r := by
  rw [mem_Ioo] at hx ⊢
  rw [mem_Icc] at ht
  have hr : 0 < r := by linarith [hx.1, hx.2]
  rcases le_total 0 x with h | h
  · constructor
    · exact (neg_lt_zero.mpr hr).trans_le (mul_nonneg h ht.1)
    · exact (mul_le_of_le_one_right h ht.2).trans_lt hx.2
  · constructor
    · exact hx.1.trans_le (by nlinarith [mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr ht.2)])
    · exact (mul_nonpos_of_nonpos_of_nonneg h ht.1).trans_lt hr

theorem integral_hasDeriv {r : ℝ} {f w : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Sym r)) (hw : Continuous w)
    {x : ℝ} (hx : x ∈ Sym r) :
    HasDerivAt (fun x => ∫ t, w t * f (x*t) ∂unitMeasure)
      (∫ t, (w t * t) * deriv f (x*t) ∂unitMeasure) x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo x hx
  let K := Metric.closedBall x (ε / 2)
  have hK : K ⊆ Sym r := fun u hu => hball (Metric.mem_ball.mpr (lt_of_le_of_lt hu (by linarith)))
  have hxK : x ∈ K := Metric.mem_closedBall_self (by positivity)
  have hKn : K ∈ 𝓝 x := Metric.closedBall_mem_nhds x (by positivity)
  have hcd := hf.deriv_of_isOpen isOpen_Ioo (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  have hcont {g : ℝ → ℝ} (hg : ContinuousOn g (Sym r)) {v : ℝ → ℝ} (hv : Continuous v) {y : ℝ}
      (hy : y ∈ Sym r) : ContinuousOn (fun t => v t * g (y*t)) (Icc 0 1) :=
    hv.continuousOn.mul (hg.comp (continuous_const.mul continuous_id).continuousOn
      (fun t ht => mul_mem_sym hy ht))
  have hcomp : ContinuousOn (fun p : ℝ × ℝ => (w p.2 * p.2) * deriv f (p.1 * p.2))
      (K ×ˢ Icc 0 1) :=
    ((hw.comp continuous_snd).mul continuous_snd).continuousOn.mul
      (hcd.continuousOn.comp (continuous_fst.mul continuous_snd).continuousOn
        (fun p hp => mul_mem_sym (hK hp.1) hp.2))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x (ε / 2)).prod isCompact_Icc).exists_bound_of_continuousOn hcomp
  have hint {g : ℝ → ℝ} {v : ℝ → ℝ} (hg : ContinuousOn g (Sym r)) (hv : Continuous v)
      {y : ℝ} (hy : y ∈ Sym r) : Integrable (fun t => v t * g (y*t)) unitMeasure :=
    (ContinuousOn.integrableOn_compact isCompact_Icc (hcont hg hv hy)).mono_set Ioc_subset_Icc_self
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => w t * f (x*t)) (F' := fun x t => (w t * t) * deriv f (x*t))
    (bound := fun _ => C) hKn ?_ (hint hf.continuousOn hw hx)
    (hint hcd.continuousOn (hw.mul continuous_id) hx).aestronglyMeasurable
    ?_ (integrable_const C) ?_).2
  · filter_upwards [hKn] with y hy
    exact (hint hf.continuousOn hw (hK hy)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht y hy
    exact hC (y,t) ⟨hy, Ioc_subset_Icc_self ht⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht y hy
    have hfy := ((hf _ (mul_mem_sym (hK hy) (Ioc_subset_Icc_self ht))).contDiffAt
      (isOpen_Ioo.mem_nhds (mul_mem_sym (hK hy) (Ioc_subset_Icc_self ht)))).differentiableAt
      (by simp)
    simpa [Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using
      ((hfy.hasDerivAt.comp y ((hasDerivAt_id y).mul_const t)).const_mul (w t))

theorem integral_smooth {r : ℝ} {f w : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Sym r))
    (hw : Continuous w) :
    ContDiffOn ℝ ∞ (fun x => ∫ t, w t * f (x*t) ∂unitMeasure) (Sym r) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing f w with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (integral_hasDeriv hf hw hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun x hx => (integral_hasDeriv hf hw hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hcd := hf.deriv_of_isOpen isOpen_Ioo (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
    apply (ih hcd (hw.mul continuous_id)).congr
    intro x hx
    rw [derivWithin_of_isOpen isOpen_Ioo hx]
    exact (integral_hasDeriv hf hw hx).deriv

noncomputable def divideAtZero (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then deriv f 0 else f x / x

theorem divideAtZero_smooth {r : ℝ} {f : ℝ → ℝ} (hr : 0 < r) (hf : ContDiffOn ℝ ∞ f (Sym r))
    (hf0 : f 0 = 0) : ContDiffOn ℝ ∞ (divideAtZero f) (Sym r) := by
  have hg := hf.deriv_of_isOpen isOpen_Ioo (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  have hic := integral_smooth hg (continuous_const (y := (1 : ℝ)))
  apply hic.congr
  intro x hx
  simp only [one_mul, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  by_cases h : x = 0
  · simp [h, divideAtZero, intervalIntegral.integral_const]
  have hu : uIcc 0 x ⊆ Sym r := by
    intro y hy
    change min 0 x ≤ y ∧ y ≤ max 0 x at hy
    exact ⟨(lt_min (by linarith) hx.1).trans_le hy.1,
      hy.2.trans_lt (max_lt hr hx.2)⟩
  rw [divideAtZero, if_neg h, intervalIntegral.integral_comp_mul_left _ h, mul_zero, mul_one]
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun y hy => ((hf y (hu hy)).contDiffAt (isOpen_Ioo.mem_nhds (hu hy))).differentiableAt (by simp))
    ((hg.continuousOn.mono hu).intervalIntegrable)]
  rw [hf0, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]


theorem deriv_odd_of_even {r : ℝ} {f : ℝ → ℝ} (hf : ∀ x ∈ Sym r, f (-x) = f x)
    {x : ℝ} (hx : x ∈ Sym r) : deriv f (-x) = -deriv f x := by
  have he : (fun x => f (-x)) =ᶠ[𝓝 x] f := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact hf y hy
  have hd := he.deriv_eq
  rw [deriv_comp_neg] at hd
  linarith

theorem divide_odd_even {r : ℝ} {f : ℝ → ℝ} (hf : ∀ x ∈ Sym r, f (-x) = -f x)
    {x : ℝ} (hx : x ∈ Sym r) : divideAtZero f (-x) = divideAtZero f x := by
  by_cases h : x = 0
  · simp [h]
  · simp [divideAtZero, h, hf x hx]

theorem endpoint_hasDeriv {f g : ℝ → ℝ} {b : ℝ} (_hb : 0 < b)
    (hf : ContinuousOn f (Pos b)) (hg : ContinuousWithinAt g (Pos b) 0)
    (hd : ∀ x ∈ Ioo 0 b, HasDerivAt f (g x) x) :
    HasDerivWithinAt f (g 0) (Pos b) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rcases Metric.tendsto_nhdsWithin_nhds.mp hg ε hε with ⟨δ, hδ, hlim⟩
  refine ⟨δ, hδ, ?_⟩
  intro y hy hyδ
  have hy0 : 0 < y := lt_of_le_of_ne hy.1.1 (Ne.symm (by simpa using hy.2))
  have hyb : y < b := hy.1.2
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f g hy0
    (hf.mono (fun z hz => ⟨hz.1, hz.2.trans_lt hyb⟩))
    (fun x hx => hd x ⟨hx.1, hx.2.trans hyb⟩)
  have hcd : dist c 0 < δ := by
    rw [Real.dist_0_eq_abs, abs_of_pos hc.1]
    rw [Real.dist_0_eq_abs, abs_of_pos hy0] at hyδ
    exact hc.2.trans hyδ
  have hat := hlim (show c ∈ Pos b from ⟨hc.1.le, hc.2.trans hyb⟩) hcd
  rw [he] at hat
  simpa [slope, smul_eq_mul, div_eq_mul_inv, mul_comm] using hat

theorem sqrt_mem_sym {r y : ℝ} (hr : 0 < r) (hy : y ∈ Pos (r ^ 2)) :
    Real.sqrt y ∈ Sym r := by
  refine ⟨(neg_lt_zero.mpr hr).trans_le (Real.sqrt_nonneg _), ?_⟩
  exact (Real.sqrt_lt' hr).mpr hy.2

theorem smooth_even_sqrt {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Sym r)) (he : ∀ t ∈ Sym r, f (-t) = f t) :
    ContDiffOn ℝ ∞ (fun y => f (Real.sqrt y)) (Pos (r ^ 2)) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hf.continuousOn.comp Real.continuous_sqrt.continuousOn (fun _ => sqrt_mem_sym hr)
  | succ n ih =>
    let D := fun x => divideAtZero (deriv f) x / 2
    have hzero : deriv f 0 = 0 := by
      have hd := deriv_odd_of_even he (x := 0) ⟨by linarith, hr⟩
      rw [neg_zero] at hd
      linarith
    have hD : ContDiffOn ℝ ∞ D (Sym r) :=
      (divideAtZero_smooth hr
        (hf.deriv_of_isOpen isOpen_Ioo (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)) hzero).div_const _
    have hDe : ∀ t ∈ Sym r, D (-t) = D t := by
      intro t ht
      exact congrArg (· / 2) (divide_odd_even (fun _ hx => deriv_odd_of_even he hx) ht)
    have hin : ∀ y ∈ Ioo (0 : ℝ) (r ^ 2), HasDerivAt (fun y => f (Real.sqrt y))
        (D (Real.sqrt y)) y := by
      intro y hy
      have hys := sqrt_mem_sym hr ⟨hy.1.le, hy.2⟩
      have hd := ((hf _ hys).contDiffAt (isOpen_Ioo.mem_nhds hys)).differentiableAt (by simp)
      have hpos := Real.sqrt_pos_of_pos hy.1
      have hvalue : D (Real.sqrt y) = deriv f (Real.sqrt y) * (1 / (2 * Real.sqrt y)) := by
        simp [D, divideAtZero, hpos.ne', div_eq_mul_inv, mul_assoc]
      rw [hvalue]
      exact hd.hasDerivAt.comp y (Real.hasDerivAt_sqrt hy.1.ne')
    have hall : ∀ y ∈ Pos (r ^ 2), HasDerivWithinAt (fun y => f (Real.sqrt y))
        (D (Real.sqrt y)) (Pos (r ^ 2)) y := by
      intro y hy
      rcases eq_or_lt_of_le hy.1 with ee | h
      · subst y
        exact endpoint_hasDeriv (sq_pos_of_pos hr)
          (hf.continuousOn.comp Real.continuous_sqrt.continuousOn (fun _ => sqrt_mem_sym hr))
          ((hD.continuousOn.comp Real.continuous_sqrt.continuousOn
            (fun _ => sqrt_mem_sym hr)) 0 ⟨le_rfl, sq_pos_of_pos hr⟩) hin
      · exact (hin y ⟨h, hy.2⟩).hasDerivWithinAt
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 (r ^ 2))]
    refine ⟨fun y hy => (hall y hy).differentiableWithinAt, by simp, ?_⟩
    apply (ih hD hDe).congr
    intro y hy
    exact (hall y hy).derivWithin (uniqueDiffOn_Ico 0 (r ^ 2) y hy)


theorem unit_angle {c s : ℝ} (h : c^2+s^2=1) : ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have hc : -1 ≤ c ∧ c ≤ 1 := by
    constructor <;> by_contra! hh
    · nlinarith [mul_pos (show 0 < -1-c by linarith) (show 0 < 1-c by linarith), sq_nonneg s]
    · nlinarith [mul_pos (show 0 < c-1 by linarith) (show 0 < c+1 by linarith), sq_nonneg s]
  have hm : Real.sqrt (1-c^2) = |s| := by rw [show 1-c^2 = s^2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_total 0 s with hs | hs
  · exact ⟨Real.arccos c, Real.cos_arccos hc.1 hc.2, by rw [Real.sin_arccos, hm, abs_of_nonneg hs]⟩
  · exact ⟨-Real.arccos c, by rw [Real.cos_neg, Real.cos_arccos hc.1 hc.2],
      by rw [Real.sin_neg, Real.sin_arccos, hm, abs_of_nonpos hs, neg_neg]⟩

theorem orbit_latitude (p : S2) :
    ∃ θ : ℝ, rot θ (latitudePoint (p.1 2) (height_mem p)) = p := by
  let r := Real.sqrt (1 - p.1 2 ^ 2)
  have hxy : p.1 0 ^ 2 + p.1 1 ^ 2 = 1 - p.1 2 ^ 2 := by linarith [sphereSq p]
  have hrs : r * r = 1 - p.1 2 ^ 2 := Real.mul_self_sqrt (by rw [← hxy]; positivity)
  by_cases h : r = 0
  · have hx : p.1 0 = 0 := by nlinarith [sq_nonneg (p.1 1)]
    have hy : p.1 1 = 0 := by nlinarith [sq_nonneg (p.1 0)]
    refine ⟨0, sphere_ext ?_ ?_ rfl⟩
    · rw [(rot_coord _ _).1, hx]; change r * Real.cos 0 - 0 * Real.sin 0 = 0; rw [h]; ring
    · rw [(rot_coord _ _).2.1, hy]; change r * Real.sin 0 + 0 * Real.cos 0 = 0; rw [h]; ring
  · have hh : (p.1 0/r)^2+(p.1 1/r)^2=1 := by
      field_simp [h]
      nlinarith
    obtain ⟨θ, hc, hs⟩ := unit_angle hh
    refine ⟨θ, sphere_ext ?_ ?_ rfl⟩
    · rw [(rot_coord _ _).1,hc,hs]; change r * (p.1 0/r) - 0 * (p.1 1/r) = _; field_simp; ring
    · rw [(rot_coord _ _).2.1,hc,hs]; change r * (p.1 1/r) + 0 * (p.1 0/r) = _; field_simp <;> ring

noncomputable def meridian (e : ℝ) (he : e^2=1) (t : ℝ) : S2 := poleChart e he (t,0)

theorem smooth_meridian (e : ℝ) (he : e^2=1) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (meridian e he) :=
  (smooth_chart e he).comp ((contDiff_id.prodMk (contDiff_const (c := (0 : ℝ)))).contMDiff)

theorem meridian_neg (e : ℝ) (he : e^2=1) (t : ℝ) :
    meridian e he (-t) = rot Real.pi (meridian e he t) := by
  have h : planeRot Real.pi (t,0) = (-t,0) := by
    apply Prod.ext <;> simp [(planeRot_coord _ _).1,(planeRot_coord _ _).2,Real.cos_pi,Real.sin_pi]
  unfold meridian
  rw [← h]
  exact chart_rot e he Real.pi (t,0)

noncomputable def latParam (e z : ℝ) : ℝ := (1-e*z)/(1+e*z)

theorem latParam_nonneg (e : ℝ) (he : e = 1 ∨ e = -1) {z : ℝ} (hz : z ∈ heights) :
    0 ≤ latParam e z := by
  rcases he with rfl | rfl <;> unfold latParam <;> apply div_nonneg <;> linarith [hz.1,hz.2]

theorem meridian_latitude (e : ℝ) (he : e = 1 ∨ e = -1) (he' : e^2=1)
    (z : ℝ) (hz : z ∈ heights) (hd : 1 + e*z ≠ 0) :
    meridian e he' (Real.sqrt (latParam e z)) = latitudePoint z hz := by
  let u := Real.sqrt (latParam e z)
  have hu : u^2 = latParam e z := Real.sq_sqrt (latParam_nonneg e he hz)
  have hr : radSq (u,0) = latParam e z := by simp [radSq,hu]
  have hD : 1 + latParam e z = 2/(1+e*z) := by unfold latParam; field_simp; ring
  obtain ⟨h0,h1,h2⟩ := chart_coord e he' (u,0)
  change poleChart e he' (u,0) = _
  apply sphere_ext
  · rw [h0,hr]
    change 2*u/(1+latParam e z) = Real.sqrt (1-z^2)
    have hnon : 0 ≤ 1 - z^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ 1 + z by linarith [hz.1])]
    symm
    apply (Real.sqrt_eq_iff_mul_self_eq hnon (by positivity [latParam_nonneg e he hz, Real.sqrt_nonneg (latParam e z)])).mpr
    rw [← sq, div_pow, mul_pow, hu,hD]
    unfold latParam
    field_simp [hd]
    linear_combination z^2 * he'
  · rw [h1,hr]
    change 2*(0:ℝ)/_ = 0
    simp
  · rw [h2,hr,hD]
    change _ = z
    unfold latParam
    field_simp [hd]
    linear_combination 2*z*he'

theorem sqrt_descent_at {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (he : ∀ t, f (-t)=f t)
    {y : ℝ} (hy : 0 ≤ y) : ContDiffWithinAt ℝ ∞ (fun x => f (Real.sqrt x)) (Ici 0) y := by
  let r := y+1
  have hr : 0 < r := by dsimp [r]; linarith
  have hlt : y < r^2 := by dsimp [r]; nlinarith
  apply (smooth_even_sqrt hr hf.contDiffOn (fun t _ => he t) y ⟨hy,hlt⟩).mono_of_mem_nhdsWithin
  exact inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)

noncomputable def meridianValue (f : SD) (i : Fin 3) (e : ℝ) (he : e^2=1) (t : ℝ) :=
  (f (meridian e he t)).1 i

theorem meridianValue_smooth (f : SD) (i : Fin 3) (e : ℝ) (he : e^2=1) :
    ContDiff ℝ ∞ (meridianValue f i e he) :=
  contMDiff_iff_contDiff.mp ((smooth_coord i).comp (f.contMDiff.comp (smooth_meridian e he)))

noncomputable def poleDatum (f : SD) (i : Fin 3) (e : ℝ) (he : e^2=1) (z : ℝ) : ℝ :=
  if i = 2 then meridianValue f i e he (Real.sqrt (latParam e z))
  else (1 + latParam e z) / 2 * divideAtZero (meridianValue f i e he) (Real.sqrt (latParam e z))

theorem poleDatum_smooth (f : SD) (h : ∀ θ p, f (rot θ p) = rot θ (f p))
    (i : Fin 3) (e : ℝ) (he : e = 1 ∨ e = -1) (he' : e^2=1)
    {z : ℝ} (hz : z ∈ heights) (hd : 1+e*z ≠ 0) :
    ContDiffWithinAt ℝ ∞ (poleDatum f i e he') heights z := by
  let s : Set ℝ := heights ∩ {z | 1+e*z ≠ 0}
  have zs : z ∈ s := ⟨hz, hd⟩
  have hn : s ∈ 𝓝[heights] z := inter_mem_nhdsWithin _
    ((isOpen_ne_fun (f := fun z : ℝ => 1+e*z) (g := fun _ => 0) (by fun_prop) continuous_const).mem_nhds hd)
  suffices H : ContDiffWithinAt ℝ ∞ (poleDatum f i e he') s z from H.mono_of_mem_nhdsWithin hn
  have hparam : ContDiffAt ℝ ∞ (latParam e) z := by
    unfold latParam
    apply ContDiffAt.div <;> first | exact hd | fun_prop
  have hmaps : MapsTo (latParam e) s (Ici (0:ℝ)) := fun _ hx => latParam_nonneg e he hx.1
  let F := meridianValue f i e he'
  have hf : ContDiff ℝ ∞ F := meridianValue_smooth f i e he'
  have hsign (t : ℝ) : F (-t) = if i=2 then F t else -F t := by
    unfold F meridianValue
    rw [meridian_neg,h]
    fin_cases i <;> simp [(rot_coord _ _).1,(rot_coord _ _).2.1,(rot_coord _ _).2.2,Real.cos_pi,Real.sin_pi]
  change ContDiffWithinAt ℝ ∞ (fun x => poleDatum f i e he' x) s z
  by_cases hi : i=2
  · simp only [poleDatum, if_pos hi]
    have hs := sqrt_descent_at hf (fun t => by simpa [hi] using hsign t) (hmaps zs)
    exact hs.comp z hparam.contDiffWithinAt hmaps
  · simp only [poleDatum, if_neg hi]
    have hodd (t : ℝ) : F (-t) = -F t := by simpa [hi] using hsign t
    have hzero : F 0 = 0 := by have hh := hodd 0; rw [neg_zero] at hh; linarith
    have hdiv : ContDiff ℝ ∞ (divideAtZero F) := by
      apply contDiff_iff_contDiffAt.mpr
      intro t
      let r := |t|+1
      have ht : t ∈ Sym r := by dsimp [r]; exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      exact ((divideAtZero_smooth (show 0 < r by positivity) hf.contDiffOn hzero) t ht).contDiffAt
        (isOpen_Ioo.mem_nhds ht)
    have hev (t : ℝ) : divideAtZero F (-t) = divideAtZero F t := by
      by_cases ht : t=0 <;> simp [divideAtZero,ht,hodd t]
    have hh := (sqrt_descent_at hdiv hev (hmaps zs)).comp z hparam.contDiffWithinAt hmaps
    have hm : ContDiffAt ℝ ∞ (fun z => (1+latParam e z)/2) z := by fun_prop
    exact hm.contDiffWithinAt.mul hh


theorem poleDatum_spec (f : SD) (h : ∀ θ p, f (rot θ p) = rot θ (f p))
    (i : Fin 3) (e : ℝ) (he : e = 1 ∨ e = -1) (he' : e^2=1)
    (z : ℝ) (hz : z ∈ heights) (hd : 1+e*z ≠ 0) :
    (f (latitudePoint z hz)).1 i =
      if i=2 then poleDatum f i e he' z else poleDatum f i e he' z * Real.sqrt (1-z^2) := by
  have hm := meridian_latitude e he he' z hz hd
  rw [← hm]
  by_cases hi : i=2
  · simp [hi,poleDatum,meridianValue]
  simp only [hi, if_false, poleDatum]
  let t := Real.sqrt (latParam e z)
  have hc := (chart_coord e he' (t,0)).1
  have ha : Real.sqrt (1-z^2) = 2*t/(1+latParam e z) := by
    change (latitudePoint z hz).1 0 = _
    rw [← hm]
    change (poleChart e he' (t,0)).1 0 = _
    rw [hc]
    simp [radSq,t,Real.sq_sqrt (latParam_nonneg e he hz)]
  rw [ha]
  by_cases ht : t = 0
  · have hfixed : rot Real.pi (f (meridian e he' t)) = f (meridian e he' t) := by
      rw [← h, ← meridian_neg, ht, neg_zero]
    have hp := pole_of_fixed hfixed
    have hv : (f (meridian e he' t)).1 i = 0 := by
      fin_cases i
      · exact hp.1
      · exact hp.2
      · exact False.elim (hi rfl)
    change (f (meridian e he' t)).1 i = _ * (2*t/(1+latParam e z))
    rw [hv,ht]
    ring
  change meridianValue f i e he' t = (1+latParam e z)/2 *
    divideAtZero (meridianValue f i e he') t * (2*t/(1+latParam e z))
  rw [divideAtZero, if_neg ht]
  have hden : 1+latParam e z ≠ 0 := by linarith [latParam_nonneg e he hz]
  field_simp

noncomputable def datum (f : SD) (i : Fin 3) (z : ℝ) : ℝ :=
  if 0 ≤ z then poleDatum f i 1 (by norm_num) z else poleDatum f i (-1) (by norm_num) z

theorem datum_eq (f : SD) (h : ∀ θ p, f (rot θ p) = rot θ (f p))
    (i : Fin 3) (e : ℝ) (he : e = 1 ∨ e = -1) (he' : e^2=1)
    (z : ℝ) (hz : z ∈ heights) (hd : 1+e*z ≠ 0) :
    datum f i z = poleDatum f i e he' z := by
  have compareBoth (hpos : 1+(1:ℝ)*z ≠ 0) (hneg : 1+(-1:ℝ)*z ≠ 0) :
      poleDatum f i 1 (by norm_num) z = poleDatum f i (-1) (by norm_num) z := by
    have hp := poleDatum_spec f h i 1 (Or.inl rfl) (by norm_num) z hz hpos
    have hn := poleDatum_spec f h i (-1) (Or.inr rfl) (by norm_num) z hz hneg
    by_cases hi : i=2
    · simpa [hi] using hp.symm.trans hn
    · simp only [hi, if_false] at hp hn
      have hr : 0 < Real.sqrt (1-z^2) := by
        apply Real.sqrt_pos.2
        have h₀ : 0 < 1+z := by
          have hzz : 0 ≤ 1+z := by linarith [hz.1]
          refine lt_of_le_of_ne hzz ?_
          simpa using Ne.symm hpos
        have h₁ : 0 < 1-z := by
          have hzz : 0 ≤ 1-z := by linarith [hz.2]
          refine lt_of_le_of_ne hzz ?_
          simpa [sub_eq_add_neg] using Ne.symm hneg
        nlinarith [mul_pos h₀ h₁]
      exact mul_right_cancel₀ hr.ne' (hp.symm.trans hn)
  rcases he with rfl | rfl
  · by_cases hc : 0 ≤ z
    · simp [datum,hc]
    · rw [datum, if_neg hc]
      exact (compareBoth hd (by linarith)).symm
  · by_cases hc : 0 ≤ z
    · rw [datum, if_pos hc]
      exact compareBoth (by linarith) hd
    · simp [datum,hc]

theorem datum_smooth (f : SD) (h : ∀ θ p, f (rot θ p) = rot θ (f p)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (datum f i) heights := by
  intro z hz
  let e : ℝ := if 0 ≤ z then 1 else -1
  have he : e=1 ∨ e = -1 := by unfold e; split <;> simp
  have he' : e^2=1 := by rcases he with h | h <;> rw [h] <;> norm_num
  have hd : 1+e*z ≠ 0 := by unfold e; split <;> linarith
  apply (poleDatum_smooth f h i e he he' hz hd).congr_of_eventuallyEq _ (datum_eq f h i e he he' z hz hd)
  have hc : ContinuousAt (fun x : ℝ => 1+e*x) z := by fun_prop
  filter_upwards [eventually_mem_nhdsWithin (a := z) (s := heights),
    mem_nhdsWithin_of_mem_nhds (hc.eventually_ne hd)] with y hy hyd
  exact datum_eq f h i e he he' y hy hyd

theorem datum_formula (f : SD) (h : ∀ θ p, f (rot θ p) = rot θ (f p)) :
    HasFormula f (datum f 0) (datum f 1) (datum f 2) := by
  intro p
  let z := p.1 2
  let q := latitudePoint z (height_mem p)
  let r := Real.sqrt (1-z^2)
  let e : ℝ := if 0 ≤ z then 1 else -1
  have he : e=1 ∨ e = -1 := by unfold e; split <;> simp
  have he' : e^2=1 := by rcases he with h | h <;> rw [h] <;> norm_num
  have hd : 1+e*z ≠ 0 := by unfold e; split <;> linarith
  have hsp (i : Fin 3) := poleDatum_spec f h i e he he' z (height_mem p) hd
  have hs (i : Fin 3) := datum_eq f h i e he he' z (height_mem p) hd
  have h0 : (f q).1 0 = datum f 0 z * r := by rw [hs]; simpa using hsp 0
  have h1 : (f q).1 1 = datum f 1 z * r := by rw [hs]; simpa using hsp 1
  have h2 : (f q).1 2 = datum f 2 z := by rw [hs]; simpa using hsp 2
  obtain ⟨θ, ht⟩ := orbit_latitude p
  change rot θ q = p at ht
  have hx : p.1 0 = r * Real.cos θ := by
    rw [← ht, (rot_coord _ _).1]
    change r*Real.cos θ - 0*Real.sin θ = _
    ring
  have hy : p.1 1 = r * Real.sin θ := by
    rw [← ht, (rot_coord _ _).2.1]
    change r*Real.sin θ + 0*Real.cos θ = _
    ring
  have hf : f p = rot θ (f q) := by rw [← ht, h]
  change (f p).1 0 = datum f 0 z * p.1 0 - datum f 1 z * p.1 1 ∧
    (f p).1 1 = datum f 1 z * p.1 0 + datum f 0 z * p.1 1 ∧
    (f p).1 2 = datum f 2 z
  rw [hx,hy,hf,(rot_coord _ _).1,(rot_coord _ _).2.1,(rot_coord _ _).2.2,h0,h1,h2]
  constructor
  · ring
  exact ⟨by ring,rfl⟩


theorem equivariant_has_data (f : SD) (hn : f north = north) (hs : f south = south)
    (h : ∀ θ p, f (rot θ p) = rot θ (f p)) :
    ∃ a b ψ : ℝ → ℝ, IsPoleFixingData a b ψ ∧ HasFormula f a b ψ := by
  let a := datum f 0
  let b := datum f 1
  let ψ := datum f 2
  let φ := datum f.symm 2
  have hf : HasFormula f a b ψ := datum_formula f h
  have hc (θ : ℝ) (p : S2) : f.symm (rot θ p) = rot θ (f.symm p) := by
    apply f.injective
    change f (f.symm (rot θ p)) = f (rot θ (f.symm p))
    rw [h, Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply]
  have hg : HasFormula f.symm (datum f.symm 0) (datum f.symm 1) φ := datum_formula f.symm hc
  have hsm := datum_smooth f h 2
  have hφ := datum_smooth f.symm hc 2
  have hm : MapsTo ψ heights heights := by
    intro z hz
    let p := latitudePoint z hz
    have e := (hf p).2.2
    change (f p).1 2 = ψ z at e
    exact e ▸ height_mem (f p)
  have hl : LeftInvOn φ ψ heights := by
    intro z hz
    let p := latitudePoint z hz
    have e := (hf p).2.2
    have e' := (hg (f p)).2.2
    change (f p).1 2 = ψ z at e
    change (f.symm (f p)).1 2 = φ ((f p).1 2) at e'
    rw [Diffeomorph.symm_apply_apply, e] at e'
    exact e'.symm
  have h₁ : ψ (-1) = -1 := by
    have e := (hf south).2.2
    change (f south).1 2 = ψ (-1) at e
    rw [hs] at e
    exact e.symm
  have h₂ : ψ 1 = 1 := by
    have e := (hf north).2.2
    change (f north).1 2 = ψ 1 at e
    rw [hn] at e
    exact e.symm
  have hmono : MonotoneOn ψ heights := by
    intro x hx y hy hxy
    by_contra! hlt
    have hm₁ := (hm hy).1
    have hmem : ψ y ∈ Icc (ψ (-1)) (ψ x) := ⟨h₁.symm ▸ hm₁, hlt.le⟩
    have hsub : Icc (-1) x ⊆ heights := fun _ hz => ⟨hz.1,hz.2.trans hx.2⟩
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc hx.1 (hsm.continuousOn.mono hsub) hmem
    have eq := hl.injOn (hsub hz) hy he
    have hstrict : x < y := lt_of_le_of_ne hxy (fun e => (lt_irrefl _) (e ▸ hlt))
    exact (not_lt_of_ge hz.2) (eq ▸ hstrict)
  refine ⟨a,b,ψ,⟨datum_smooth f h 0,datum_smooth f h 1,hsm,h₁,h₂,?_,?_⟩,hf⟩
  · intro z hz
    have hd := ((hsm z hz).differentiableWithinAt (by simp)).hasDerivWithinAt
    have hd' := ((hφ (ψ z) (hm hz)).differentiableWithinAt (by simp)).hasDerivWithinAt
    have hcomp := (hd'.comp z hd hm).congr_of_mem (f₁ := id) (fun _ hz => (hl hz).symm) hz
    have he := hcomp.derivWithin (uniqueDiffOn_Icc minusOneLtOne z hz)
    rw [((hasDerivAt_id z).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc minusOneLtOne z hz)] at he
    exact lt_of_le_of_ne (hmono.derivWithin_nonneg : 0 ≤ derivWithin ψ heights z)
      (fun eq => by change 0 = derivWithin ψ heights z at eq; rw [← eq, mul_zero] at he; norm_num at he)
  · intro z hz
    let p := latitudePoint z hz
    have he := sphereSq (f p)
    obtain ⟨hx,hy,hz'⟩ := hf p
    change (f p).1 0 = a z * √(1-z^2) - b z * 0 at hx
    change (f p).1 1 = b z * √(1-z^2) + a z * 0 at hy
    change (f p).1 2 = ψ z at hz'
    rw [hx,hy,hz',mul_zero,sub_zero,mul_zero,add_zero,mul_pow,mul_pow] at he
    have hp : 0 ≤ 1-z^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ 1+z by linarith [hz.1])]
    rw [Real.sq_sqrt hp] at he
    linarith [show (a z^2+b z^2)*(1-z^2) = a z^2*(1-z^2)+b z^2*(1-z^2) by ring]


end Mo72930Proof

open Mo72930Proof in
theorem OMA.solution : type_of% @OMA.S_mo_72930.main := by
  refine ⟨?_, fun ε δ _ _ _ h => signed_formula_exists ε δ h, poleData_unique⟩
  intro f
  constructor
  · intro hf
    obtain ⟨ε, δ, hn, hs, hc⟩ := normalize_flags hf
    have hex := equivariant_has_data (f.trans (signReflect ε δ)) hn hs hc
    exact ⟨⟨ε, δ⟩, hex, fun _ ht => formula_sign_unique f ht hex⟩
  · rintro ⟨⟨ε, δ⟩, ⟨a, b, ψ, hd, h⟩, _⟩
    exact formula_normalizes f h
