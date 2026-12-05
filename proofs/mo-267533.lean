import OMAStatements.S_mo_267533
import Mathlib

namespace OMA.S_mo_267533
open Set Filter Topology

lemma key (F : ℝ × ℝ → ℝ) (ε δ m : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hm : 0 < m)
    (hF : ContDiff ℝ 1 F) (h0 : F (0,0) = 0)
    (hb : ∀ x, |x| < ε → |F (x, 0)| < m * δ)
    (hd : ∀ x y, |x| < ε → |y| ≤ δ → m ≤ partialY F x y) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Ioo (-ε) ε) ∧ MapsTo f (Ioo (-ε) ε) (Ioo (-δ) δ) ∧
      f 0 = 0 ∧ ∀ x ∈ Ioo (-ε) ε, F (x, f x) = 0 := by
  have hcd : ∀ x, ContDiff ℝ 1 (fun z => F (x, z)) := fun x =>
    hF.comp (contDiff_const.prodMk contDiff_id)
  have hder : ∀ p : ℝ × ℝ, HasDerivAt (fun z => F (p.1, z)) (fderiv ℝ F p (0,1)) p.2 := by
    intro p
    have := (hF.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    exact this
  have hFy : ∀ x y, |x| < ε → |y| ≤ δ → m ≤ fderiv ℝ F (x,y) (0,1) := by
    intro x y hx hy
    have := hd x y hx hy
    unfold partialY at this
    rwa [(hder (x,y)).deriv] at this
  have hlin : ∀ x, |x| < ε → ∀ z w, |z| ≤ δ → z ≤ w → |w| ≤ δ →
      m * (w - z) ≤ F (x,w) - F (x,z) := by
    intro x hx z w hz hzw hw
    have hz' := abs_le.mp hz
    have hw' := abs_le.mp hw
    refine (convex_Icc (-δ) δ).mul_sub_le_image_sub_of_le_deriv
      (hcd x).continuous.continuousOn ((hcd x).differentiable one_ne_zero).differentiableOn ?_ z
      ⟨hz'.1, hz'.2⟩ w ⟨hw'.1, hw'.2⟩ hzw
    intro y hy
    rw [interior_Icc] at hy
    have := hFy x y hx (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
    simpa [(hder (x,y)).deriv] using this
  have hex : ∀ x, ∃ y, (|x| < ε → |y| < δ ∧ F (x,y) = 0 ∧
      ∀ y', |y'| ≤ δ → F (x,y') = 0 → y' = y) := by
    intro x
    by_cases hx : |x| < ε
    · have h1 := hlin x hx 0 δ (by rw [abs_zero]; exact hδ.le) hδ.le (le_of_eq (abs_of_pos hδ))
      have h2 := hlin x hx (-δ) 0 (by rw [abs_neg, abs_of_pos hδ]) (by linarith) (by rw [abs_zero]; exact hδ.le)
      have h3 := abs_lt.mp (hb x hx)
      have hc : ContinuousOn (fun z => F (x,z)) (Icc (-δ) δ) :=
        (hcd x).continuous.continuousOn
      have hmem : (0:ℝ) ∈ Icc (F (x,-δ)) (F (x,δ)) := by
        constructor <;> nlinarith
      obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc (by linarith) hc hmem
      have hy2 := abs_le.mpr (show -δ ≤ y ∧ y ≤ δ from hy)
      refine ⟨y, fun _ => ⟨?_, hy0, ?_⟩⟩
      · rcases lt_or_eq_of_le (abs_le.mp hy2).2 with h | h
        · rcases lt_or_eq_of_le (abs_le.mp hy2).1 with h' | h'
          · exact abs_lt.mpr ⟨h', h⟩
          · exfalso; rw [← h'] at hy0; simp only at hy0; nlinarith
        · exfalso; rw [h] at hy0; simp only at hy0; nlinarith
      · intro y' hy' hy'0
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have := hlin x hx y' y hy' h.le hy2
          simp only at hy0 hy'0
          nlinarith
        · have := hlin x hx y y' hy2 h.le hy'
          simp only at hy0 hy'0
          nlinarith
    · exact ⟨0, fun h => absurd h hx⟩
  choose f hf using hex
  have hfs : ∀ x, |x| < ε → |f x| < δ ∧ F (x, f x) = 0 ∧
      ∀ y', |y'| ≤ δ → F (x,y') = 0 → y' = f x := hf
  have hat : ∀ x0, |x0| < ε → ContDiffAt ℝ 1 f x0 := by
    intro x0 hx0
    obtain ⟨hy0δ, hy0, -⟩ := hfs x0 hx0
    have hFc : ContDiffAt ℝ 1 F (x0, f x0) := hF.contDiffAt
    have hFypos : m ≤ fderiv ℝ F (x0, f x0) (0,1) := hFy x0 (f x0) hx0 hy0δ.le
    have hdec : ∀ a b : ℝ, fderiv ℝ F (x0, f x0) (a, b) =
        a * fderiv ℝ F (x0, f x0) (1,0) + b * fderiv ℝ F (x0, f x0) (0,1) := by
      intro a b
      have : ((a, b) : ℝ × ℝ) = a • ((1:ℝ),(0:ℝ)) + b • ((0:ℝ),(1:ℝ)) := by
        ext <;> simp
      rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ F (x0, f x0))
    have hL : ∀ p : ℝ × ℝ, L p = (p.1, fderiv ℝ F (x0, f x0) p) := fun p => rfl
    have hinj : Function.Injective L := by
      refine (injective_iff_map_eq_zero L).mpr ?_
      rintro ⟨a, b⟩ h
      rw [hL] at h
      have h1 : a = 0 := congrArg Prod.fst h
      have h2 : fderiv ℝ F (x0, f x0) (a, b) = 0 := congrArg Prod.snd h
      rw [hdec, h1, zero_mul, zero_add] at h2
      have hb0 : b = 0 := by
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact h3
        · linarith
      rw [h1, hb0]; rfl
    have hsurj : Function.Surjective L := by
      rintro ⟨u, v⟩
      refine ⟨(u, (v - u * fderiv ℝ F (x0, f x0) (1,0)) / fderiv ℝ F (x0, f x0) (0,1)), ?_⟩
      have hne : fderiv ℝ F (x0, f x0) (0,1) ≠ 0 := by linarith
      rw [hL]
      refine Prod.ext rfl ?_
      show fderiv ℝ F (x0, f x0) (u, (v - u * fderiv ℝ F (x0, f x0) (1,0)) / fderiv ℝ F (x0, f x0) (0,1)) = v
      rw [hdec u]
      rw [div_mul_cancel₀ _ hne]
      ring
    let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.ofBijective L
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
    have he : (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) = L := ContinuousLinearMap.ext fun p => rfl
    let G : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, F p)
    have hGs : HasStrictFDerivAt G (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) (x0, f x0) := by
      rw [he]
      exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.prodMk
        (hFc.hasStrictFDerivAt one_ne_zero)
    have hGc : ContDiffAt ℝ 1 G (x0, f x0) := (contDiff_fst.prodMk hF).contDiffAt
    have hinvc := hGc.to_localInverse hGs.hasFDerivAt one_ne_zero
    set inv := hGc.localInverse hGs.hasFDerivAt one_ne_zero with hinv
    have hGp0 : G (x0, f x0) = (x0, 0) := Prod.ext rfl hy0
    have hl : ∀ᶠ p in 𝓝 (x0, f x0), inv (G p) = p := hGs.eventually_left_inverse
    have hr : ∀ᶠ q in 𝓝 (G (x0, f x0)), G (inv q) = q := hGs.eventually_right_inverse
    have hl0 : inv (G (x0, f x0)) = (x0, f x0) := hl.self_of_nhds
    rw [hGp0] at hl0 hr hinvc
    have hgc : ContDiffAt ℝ 1 (fun x => (inv (x,0)).2) x0 := by
      have hm' : ContDiffAt ℝ 1 (fun x : ℝ => ((x, (0:ℝ)) : ℝ × ℝ)) x0 :=
        (contDiff_id.prodMk contDiff_const).contDiffAt
      exact contDiff_snd.contDiffAt.comp x0 (hinvc.comp x0 hm')
    have hg0 : (inv (x0,0)).2 = f x0 := by rw [hl0]
    have hlim : Tendsto (fun x : ℝ => ((x, (0:ℝ)) : ℝ × ℝ)) (𝓝 x0) (𝓝 (x0, 0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    have e1 : ∀ᶠ x in 𝓝 x0, G (inv (x,0)) = (x,0) := hlim.eventually hr
    have e2 : ∀ᶠ x in 𝓝 x0, |x| < ε := (isOpen_lt continuous_abs continuous_const).mem_nhds hx0
    have e3 : ∀ᶠ x in 𝓝 x0, |(inv (x,0)).2| < δ :=
      hgc.continuousAt.eventually ((isOpen_lt continuous_abs continuous_const).mem_nhds
        (show |(inv (x0,0)).2| < δ by rw [hg0]; exact hy0δ))
    have heq : f =ᶠ[𝓝 x0] (fun x => (inv (x,0)).2) := by
      filter_upwards [e1, e2, e3] with x h1 h2 h3
      have h1a : (inv (x,0)).1 = x := congrArg Prod.fst h1
      have h1b : F (inv (x,0)) = 0 := congrArg Prod.snd h1
      have h4 : inv (x,0) = (x, (inv (x,0)).2) := Prod.ext h1a rfl
      rw [h4] at h1b
      exact ((hfs x h2).2.2 _ h3.le h1b).symm
    exact hgc.congr_of_eventuallyEq heq
  refine ⟨f, fun x hx => (hat x (abs_lt.mpr ⟨hx.1, hx.2⟩)).contDiffWithinAt, ?_, ?_, ?_⟩
  · intro x hx
    exact abs_lt.mp (hfs x (abs_lt.mpr ⟨hx.1, hx.2⟩)).1
  · exact ((hfs 0 (by simpa using hε)).2.2 0 (by simp [hδ.le]) h0).symm
  · intro x hx
    exact (hfs x (abs_lt.mpr ⟨hx.1, hx.2⟩)).2.1

theorem part1 : ∃ F : Parameter → ℝ × ℝ → ℝ,
      (∀ r, ContDiff ℝ 1 (F r) ∧ F r (0, 0) = 0 ∧ partialY (F r) 0 0 = 1) ∧
      ¬ CommonDomains F := by
  refine ⟨fun r p => p.2 - p.2 ^ 2 / (r : ℝ) - p.1, fun r => ⟨?_, ?_, ?_⟩, ?_⟩
  · fun_prop
  · simp
  · unfold partialY
    have := (((hasDerivAt_id (0:ℝ)).sub ((hasDerivAt_pow 2 (0:ℝ)).div_const (r:ℝ))).sub_const (0:ℝ))
    simpa using this.deriv
  · rintro ⟨U, V, hU, hV, h0U, h0V, H⟩
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
    have hxU : η / 2 ∈ U := hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith [hη] )
    set x := η / 2 with hx
    have hxpos : 0 < x := by rw [hx]; linarith
    let r : Parameter := ⟨min 1 x, ⟨le_min zero_le_one hxpos.le, min_le_left _ _⟩⟩
    obtain ⟨f, -, -, -, hf⟩ := H r
    have h := hf x hxU
    have hr : 0 < (r : ℝ) := lt_min one_pos hxpos
    have hrx : (r : ℝ) ≤ x := min_le_right _ _
    simp only at h
    set y := f x
    have e : y ^ 2 / (r:ℝ) = y - x := by linarith
    rw [div_eq_iff hr.ne'] at e
    nlinarith [sq_nonneg (y - (r:ℝ) / 2), mul_pos hr hxpos]

end OMA.S_mo_267533

theorem OMA.solution : type_of% @OMA.S_mo_267533.main := by
  refine ⟨OMA.S_mo_267533.part1, ?_⟩
  intro F ε δ m hε hδ hm hF hb hd
  refine ⟨Set.Ioo (-ε) ε, Set.Ioo (-δ) δ, isOpen_Ioo, isOpen_Ioo, ⟨by linarith, hε⟩,
    ⟨by linarith, hδ⟩, fun r => ?_⟩
  exact OMA.S_mo_267533.key (F r) ε δ m hε hδ hm (hF r).1 (hF r).2 (hb r) (hd r)
