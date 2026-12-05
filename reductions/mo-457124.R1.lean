import OMAStatements.S_mo_457124

namespace OMA.R_mo_457124_R1

open Set MeasureTheory Filter Topology OMA.S_mo_457124

/-- The compactly supported planar form of the Oxtoby–Ulam theorem. -/
def H1 : Prop := ∀ g : Space 2 → Space 2, Continuous g → Function.Surjective g →
    (∃ K : Set (Space 2), IsCompact K ∧ ∀ x ∉ K, g x = x) →
    (∀ z, volume (g ⁻¹' {z}) = 0) →
    ∃ H : Space 2 ≃ₜ Space 2, UniformContinuous H ∧
      (∃ K : Set (Space 2), IsCompact K ∧ ∀ x ∉ K, H x = x) ∧
      MeasurePreserving (H ∘ g) volume volume

/-- Smooth area-preserving approximation of an area-preserving planar near-homeomorphism.
Planar smoothing gives smooth approximations. Oh's small-volume-transport theorem corrects
their smooth image densities while moving every point by a uniformly vanishing amount. -/
def H2 : Prop := ∀ F : Space 2 → Space 2, Continuous F →
    MeasurePreserving F volume volume →
    (∃ K : Set (Space 2), IsCompact K ∧ ∃ v : ℕ → Space 2 → Space 2,
      (∀ i, Continuous (v i) ∧ Function.Injective (v i) ∧ ∀ x ∉ K, v i x = x) ∧
      TendstoUniformly v F atTop) →
    ∃ u : ℕ → (Space 2 ≃ₜ Space 2),
      (∀ i, Differentiable ℝ (u i) ∧ MeasurePreserving (u i) volume volume) ∧
      TendstoUniformlyOn (fun i => ⇑(u i)) F atTop (unitBall 2)

lemma collapsing_model : ∃ (g : Space 2 → Space 2) (K A V : Set (Space 2)),
    Continuous g ∧ Function.Surjective g ∧ IsCompact K ∧ (∀ x ∉ K, g x=x) ∧
    (∀ z, volume (g ⁻¹' {z})=0) ∧
    (∃ v : ℕ → Space 2 → Space 2,
      (∀ i, Continuous (v i) ∧ Function.Injective (v i) ∧ ∀ x ∉ K, v i x=x) ∧
      TendstoUniformly v g atTop) ∧
    A ⊆ unitBall 2 ∧ IsCompact A ∧ volume A = 0 ∧ 0 < volume V ∧
    (∀ z ∈ V, ∃ w ∈ A, g w=g z) := by
  let ψ := (fun y : ℝ => min (max (2*y-1) 0) (max y 0))
  let η := (fun y : ℝ => ψ y - ψ (-y))
  let α := (fun x : ℝ => max 0 (min 1 (2-2*|x|)))
  let blend := (fun (b y : ℝ) => (1-b)*y+b*η y)
  let pinch := (fun (s : ℝ) (z : Space 2) => ![z 0, blend (s*α (z 0)) (z 1)])
  let box := (Icc (fun _ : Fin 2 => (-1 : ℝ)) (fun _ => 1))
  let tile := (Icc (![-(1/4),-(1/4)] : Space 2) ![1/4,1/4])
  let edge := (Icc (![-(1/4),0] : Space 2) ![1/4,0])
  have eta_mono : Monotone η := by
    have hp : Monotone ψ := by
      intro x y h
      exact min_le_min (max_le_max (by linarith) le_rfl) (max_le_max h le_rfl)
    intro x y h
    exact sub_le_sub (hp h) (hp (neg_le_neg h))
  have eta_far {y : ℝ} (h : 1 ≤ |y|) : η y = y := by
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy] at h
      change min (max (2*y-1) 0) (max y 0) - min (max (2*(-y)-1) 0) (max (-y) 0) = y
      rw [max_eq_left (by linarith : 0 ≤ 2*y-1), max_eq_left hy,
        min_eq_right (by linarith : y ≤ 2*y-1), max_eq_right (by linarith : 2*(-y)-1 ≤ 0),
        max_eq_right (by linarith : -y ≤ 0)]
      simp
    · rw [abs_of_neg hy] at h
      change min (max (2*y-1) 0) (max y 0) - min (max (2*(-y)-1) 0) (max (-y) 0) = y
      rw [max_eq_right (by linarith : 2*y-1 ≤ 0), max_eq_right hy.le,
        max_eq_left (by linarith : 0 ≤ 2*(-y)-1), max_eq_left (by linarith : 0 ≤ -y),
        min_eq_right (by linarith : -y ≤ 2*(-y)-1)]
      simp
  have eta_zero {y : ℝ} (h : |y| ≤ 1/2) : η y = 0 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    dsimp only [η,ψ]
    rw [max_eq_right (by linarith : 2*y-1 ≤ 0),
      max_eq_right (by linarith : 2*(-y)-1 ≤ 0)]
    simp
  have eta_dist (y : ℝ) : |η y - y| ≤ 1 := by
    by_cases h : 1 ≤ |y|
    · rw [eta_far h]; norm_num
    have hneg : η (-1) = -1 := eta_far (by norm_num)
    have hpos : η 1 = 1 := eta_far (by norm_num)
    have hy := abs_lt.mp (lt_of_not_ge h)
    have hz : η 0 = 0 := eta_zero (by norm_num)
    rcases le_or_gt 0 y with h | h
    · have h₁ := eta_mono h; have h₂ := eta_mono hy.2.le
      change η 0 ≤ η y at h₁
      change η y ≤ η 1 at h₂
      rw [hz] at h₁; rw [hpos] at h₂
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · have h₁ := eta_mono hy.1.le; have h₂ := eta_mono h.le
      change η (-1) ≤ η y at h₁
      change η y ≤ η 0 at h₂
      rw [hneg] at h₁; rw [hz] at h₂
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  have weight_bounds (x : ℝ) : 0 ≤ α x ∧ α x ≤ 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have weight_near {x : ℝ} (h : |x| ≤ 1/2) : α x = 1 := by
    simp [α,min_eq_left (show 1 ≤ 2-2*|x| by linarith)]
  have weight_far {x : ℝ} (h : 1 ≤ |x|) : α x = 0 := by
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have blend_far (b : ℝ) {y : ℝ} (h : 1 ≤ |y|) : blend b y = y := by
    change (1-b)*y+b*η y=y
    rw [eta_far h]; ring
  have pinch_continuous (s : ℝ) : Continuous (pinch s) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have pinch_fixed (s : ℝ) (z : Space 2) (hz : z ∉ box) : pinch s z = z := by
    have h : 1 ≤ |z 0| ∨ 1 ≤ |z 1| := by
      by_contra! hh
      apply hz
      constructor <;> intro i <;> fin_cases i <;>
        first | exact (abs_lt.mp hh.1).1.le | exact (abs_lt.mp hh.1).2.le |
                exact (abs_lt.mp hh.2).1.le | exact (abs_lt.mp hh.2).2.le
    funext i
    fin_cases i
    · rfl
    · change blend (s*α (z 0)) (z 1) = z 1
      rcases h with h | h
      · rw [weight_far h]; simp [blend]
      · exact blend_far _ h
  have pinch_surj : Function.Surjective (pinch 1) := by
    intro z
    let b := 1*α (z 0)
    let l := min (z 1) (-1)
    let r := max (z 1) 1
    have hl : l ≤ -1 := min_le_right _ _
    have hr : 1 ≤ r := le_max_right _ _
    have hlz : l ≤ z 1 := min_le_left _ _
    have hrz : z 1 ≤ r := le_max_left _ _
    have hl' : blend b l = l := blend_far _ (by rw [abs_of_nonpos (by linarith : l ≤ 0)]; linarith)
    have hr' : blend b r = r := blend_far _ (by rw [abs_of_nonneg (by linarith : 0 ≤ r)]; linarith)
    have hc : Continuous (blend b) := by fun_prop
    have hz : z 1 ∈ Icc (blend b l) (blend b r) := by rw [hl',hr']; exact ⟨hlz,hrz⟩
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc (hlz.trans hrz) hc.continuousOn hz
    refine ⟨![z 0,y], ?_⟩
    funext i
    fin_cases i
    · rfl
    · exact hy
  have pinch_inj {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
      Function.Injective (pinch s) := by
    intro z w h
    have h₀ : z 0=w 0 := congrFun h 0
    have h₁ : blend (s*α (z 0)) (z 1)=blend (s*α (w 0)) (w 1) := congrFun h 1
    rw [← h₀] at h₁
    let b := s*α (z 0)
    have hp := weight_bounds (z 0)
    have hb : 0 ≤ b := mul_nonneg hs hp.1
    have hb' : b < 1 := (mul_le_of_le_one_right hs hp.2).trans_lt hs'
    have hstrict : StrictMono (blend b) := by
      intro x y hxy
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy (by linarith))
        (mul_le_mul_of_nonneg_left (eta_mono hxy.le) hb)
    have h₁' : z 1 = w 1 := hstrict.injective h₁
    funext i
    fin_cases i <;> assumption
  have pinch_null (z : Space 2) : volume ((pinch 1) ⁻¹' {z}) = 0 := by
    apply measure_mono_null (t := (fun x : Space 2 => x 0) ⁻¹' {z 0})
    · intro x hx
      exact congrFun (mem_singleton_iff.mp hx) 0
    · exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => (volume : Measure ℝ)) 0).preimage_null
        (measure_singleton _)
  have pinch_approx :
      ∃ v : ℕ → Space 2 → Space 2,
        (∀ i, Continuous (v i) ∧ Function.Injective (v i) ∧ ∀ x ∉ box, v i x = x) ∧
        TendstoUniformly v (pinch 1) atTop := by
    let t : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
    have h₁ (i : ℕ) : 0 < t i := by dsimp [t]; positivity
    have h₂ (i : ℕ) : t i ≤ 1 := by
      dsimp [t]
      apply (div_le_iff₀ (by positivity)).2
      simp
    refine ⟨fun i => pinch (1-t i),fun i => ⟨pinch_continuous _,pinch_inj (by linarith [h₂ i])
      (by linarith [h₁ i]),pinch_fixed _⟩, ?_⟩
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi
    intro z
    refine lt_of_le_of_lt ((dist_pi_le_iff (h₁ i).le).2 ?_) hi
    intro j
    fin_cases j
    · simpa [pinch] using (h₁ i).le
    · change |blend (1*α (z 0)) (z 1) - blend ((1-t i)*α (z 0)) (z 1)| ≤ t i
      have he : blend (1*α (z 0)) (z 1) - blend ((1-t i)*α (z 0)) (z 1) =
          t i * (α (z 0) * (η (z 1)-z 1)) := by dsimp only [blend]; ring
      rw [he,abs_mul,abs_of_pos (h₁ i),abs_mul, abs_of_nonneg (weight_bounds (z 0)).1]
      apply mul_le_of_le_one_right (h₁ i).le
      exact (mul_le_of_le_one_right (weight_bounds _).1 (eta_dist _)).trans (weight_bounds _).2
  have edge_in_ball : edge ⊆ unitBall 2 := by
    intro z hz
    have h0 : -(1/4:ℝ) ≤ z 0 := hz.1 0
    have h1 : z 0 ≤ (1/4:ℝ) := hz.2 0
    have hy : z 1=0 := le_antisymm (hz.2 1) (hz.1 1)
    change ∑ i, (z i)^2 < 1
    rw [Fin.sum_univ_two, hy]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h0)]
  have collapsed (z : Space 2) (hz : z ∈ tile) :
      ∃ w ∈ edge, pinch 1 w = pinch 1 z := by
    have hx₁ : -(1/4 : ℝ) ≤ z 0 := hz.1 0
    have hx₂ : z 0 ≤ (1/4 : ℝ) := hz.2 0
    have hy₁ : -(1/4 : ℝ) ≤ z 1 := hz.1 1
    have hy₂ : z 1 ≤ (1/4 : ℝ) := hz.2 1
    have hx : |z 0| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hy : |z 1| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    refine ⟨![z 0,0], ?_, ?_⟩
    · constructor <;> intro j <;> fin_cases j <;> first | exact hx₁ | exact hx₂ | exact le_rfl
    · funext j
      fin_cases j
      · rfl
      · change blend (1*α (z 0)) 0 = blend (1*α (z 0)) (z 1)
        change (1-1*α (z 0))*0+(1*α (z 0))*η 0 =
          (1-1*α (z 0))*(z 1)+(1*α (z 0))*η (z 1)
        rw [weight_near hx, eta_zero (by norm_num : |(0:ℝ)| ≤ 1/2), eta_zero hy]
        ring
  have edge_null : volume edge = 0 := by
    rw [Real.volume_Icc_pi,Fin.prod_univ_two]
    norm_num
  have tile_pos : 0 < volume tile := by
    rw [Real.volume_Icc_pi,Fin.prod_univ_two]
    norm_num
  exact ⟨pinch 1,box,edge,tile,pinch_continuous _,pinch_surj,isCompact_Icc,pinch_fixed _,
    pinch_null,pinch_approx,edge_in_ball,isCompact_Icc,edge_null,tile_pos,collapsed⟩

private lemma image_volume_homeo (e : Space 2 ≃ₜ Space 2)
    (h : MeasurePreserving e volume volume) : PreservesImageVolume e := by
  intro A _ hA
  have hinv := MeasurePreserving.symm e.toMeasurableEquiv h
  have he : e '' A = e.toMeasurableEquiv.symm ⁻¹' A := e.toEquiv.image_eq_preimage_symm _
  rw [he]
  exact ⟨hA.preimage hinv.quasiMeasurePreserving,hinv.measure_preimage hA⟩

/-- The positive-area tile and its zero-area middle edge have the same image.
Straightening the pushed-forward area therefore makes that edge's image have positive area. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_457124.main := by
  intro h₁ h₂
  obtain ⟨g,B,A,V,hc₀,hs,hB,hfix,hn,⟨v,hv,hv'⟩,hA,hAc,hAz,hVp,collapsed⟩ := collapsing_model
  obtain ⟨H,hu,⟨K,hK,hid⟩,hm⟩ := h₁ g hc₀ hs ⟨B,hB,hfix⟩ hn
  have hc := H.continuous.comp hc₀
  have hu' := hu.comp_tendstoUniformly hv'
  obtain ⟨u,hu₁,hu₂⟩ := h₂ (H ∘ g) hc hm ⟨K ∪ B,hK.union hB,
    fun i => H ∘ v i,fun i => ⟨H.continuous.comp (hv i).1,H.injective.comp (hv i).2.1,
      fun x hx => by
        have h₃ := (hv i).2.2 x (fun hh => hx (Or.inr hh))
        exact (congrArg H h₃).trans (hid x (fun hh => hx (Or.inl hh)))⟩, hu'⟩
  refine ⟨2,by decide,fun i => ⇑(u i),H ∘ g, fun i =>
    ⟨(u i).injective.injOn,(hu₁ i).1.differentiableOn,image_volume_homeo _ (hu₁ i).2⟩,hu₂,?_⟩
  intro himage
  have hmeas : MeasurableSet ((H ∘ g) '' A) :=
    (hAc.image hc).isClosed.measurableSet
  have hzero := (himage _ hA hAc.isClosed.measurableSet.nullMeasurableSet).2.trans hAz
  have hsub : V ⊆ (H ∘ g) ⁻¹' ((H ∘ g) '' A) := by
    intro z hz
    obtain ⟨w,hw,he⟩ := collapsed z hz
    exact ⟨w,hw,congrArg H he⟩
  have hle : volume V ≤ volume ((H ∘ g) ⁻¹' ((H ∘ g) '' A)) := measure_mono hsub
  rw [hm.measure_preimage hmeas.nullMeasurableSet,hzero] at hle
  exact (not_lt_of_ge hle) hVp

end OMA.R_mo_457124_R1
