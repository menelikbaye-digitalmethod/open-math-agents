import OMAStatements.S_mo_351859
import Mathlib

namespace OMA.S_mo_351859

open Set Filter
open scoped NNReal Topology

private lemma backwards_continuous {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    (φ : Flow ℝ≥0 X) (b : X → ℝ → X) (hb : ∀ x, OrbitThrough φ x (b x))
    (hinv : ∀ (t : ℝ≥0) (x : X), b (φ t x) (-(t : ℝ)) = x) :
    Continuous (fun p : ℝ≥0 × X => b p.2 (-(p.1 : ℝ))) := by
  have hback (t : ℝ≥0) (x : X) : φ t (b x (-(t : ℝ))) = x := by
    rw [← (hb x).2.2 (-(t : ℝ)) t, neg_add_cancel, (hb x).2.1]
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, x⟩
  refine tendsto_nhds.mpr fun U hU hxU => ?_
  change b x (-(t : ℝ)) ∈ U at hxU
  let T := t + 1
  have htT : t < T := lt_add_of_pos_right _ zero_lt_one
  let C := b x '' Icc (-(T : ℝ)) 0
  have hC : IsCompact C := isCompact_Icc.image (hb x).1
  obtain ⟨K, hK, hCK⟩ := exists_compact_superset hC
  have hfront : IsCompact (frontier K) := by
    rw [frontier, hK.isClosed.closure_eq]
    exact hK.diff isOpen_interior
  let F (p : ℝ≥0 × X) := φ p.1 p.2
  have hF : Continuous F := φ.cont'
  let E := F '' (Icc 0 T ×ˢ frontier K)
  have hE : IsCompact E := (isCompact_Icc.prod hfront).image hF
  let V := interior K \ E
  have hV : IsOpen V := isOpen_interior.inter hE.isClosed.isOpen_compl
  have hxV : x ∈ V := by
    refine ⟨hCK ⟨0, ⟨neg_nonpos.mpr T.2, le_rfl⟩, (hb x).2.1⟩, ?_⟩
    rintro ⟨⟨s, z⟩, ⟨hs, hz⟩, he⟩
    have hz' : b x (-(s : ℝ)) = z := he ▸ hinv s z
    apply hz.2
    rw [← hz']
    apply hCK
    refine ⟨-(s : ℝ), ⟨?_, neg_nonpos.mpr s.2⟩, rfl⟩
    exact neg_le_neg (show (s : ℝ) ≤ (T : ℝ) from hs.2)
  have hstay {y : X} (hy : y ∈ V) {r : ℝ} (hr : r ∈ Icc (-(T : ℝ)) 0) :
      b y r ∈ K := by
    let D := b y '' Icc (-(T : ℝ)) 0
    have hD : IsPreconnected D := isPreconnected_Icc.image _ (hb y).1.continuousOn
    have hD0 : (D ∩ interior K).Nonempty :=
      ⟨y, ⟨0, ⟨neg_nonpos.mpr T.2, le_rfl⟩, (hb y).2.1⟩, hy.1⟩
    have havoid : ∀ z ∈ D, z ∉ frontier K := by
      rintro z ⟨u, hu, rfl⟩ hz
      let s := (-u).toNNReal
      have hs : (s : ℝ) = -u := Real.coe_toNNReal _ (neg_nonneg.mpr hu.2)
      have hsT : s ≤ T := by
        change (s : ℝ) ≤ (T : ℝ)
        rw [hs]
        exact neg_le.mp hu.1
      apply hy.2
      refine ⟨(s, b y u), ⟨⟨bot_le, hsT⟩, hz⟩, ?_⟩
      have h := hback s y
      rwa [hs, neg_neg] at h
    have hDI : D ⊆ interior K := by
      apply hD.subset_of_closure_inter_subset isOpen_interior hD0
      intro z hz
      by_contra hnot
      exact havoid z hz.2 ⟨(closure_mono interior_subset) hz.1, hnot⟩
    exact interior_subset (hDI ⟨r, hr, rfl⟩)
  let G (p : ℝ≥0 × X) := (p.1, φ p.1 p.2)
  have hG : Continuous G := continuous_fst.prodMk hF
  let A := G '' (Icc 0 T ×ˢ (K \ U))
  have hA : IsCompact A := (isCompact_Icc.prod (hK.diff hU)).image hG
  have hxA : (t, x) ∉ A := by
    rintro ⟨⟨s, z⟩, ⟨_, hz⟩, he⟩
    have hs : s = t := congrArg Prod.fst he
    have hz' : φ t z = x := hs ▸ (congrArg Prod.snd he : φ s z = x)
    have hz'' : b x (-(t : ℝ)) = z := hz' ▸ hinv t z
    exact hz.2 (hz'' ▸ hxU)
  have hevtT : ∀ᶠ p : ℝ≥0 × X in 𝓝 (t, x), p.1 < T :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds htT
  have hevtV : ∀ᶠ p : ℝ≥0 × X in 𝓝 (t, x), p.2 ∈ V :=
    (hV.preimage continuous_snd).mem_nhds hxV
  have hevtA : ∀ᶠ p : ℝ≥0 × X in 𝓝 (t, x), p ∉ A :=
    hA.isClosed.isOpen_compl.mem_nhds hxA
  filter_upwards [hevtT, hevtV, hevtA] with p hpT hpV hpA
  change b p.2 (-(p.1 : ℝ)) ∈ U
  have hpK := hstay hpV ⟨neg_le_neg (show (p.1 : ℝ) ≤ (T : ℝ) from hpT.le),
    neg_nonpos.mpr p.1.2⟩
  by_contra hpU
  apply hpA
  refine ⟨(p.1, b p.2 (-(p.1 : ℝ))), ⟨⟨bot_le, hpT.le⟩, ⟨hpK, hpU⟩⟩, ?_⟩
  exact Prod.ext rfl (hback p.1 p.2)

private lemma extend_flow {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    (φ : Flow ℝ≥0 X) (h : ∀ x : X, ∃! b, OrbitThrough φ x b) :
    ∃ ψ : Flow ℝ X, ∀ (s : ℝ≥0) (x : X), ψ (s : ℝ) x = φ s x := by
  classical
  choose b hb using h
  have hzero (x : X) : b x 0 = x := (hb x).1.2.1
  have hpos (s : ℝ≥0) (x : X) : b x (s : ℝ) = φ s x := by
    simpa [hzero x] using (hb x).1.2.2 0 s
  have hshift (x : X) (r : ℝ) (t : ℝ) : b (b x r) t = b x (r + t) := by
    have horbit : OrbitThrough φ (b x r) (fun u => b x (r + u)) := by
      refine ⟨(hb x).1.1.comp (continuous_const.add continuous_id), by simp, ?_⟩
      intro u s
      change b x (r + (u + (s : ℝ))) = φ s (b x (r + u))
      rw [← add_assoc, (hb x).1.2.2]
    exact congrFun ((hb (b x r)).2 _ horbit).symm t
  have hinv (t : ℝ≥0) (x : X) : b (φ t x) (-(t : ℝ)) = x := by
    rw [← hpos, hshift, add_neg_cancel, hzero]
  have hB := backwards_continuous φ b (fun x => (hb x).1) hinv
  have hc : Continuous (Function.uncurry fun (r : ℝ) x => b x r) := by
    have hnegative : Continuous (fun p : ℝ × X => ((-p.1).toNNReal, p.2)) :=
      (continuous_real_toNNReal.comp continuous_fst.neg).prodMk continuous_snd
    have hpositive : Continuous (fun p : ℝ × X => p.1.toNNReal) :=
      continuous_real_toNNReal.comp continuous_fst
    convert φ.continuous hpositive (hB.comp hnegative) using 1
    funext p
    change b p.2 p.1 = φ p.1.toNNReal (b p.2 (-(((-p.1).toNNReal : ℝ≥0) : ℝ)))
    have ht : -(((-p.1).toNNReal : ℝ≥0) : ℝ) + (p.1.toNNReal : ℝ) = p.1 := by
      by_cases hsign : 0 ≤ p.1
      · simp [Real.coe_toNNReal _ hsign, Real.toNNReal_eq_zero.mpr (neg_nonpos.mpr hsign)]
      · have hle := le_of_not_ge hsign
        simp [Real.coe_toNNReal _ (neg_nonneg.mpr hle), Real.toNNReal_eq_zero.mpr hle]
    rw [← (hb p.2).1.2.2, ht]
  let ψ : Flow ℝ X :=
    { toFun := fun r x => b x r
      cont' := hc
      map_add' := fun t₁ t₂ x => by rw [hshift, add_comm]
      map_zero' := hzero }
  exact ⟨ψ, hpos⟩

end OMA.S_mo_351859

theorem OMA.solution : type_of% @OMA.S_mo_351859.main := by
  intro X _ _ φ h
  exact OMA.S_mo_351859.extend_flow φ h
