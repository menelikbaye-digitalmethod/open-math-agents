import OMAStatements.S_mo_419021

namespace OMA.P_mo_419021

open OMA.S_mo_419021
open scoped Topology
open Filter

noncomputable section

private abbrev R2 : Type := Fin 2 → ℝ

private def M0 : Set R2 := {p | 0 ≤ p 0}
private def bM0 : Set R2 := {p | p 0 = 0}
private def A0 : Set R2 := {p | 0 ≤ p 1}
private def bA0 : Set R2 := {p | p 1 = 0}

private lemma bM0_nonempty : bM0.Nonempty := ⟨0, rfl⟩
private lemma bA0_nonempty : bA0.Nonempty := ⟨0, rfl⟩

private def swapCLE : R2 ≃L[ℝ] R2 where
  toFun p := fun i => if i = 0 then p 1 else p 0
  invFun p := fun i => if i = 0 then p 1 else p 0
  left_inv p := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    ext i
    fin_cases i <;> rfl
  map_add' p q := by
    ext i
    fin_cases i <;> rfl
  map_smul' c p := by
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> exact continuous_apply _
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> exact continuous_apply _

private lemma fullChartAt_halfspace (L : R2 ≃L[ℝ] R2) (idx : Fin 2)
    (hL0 : ∀ p, L p 0 = p idx)
    (C bC : Set R2) (hC : C = {p | 0 ≤ p idx}) (hbC : bC = {p | p idx = 0})
    (x : R2) (hx : x ∈ C) :
    IsSliceChartAt 2 C bC x ⊤ := by
  have hx0 : 0 ≤ x idx := by simpa [hC] using hx
  by_cases hxb : x ∈ bC
  · have hxi : x idx = 0 := by simpa [hbC] using hxb
    let Φ : R2 → (Fin 2 → ℝ) × (Fin (2 - 2) → ℝ) := fun y => (L (y - x), 0)
    let Ψ : (Fin 2 → ℝ) × (Fin (2 - 2) → ℝ) → R2 := fun z => x + L.symm z.1
    refine ⟨2, le_rfl, Set.univ, Set.univ, Φ, Ψ, isOpen_univ, trivial, isOpen_univ, trivial,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i <;> simp [Φ]
    · simp [Ψ]
    · exact (((L.contDiff.comp (contDiff_id.sub contDiff_const)).prodMk
        (contDiff_const (c := (0 : Fin (2 - 2) → ℝ)))).contDiffOn).of_le
        (WithTop.coe_le_coe.mpr le_top)
    · exact (contDiff_const.add (L.symm.contDiff.comp contDiff_fst)).contDiffOn
    · intro y _; refine ⟨trivial, ?_⟩; simp [Φ, Ψ]
    · intro z _; refine ⟨trivial, ?_⟩
      exact Prod.ext (by simp [Φ, Ψ]) (funext fun j => Fin.elim0 j)
    · symm
      rw [Submodule.eq_top_iff']
      intro v
      rw [LinearMap.mem_ker]
      exact funext fun j => Fin.elim0 j
    · intro hnb; exact absurd hxb hnb
    · intro _
      refine ⟨by omega, ?_, ?_⟩
      · ext z
        constructor
        · rintro ⟨y, ⟨hyC, _⟩, rfl⟩
          refine ⟨trivial, ?_, rfl⟩
          change 0 ≤ L (y - x) 0
          rw [hL0, Pi.sub_apply, hxi, sub_zero]
          simpa [hC] using hyC
        · rintro ⟨_, hz0, _⟩
          refine ⟨Ψ z, ⟨?_, trivial⟩, ?_⟩
          · have h1 : (Ψ z) idx = z.1 0 := by
              have := hL0 (L.symm z.1)
              rw [L.apply_symm_apply] at this
              change x idx + (L.symm z.1) idx = z.1 0
              rw [hxi, zero_add, this]
            rw [hC]; simpa [h1] using hz0
          · exact Prod.ext (by simp [Φ, Ψ]) (funext fun j => Fin.elim0 j)
      · ext z
        constructor
        · rintro ⟨y, ⟨hyb, _⟩, rfl⟩
          refine ⟨trivial, ?_, rfl⟩
          change L (y - x) 0 = 0
          rw [hL0, Pi.sub_apply, hxi, sub_zero]
          simpa [hbC] using hyb
        · rintro ⟨_, hz0, _⟩
          refine ⟨Ψ z, ⟨?_, trivial⟩, ?_⟩
          · have h1 : (Ψ z) idx = z.1 0 := by
              have := hL0 (L.symm z.1)
              rw [L.apply_symm_apply] at this
              change x idx + (L.symm z.1) idx = z.1 0
              rw [hxi, zero_add, this]
            rw [hbC]; simpa [h1] using hz0
          · exact Prod.ext (by simp [Φ, Ψ]) (funext fun j => Fin.elim0 j)
  · have hxpos : 0 < x idx := by
      have hne : x idx ≠ 0 := fun h => hxb (by simpa [hbC] using h)
      exact lt_of_le_of_ne hx0 hne.symm
    let U : Set R2 := {y | 0 < y idx}
    let V : Set ((Fin 2 → ℝ) × (Fin (2 - 2) → ℝ)) := {z | -(x idx) < z.1 0}
    let Φ : R2 → (Fin 2 → ℝ) × (Fin (2 - 2) → ℝ) := fun y => (L (y - x), 0)
    let Ψ : (Fin 2 → ℝ) × (Fin (2 - 2) → ℝ) → R2 := fun z => x + L.symm z.1
    have hUopen : IsOpen U := isOpen_lt continuous_const (continuous_apply idx)
    have hVopen : IsOpen V :=
      isOpen_lt continuous_const ((continuous_apply 0).comp continuous_fst)
    have hxU : x ∈ U := hxpos
    have h0V : (0 : (Fin 2 → ℝ) × (Fin (2 - 2) → ℝ)) ∈ V := by
      change -(x idx) < 0
      linarith
    refine ⟨2, le_rfl, U, V, Φ, Ψ, hUopen, hxU, hVopen, h0V,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i <;> simp [Φ]
    · simp [Ψ]
    · exact (((L.contDiff.comp (contDiff_id.sub contDiff_const)).prodMk
        (contDiff_const (c := (0 : Fin (2 - 2) → ℝ)))).contDiffOn).of_le
        (WithTop.coe_le_coe.mpr le_top)
    · exact (contDiff_const.add (L.symm.contDiff.comp contDiff_fst)).contDiffOn
    · intro y hy
      refine ⟨?_, by simp [Φ, Ψ]⟩
      change -(x idx) < L (y - x) 0
      rw [hL0, Pi.sub_apply]
      have hy0 : 0 < y idx := hy
      linarith
    · intro z hz
      refine ⟨?_, Prod.ext (by simp [Φ, Ψ]) (funext fun j => Fin.elim0 j)⟩
      have h1 : (Ψ z) idx = x idx + z.1 0 := by
        have := hL0 (L.symm z.1)
        rw [L.apply_symm_apply] at this
        change x idx + (L.symm z.1) idx = x idx + z.1 0
        rw [this]
      change 0 < (Ψ z) idx
      rw [h1]
      have hz0 : -(x idx) < z.1 0 := hz
      linarith
    · symm
      rw [Submodule.eq_top_iff']
      intro v
      rw [LinearMap.mem_ker]
      exact funext fun j => Fin.elim0 j
    · intro _
      refine ⟨?_, ?_⟩
      · ext z
        constructor
        · rintro ⟨y, ⟨_, hyU⟩, rfl⟩
          refine ⟨?_, rfl⟩
          change -(x idx) < L (y - x) 0
          rw [hL0, Pi.sub_apply]
          have hy0 : 0 < y idx := hyU
          linarith
        · rintro ⟨hzV, _⟩
          have h1 : (Ψ z) idx = x idx + z.1 0 := by
            have := hL0 (L.symm z.1)
            rw [L.apply_symm_apply] at this
            change x idx + (L.symm z.1) idx = x idx + z.1 0
            rw [this]
          have hpos : 0 < (Ψ z) idx := by
            rw [h1]
            have hz0 : -(x idx) < z.1 0 := hzV
            linarith
          refine ⟨Ψ z, ⟨by rw [hC]; exact le_of_lt hpos, hpos⟩, ?_⟩
          exact Prod.ext (by simp [Φ, Ψ]) (funext fun j => Fin.elim0 j)
      · ext y
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hyb hyU
        have hy0 : y idx = 0 := by simpa [hbC] using hyb
        have hypos : 0 < y idx := hyU
        linarith
    · intro hb; exact absurd hb hxb

private lemma M0_sub : IsSubmanifoldWithBoundary 2 M0 bM0 := by
  refine ⟨fun p hp => by simpa [M0, bM0] using le_of_eq hp.symm, fun x hx => ?_⟩
  exact ⟨⊤, fullChartAt_halfspace (ContinuousLinearEquiv.refl ℝ R2) 0 (fun _ => rfl)
    M0 bM0 rfl rfl x hx⟩

private lemma A0_sub : IsSubmanifoldWithBoundary 2 A0 bA0 := by
  refine ⟨fun p hp => by simpa [A0, bA0] using le_of_eq hp.symm, fun x hx => ?_⟩
  exact ⟨⊤, fullChartAt_halfspace swapCLE 1 (fun p => rfl) A0 bA0 rfl rfl x hx⟩

private lemma bdryChartAt (idx : Fin 2)
    (bC : Set R2) (hbC : bC = {p | p idx = 0})
    (L : R2 ≃L[ℝ] (Fin 1 → ℝ) × (Fin (2 - 1) → ℝ))
    (hL2 : ∀ p, (L p).2 0 = p idx)
    (x : R2) (hx : x ∈ bC) :
    IsSliceChartAt 2 bC ∅ x (LinearMap.ker (ContinuousLinearMap.proj idx).toLinearMap) := by
  have hxi : x idx = 0 := by simpa [hbC] using hx
  let Φ : R2 → (Fin 1 → ℝ) × (Fin (2 - 1) → ℝ) := fun y => L (y - x)
  let Ψ : (Fin 1 → ℝ) × (Fin (2 - 1) → ℝ) → R2 := fun z => x + L.symm z
  have hΦd : HasFDerivAt Φ L.toContinuousLinearMap x := by
    have hs : HasFDerivAt (fun y => y - x) (ContinuousLinearMap.id ℝ R2) x := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const x x)
    exact L.hasFDerivAt.comp x hs
  refine ⟨1, by omega, Set.univ, Set.univ, Φ, Ψ, isOpen_univ, trivial, isOpen_univ, trivial,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Φ]
  · simp [Ψ]
  · exact (L.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  · exact (contDiff_const.add L.symm.contDiff).contDiffOn
  · intro y _; exact ⟨trivial, by simp [Φ, Ψ]⟩
  · intro z _; exact ⟨trivial, by simp [Φ, Ψ]⟩
  · ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hΦd.fderiv]
    change v idx = 0 ↔ (L v).2 = 0
    constructor
    · intro hv
      ext j
      fin_cases j
      simpa [hL2] using hv
    · intro hv
      have := congrFun hv 0
      simpa [hL2] using this
  · intro _
    refine ⟨?_, by simp⟩
    ext z
    constructor
    · rintro ⟨y, ⟨hyb, _⟩, rfl⟩
      refine ⟨trivial, ?_⟩
      ext j
      fin_cases j
      change (L (y - x)).2 0 = 0
      rw [hL2, Pi.sub_apply, hxi, sub_zero]
      simpa [hbC] using hyb
    · rintro ⟨_, hz2⟩
      refine ⟨Ψ z, ⟨?_, trivial⟩, by simp [Φ, Ψ]⟩
      have h1 : (Ψ z) idx = (L (L.symm z)).2 0 := by
        rw [hL2]
        change x idx + (L.symm z) idx = (L.symm z) idx
        rw [hxi, zero_add]
      rw [L.apply_symm_apply] at h1
      rw [hbC]
      change (Ψ z) idx = 0
      rw [h1, hz2]
      rfl
  · intro h; exact False.elim h

private def L_bM : R2 ≃L[ℝ] (Fin 1 → ℝ) × (Fin (2 - 1) → ℝ) where
  toFun p := (fun _ => p 1, fun _ => p 0)
  invFun z := fun i => if i = 0 then z.2 0 else z.1 0
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv z := Prod.ext (funext fun j => by fin_cases j; rfl) (funext fun j => by fin_cases j; rfl)
  map_add' p q := by ext <;> rfl
  map_smul' c p := by ext <;> rfl
  continuous_toFun :=
    (continuous_pi fun _ => continuous_apply 1).prodMk (continuous_pi fun _ => continuous_apply 0)
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply 0).comp continuous_snd
    · exact (continuous_apply 0).comp continuous_fst

private def L_bA : R2 ≃L[ℝ] (Fin 1 → ℝ) × (Fin (2 - 1) → ℝ) where
  toFun p := (fun _ => p 0, fun _ => p 1)
  invFun z := fun i => if i = 0 then z.1 0 else z.2 0
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv z := Prod.ext (funext fun j => by fin_cases j; rfl) (funext fun j => by fin_cases j; rfl)
  map_add' p q := by ext <;> rfl
  map_smul' c p := by ext <;> rfl
  continuous_toFun :=
    (continuous_pi fun _ => continuous_apply 0).prodMk (continuous_pi fun _ => continuous_apply 1)
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply 0).comp continuous_fst
    · exact (continuous_apply 0).comp continuous_snd

private lemma id_fderiv (x : R2) : fderiv ℝ (id : R2 → R2) x = ContinuousLinearMap.id ℝ R2 :=
  fderiv_id

private lemma no_chart_at_corner (bQ : Set R2) :
    ¬ ∃ T, IsSliceChartAt 2 (M0 ∩ A0) bQ 0 T := by
  rintro ⟨T, dim, hdim, U, V, Φ, Ψ, hUopen, h0U, hVopen, h0V, hΦ0, hΨ0, hΦc, hΨc,
    hUV, hVU, _, hInt, hBdry⟩
  have hQsub : Φ '' ((M0 ∩ A0) ∩ U) ⊆ V ∩ {z | z.2 = 0} := by
    by_cases hb : (0 : R2) ∈ bQ
    · rcases hBdry hb with ⟨hpos, h1, _⟩
      rw [h1]
      exact fun _ ⟨hV, _, h2⟩ => ⟨hV, h2⟩
    · rw [(hInt hb).1]
  have hdim_eq : dim = 2 := by
    by_contra hne
    have hlt : dim < 2 := lt_of_le_of_ne hdim hne
    have hsub_pos : 0 < 2 - dim := Nat.sub_pos_of_lt hlt
    obtain ⟨r, hrpos, hrU⟩ := Metric.isOpen_iff.mp hUopen 0 h0U
    let p0 : R2 := fun _ => r / 2
    let Wb : Set R2 := Metric.ball p0 (r / 4)
    have hWb_sub : Wb ⊆ (M0 ∩ A0) ∩ U := by
      intro y hy
      have hy_dist : dist y p0 < r / 4 := hy
      have h0p : dist p0 0 < r / 4 + r / 2 := by
        have hp_norm : dist p0 0 < 3 * r / 4 := by
          rw [dist_zero_right, Pi.norm_def]
          refine NNReal.coe_lt_coe.mpr ((Finset.sup_lt_iff (a := (⟨3 * r / 4, by positivity⟩ : NNReal))
            (show (⊥ : NNReal) < ⟨3 * r / 4, by positivity⟩ from Subtype.mk_lt_mk.mpr (by positivity))).mpr
            fun j _ => ?_)
          refine NNReal.coe_lt_coe.mp ?_
          rw [coe_nnnorm]
          change ‖r / 2‖ < 3 * r / 4
          rw [Real.norm_of_nonneg (by positivity)]
          linarith
        linarith
      have hyU : y ∈ U := hrU <| by
        change dist y 0 < r
        linarith [dist_triangle y p0 0]
      have hy_comp : ∀ i : Fin 2, ‖y i - p0 i‖ < r / 4 := fun i =>
        (norm_le_pi_norm (y - p0) i).trans_lt hy_dist
      have hy0 : 0 ≤ y 0 := by
        have := abs_lt.mp (hy_comp 0)
        linarith [show p0 0 = r / 2 from rfl]
      have hy1 : 0 ≤ y 1 := by
        have := abs_lt.mp (hy_comp 1)
        linarith [show p0 1 = r / 2 from rfl]
      exact ⟨⟨hy0, hy1⟩, hyU⟩
    have hp0_mem : p0 ∈ Wb := Metric.mem_ball_self (by positivity)
    have hp0U : p0 ∈ U := (hWb_sub hp0_mem).2
    have hpre_open : IsOpen (V ∩ Ψ ⁻¹' Wb) :=
      hΨc.continuousOn.isOpen_inter_preimage hVopen Metric.isOpen_ball
    have hz0_in : Φ p0 ∈ V ∩ Ψ ⁻¹' Wb := by
      refine ⟨(hUV p0 hp0U).1, ?_⟩
      change Ψ (Φ p0) ∈ Wb
      rw [(hUV p0 hp0U).2]
      exact hp0_mem
    have hz0_snd : (Φ p0).2 = 0 :=
      (hQsub ⟨p0, hWb_sub hp0_mem, rfl⟩).2
    obtain ⟨ε, hεpos, hεV⟩ := Metric.isOpen_iff.mp hpre_open (Φ p0) hz0_in
    let k0 : Fin (2 - dim) := ⟨0, hsub_pos⟩
    let z1 : (Fin dim → ℝ) × (Fin (2 - dim) → ℝ) :=
      ((Φ p0).1, Function.update (Φ p0).2 k0 (ε / 2))
    have hz1_dist : dist z1 (Φ p0) < ε := by
      refine max_lt (by simpa [z1, dist_self] using hεpos) ?_
      rw [dist_eq_norm, Pi.norm_def]
      refine NNReal.coe_lt_coe.mpr ((Finset.sup_lt_iff (a := (⟨ε, hεpos.le⟩ : NNReal))
        (show (⊥ : NNReal) < ⟨ε, hεpos.le⟩ from Subtype.mk_lt_mk.mpr hεpos)).mpr fun j _ => ?_)
      refine NNReal.coe_lt_coe.mp ?_
      rw [coe_nnnorm]
      by_cases hj : j = k0
      · subst hj
        simp only [z1, Pi.sub_apply, Function.update_self, hz0_snd, Pi.zero_apply, sub_zero,
          Real.norm_of_nonneg (by positivity : 0 ≤ ε / 2)]
        change ε / 2 < ε
        linarith
      · simp only [z1, hz0_snd]
        rw [Pi.sub_apply, Function.update_of_ne hj, Pi.zero_apply, sub_zero, norm_zero]
        exact hεpos
    have hz1_mem := hεV hz1_dist
    have hΨz1_Q : Ψ z1 ∈ (M0 ∩ A0) ∩ U := hWb_sub hz1_mem.2
    have hz1_snd : z1.2 = 0 := by
      have hz1_eq := (hVU z1 hz1_mem.1).2
      have hmem := hQsub ⟨Ψ z1, hΨz1_Q, hz1_eq⟩
      exact hmem.2
    have hk0_zero : z1.2 k0 = 0 := congrFun hz1_snd k0
    have hk0_pos : z1.2 k0 = ε / 2 := Function.update_self k0 (ε / 2) (Φ p0).2
    linarith
  have hv_exists : ∃ (v : Fin dim → ℝ) (δ : ℝ),
      v ≠ 0 ∧ 0 < δ ∧
      ∀ t : ℝ, |t| < δ →
        (t • v, (0 : Fin (2 - dim) → ℝ)) ∈ V ∧
        Ψ (t • v, (0 : Fin (2 - dim) → ℝ)) ∈ M0 ∩ A0 := by
    by_cases hb : (0 : R2) ∈ bQ
    · rcases hBdry hb with ⟨hpos, h1, _⟩
      let i0 : Fin dim := ⟨0, hpos⟩
      let i1 : Fin dim := ⟨1, by omega⟩
      let v : Fin dim → ℝ := fun i => if i = i0 then 0 else 1
      have hv0 : v i1 = 1 := by
        have hne : i1 ≠ i0 := by
          intro h
          have := congrArg Fin.val h
          simp [i0, i1] at this
        simp [v, hne]
      have hv_ne : v ≠ 0 := fun h => by
        have := congrFun h i1
        rw [hv0] at this
        exact one_ne_zero this
      let g : ℝ → (Fin dim → ℝ) × (Fin (2 - dim) → ℝ) := fun t => (t • v, 0)
      have hgcont : Continuous g :=
        (continuous_id.smul continuous_const).prodMk continuous_const
      have hpre : IsOpen (g ⁻¹' V) := hVopen.preimage hgcont
      have h0pre : (0 : ℝ) ∈ g ⁻¹' V := by
        change ((0 : ℝ) • v, (0 : Fin (2 - dim) → ℝ)) ∈ V
        rw [zero_smul]
        exact h0V
      obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.mp hpre 0 h0pre
      refine ⟨v, δ, hv_ne, hδpos, fun t ht => ?_⟩
      have htV : g t ∈ V := hδ (by simpa [Real.dist_eq, abs_lt] using ht)
      have ht_mem : g t ∈ V ∩ {z | 0 ≤ z.1 i0 ∧ z.2 = 0} := by
        refine ⟨htV, ?_, rfl⟩
        change (t • v) i0 ≥ 0
        simp [v, i0]
      rw [← h1] at ht_mem
      rcases ht_mem with ⟨y, ⟨hyQ, hyU⟩, hyΦ⟩
      have hΨg : Ψ (g t) = y := by rw [← hyΦ, (hUV y hyU).2]
      refine ⟨htV, ?_⟩
      change Ψ (g t) ∈ M0 ∩ A0
      rw [hΨg]
      exact hyQ
    · let i0 : Fin dim := ⟨0, by omega⟩
      let v : Fin dim → ℝ := fun _ => 1
      have hv0 : v i0 = 1 := rfl
      have hv_ne : v ≠ 0 := fun h => by
        have := congrFun h i0
        rw [hv0] at this
        exact one_ne_zero this
      let g : ℝ → (Fin dim → ℝ) × (Fin (2 - dim) → ℝ) := fun t => (t • v, 0)
      have hgcont : Continuous g :=
        (continuous_id.smul continuous_const).prodMk continuous_const
      have hpre : IsOpen (g ⁻¹' V) := hVopen.preimage hgcont
      have h0pre : (0 : ℝ) ∈ g ⁻¹' V := by
        change ((0 : ℝ) • v, (0 : Fin (2 - dim) → ℝ)) ∈ V
        rw [zero_smul]
        exact h0V
      obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.mp hpre 0 h0pre
      refine ⟨v, δ, hv_ne, hδpos, fun t ht => ?_⟩
      have htV : g t ∈ V := hδ (by simpa [Real.dist_eq, abs_lt] using ht)
      have ht_mem : g t ∈ V ∩ {z | z.2 = 0} := ⟨htV, rfl⟩
      rw [← (hInt hb).1] at ht_mem
      rcases ht_mem with ⟨y, ⟨hyQ, hyU⟩, hyΦ⟩
      have hΨg : Ψ (g t) = y := by rw [← hyΦ, (hUV y hyU).2]
      refine ⟨htV, ?_⟩
      change Ψ (g t) ∈ M0 ∩ A0
      rw [hΨg]
      exact hyQ
  rcases hv_exists with ⟨v, δ, hv_ne, hδpos, hv_mem⟩
  have hΨd : DifferentiableAt ℝ Ψ 0 :=
    (hΨc.differentiableOn one_ne_zero 0 h0V).differentiableAt (hVopen.mem_nhds h0V)
  have hΦd : DifferentiableAt ℝ Φ 0 :=
    (hΦc.differentiableOn one_ne_zero 0 h0U).differentiableAt (hUopen.mem_nhds h0U)
  let g : ℝ → (Fin dim → ℝ) × (Fin (2 - dim) → ℝ) := fun t => (t • v, 0)
  have hg_deriv : HasDerivAt g (v, (0 : Fin (2 - dim) → ℝ)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact h1.prodMk (hasDerivAt_const 0 _)
  let γ : ℝ → R2 := fun t => Ψ (g t)
  have hg0 : g 0 = 0 := Prod.ext (zero_smul ℝ v) rfl
  have hΨd' : DifferentiableAt ℝ Ψ (g 0) := by rwa [hg0]
  have hγ : HasDerivAt γ (fderiv ℝ Ψ 0 (v, 0)) 0 := by
    have h1 := hΨd'.hasFDerivAt.comp_hasDerivAt 0 hg_deriv
    rwa [hg0] at h1
  have hγ' : HasDerivAt γ (fderiv ℝ Ψ 0 (v, 0)) (-(0 : ℝ)) := by
    rw [neg_zero]
    exact hγ
  have hγ_neg : HasDerivAt (fun t => γ (-t)) (-fderiv ℝ Ψ 0 (v, 0)) 0 := by
    have h1 := hγ'.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using h1
  have hL0 : fderiv ℝ Ψ 0 (v, 0) = 0 := by
    ext i
    have htend1 : Filter.Tendsto (fun t => slope γ 0 t i) (𝓝[>] (0 : ℝ))
        (𝓝 (fderiv ℝ Ψ 0 (v, 0) i)) :=
      ((continuous_apply i).tendsto _).comp
        ((hasDerivAt_iff_tendsto_slope.mp hγ).mono_left (nhdsGT_le_nhdsNE (a := (0 : ℝ))))
    have htend2 : Filter.Tendsto (fun t => slope (fun s => γ (-s)) 0 t i) (𝓝[>] (0 : ℝ))
        (𝓝 ((-fderiv ℝ Ψ 0 (v, 0)) i)) :=
      ((continuous_apply i).tendsto _).comp
        ((hasDerivAt_iff_tendsto_slope.mp hγ_neg).mono_left (nhdsGT_le_nhdsNE (a := (0 : ℝ))))
    have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope γ 0 t i := by
      filter_upwards [Ioo_mem_nhdsGT hδpos] with t ht
      have hgt : 0 < t := ht.1
      have habs : |t| < δ := abs_lt.mpr ⟨by linarith, ht.2⟩
      have hQ := (hv_mem t habs).2
      have hγ0 : γ 0 = 0 := by change Ψ (g 0) = 0; rw [hg0, hΨ0]
      rw [slope_def_module, hγ0, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply,
        sub_zero, sub_zero]
      refine mul_nonneg (inv_nonneg.mpr hgt.le) ?_
      change 0 ≤ Ψ (t • v, 0) i
      fin_cases i
      · exact hQ.1
      · exact hQ.2
    have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope (fun s => γ (-s)) 0 t i := by
      filter_upwards [Ioo_mem_nhdsGT hδpos] with t ht
      have hgt : 0 < t := ht.1
      have habs : |-t| < δ := by rw [abs_neg]; exact abs_lt.mpr ⟨by linarith, ht.2⟩
      have hQ := (hv_mem (-t) habs).2
      have hγ0 : γ (-0) = 0 := by rw [neg_zero]; change Ψ (g 0) = 0; rw [hg0, hΨ0]
      rw [slope_def_module, hγ0, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply,
        sub_zero, sub_zero]
      refine mul_nonneg (inv_nonneg.mpr hgt.le) ?_
      change 0 ≤ Ψ ((-t) • v, 0) i
      fin_cases i
      · exact hQ.1
      · exact hQ.2
    have h1 : 0 ≤ fderiv ℝ Ψ 0 (v, 0) i := ge_of_tendsto htend1 hev1
    have h2 : 0 ≤ -fderiv ℝ Ψ 0 (v, 0) i := ge_of_tendsto htend2 hev2
    change fderiv ℝ Ψ 0 (v, 0) i = 0
    change 0 ≤ -(fderiv ℝ Ψ 0 (v, 0) i) at h2
    linarith
  have hcomp : HasFDerivAt (Φ ∘ Ψ)
      (ContinuousLinearMap.id ℝ ((Fin dim → ℝ) × (Fin (2 - dim) → ℝ))) 0 := by
    have hev : Φ ∘ Ψ =ᶠ[nhds 0] id := by
      filter_upwards [hVopen.mem_nhds h0V] with z hz
      exact (hVU z hz).2
    exact (hasFDerivAt_id 0).congr_of_eventuallyEq hev
  have hchain : HasFDerivAt (Φ ∘ Ψ) ((fderiv ℝ Φ 0).comp (fderiv ℝ Ψ 0)) 0 := by
    have hΦd' : DifferentiableAt ℝ Φ (Ψ 0) := by rwa [hΨ0]
    have h1 := hΦd'.hasFDerivAt.comp 0 hΨd.hasFDerivAt
    rwa [hΨ0] at h1
  have hid_eq := hcomp.unique hchain
  have hvz : ((v, (0 : Fin (2 - dim) → ℝ))) = 0 := by
    have := congrArg (fun L : ((Fin dim → ℝ) × (Fin (2 - dim) → ℝ)) →L[ℝ] _ =>
      L (v, 0)) hid_eq
    simpa [hL0] using this
  exact hv_ne (congrArg Prod.fst hvz)

end

end OMA.P_mo_419021

open OMA.P_mo_419021 OMA.S_mo_419021 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419021.main) := by
  intro hmain
  have ht1 : Transversal id M0 bM0 A0 bA0 := fun x hxM hxA =>
    ⟨⊤, ⊤,
      fullChartAt_halfspace (ContinuousLinearEquiv.refl ℝ R2) 0 (fun _ => rfl)
        M0 bM0 rfl rfl x hxM,
      fullChartAt_halfspace swapCLE 1 (fun _ => rfl) A0 bA0 rfl rfl x hxA,
      by simp⟩
  have ht2 : Transversal id M0 bM0 bA0 ∅ := fun x hxM hxbA =>
    ⟨⊤, _,
      fullChartAt_halfspace (ContinuousLinearEquiv.refl ℝ R2) 0 (fun _ => rfl)
        M0 bM0 rfl rfl x hxM,
      bdryChartAt 1 bA0 rfl L_bA (fun _ => rfl) x hxbA,
      by simp⟩
  have ht3 : Transversal id bM0 ∅ A0 bA0 := fun x hxbM hxA =>
    ⟨_, ⊤,
      bdryChartAt 0 bM0 rfl L_bM (fun _ => rfl) x hxbM,
      fullChartAt_halfspace swapCLE 1 (fun _ => rfl) A0 bA0 rfl rfl x hxA,
      by simp⟩
  have ht4 : Transversal id bM0 ∅ bA0 ∅ := fun x hxbM hxbA => by
    refine ⟨_, _,
      bdryChartAt 0 bM0 rfl L_bM (fun _ => rfl) x hxbM,
      bdryChartAt 1 bA0 rfl L_bA (fun _ => rfl) x hxbA,
      ?_⟩
    rw [id_fderiv, ContinuousLinearMap.coe_id, Submodule.map_id, Submodule.eq_top_iff']
    intro w
    have hw : w = (fun i : Fin 2 => if i = 0 then 0 else w 1) +
        (fun i : Fin 2 => if i = 0 then w 0 else 0) := by
      ext i; fin_cases i <;> simp
    rw [hw]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [LinearMap.mem_ker]; rfl
    · rw [LinearMap.mem_ker]; rfl
  have hQ := hmain 2 2 M0 bM0 A0 bA0 id M0_sub A0_sub bM0_nonempty bA0_nonempty
    contDiff_id ht1 ht2 ht3 ht4
  exact no_chart_at_corner _ (hQ.2 0 ⟨by simp [M0], by simp [A0]⟩)
