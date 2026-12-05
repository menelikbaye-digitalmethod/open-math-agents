import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-! Global characteristic flow. The vector field `(v(p), k(E + v × B))` is smooth on the slab,
bounded by `1 + |k| C`, hence Lipschitz on every ball for `t ∈ [0, T]`; Picard–Lindelöf on a ball
of radius `(1 + |k| C) T + 1` gives solutions on all of `[0, T]` from any time, uniqueness makes
the flow surjective and locally equal to the continuous local flow, and the transport equation
makes `f` constant along characteristics. -/

namespace OMA.VMH3

open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations Set Metric
open scoped ContDiff NNReal Topology

/-- Relativistic velocity. -/
noncomputable def vel (p : Vec) : Vec := (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • p

lemma norm_vel_le (p : Vec) : ‖vel p‖ ≤ 1 := by
  have hq : 0 < Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hle : ‖p‖ ≤ Real.sqrt (1 + ‖p‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  rw [vel, norm_smul, norm_inv, Real.norm_of_nonneg hq.le, inv_mul_le_iff₀ hq, mul_one]
  exact hle

lemma contDiff_vel : ContDiff ℝ ∞ vel := by
  have h1 : ContDiff ℝ ∞ (fun p : Vec => Real.sqrt (1 + ‖p‖ ^ 2)) :=
    ContDiff.sqrt (contDiff_const.add (contDiff_norm_sq ℝ)) (fun p => by positivity)
  have h2 : ContDiff ℝ ∞ (fun p : Vec => (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹) :=
    h1.inv (fun p => (Real.sqrt_pos.2 (by positivity)).ne')
  exact h2.smul contDiff_id

lemma cross_apply (a b : Vec) :
    cross a b 0 = a 1 * b 2 - a 2 * b 1 ∧ cross a b 1 = a 2 * b 0 - a 0 * b 2 ∧
      cross a b 2 = a 0 * b 1 - a 1 * b 0 := by
  refine ⟨rfl, rfl, rfl⟩

lemma norm_cross_le (a b : Vec) : ‖cross a b‖ ≤ ‖a‖ * ‖b‖ := by
  obtain ⟨h0, h1, h2⟩ := cross_apply a b
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, h0, h1, h2]
  nlinarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]

lemma contDiff_cross : ContDiff ℝ ∞ (fun z : Vec × Vec => cross z.1 z.2) := by
  apply contDiff_euclidean.mpr
  intro i; fin_cases i
  · change ContDiff ℝ ∞ (fun z : Vec × Vec => z.1 1 * z.2 2 - z.1 2 * z.2 1); fun_prop
  · change ContDiff ℝ ∞ (fun z : Vec × Vec => z.1 2 * z.2 0 - z.1 0 * z.2 2); fun_prop
  · change ContDiff ℝ ∞ (fun z : Vec × Vec => z.1 0 * z.2 1 - z.1 1 * z.2 0); fun_prop

/-- The characteristic vector field. -/
noncomputable def Psi (E B : Field) (k : ℝ) (t : ℝ) (z : Phase) : Phase :=
  (vel z.2, k • (E (t, z.1) + cross (vel z.2) (B (t, z.1))))

lemma norm_Psi_le (E B : Field) (k C : ℝ) (t : ℝ) (z : Phase)
    (hC : ‖E (t, z.1)‖ + ‖B (t, z.1)‖ ≤ C) : ‖Psi E B k t z‖ ≤ 1 + |k| * C := by
  have hv := norm_vel_le z.2
  have hF : ‖k • (E (t, z.1) + cross (vel z.2) (B (t, z.1)))‖ ≤ |k| * C := by
    rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg k)
    calc ‖E (t, z.1) + cross (vel z.2) (B (t, z.1))‖
        ≤ ‖E (t, z.1)‖ + ‖cross (vel z.2) (B (t, z.1))‖ := norm_add_le _ _
      _ ≤ ‖E (t, z.1)‖ + ‖vel z.2‖ * ‖B (t, z.1)‖ := by gcongr; exact norm_cross_le _ _
      _ ≤ ‖E (t, z.1)‖ + 1 * ‖B (t, z.1)‖ := by gcongr
      _ ≤ C := by linarith
  have h0 : 0 ≤ |k| * C := (norm_nonneg _).trans hF
  rw [Psi, Prod.norm_def]
  exact max_le (by linarith) (by linarith)

lemma contDiffOn_Psi (E B : Field) (k T : ℝ)
    (hE : ContDiffOn ℝ ∞ E (fieldSlab T)) (hB : ContDiffOn ℝ ∞ B (fieldSlab T)) :
    ContDiffOn ℝ ∞ (fun w : ℝ × Phase => Psi E B k w.1 w.2) {w | w.1 ∈ Icc 0 T} := by
  have hproj : ContDiff ℝ ∞ (fun w : ℝ × Phase => (w.1, w.2.1)) := by fun_prop
  have hmaps : MapsTo (fun w : ℝ × Phase => (w.1, w.2.1)) {w | w.1 ∈ Icc 0 T} (fieldSlab T) :=
    fun w hw => hw
  have hE' := hE.comp hproj.contDiffOn hmaps
  have hB' := hB.comp hproj.contDiffOn hmaps
  have hv : ContDiff ℝ ∞ (fun w : ℝ × Phase => vel w.2.2) := contDiff_vel.comp (by fun_prop)
  unfold Psi
  apply ContDiffOn.prodMk hv.contDiffOn
  apply ContDiffOn.const_smul
  apply hE'.add
  exact contDiff_cross.comp_contDiffOn (hv.contDiffOn.prodMk hB')


lemma Icc_mem_nhdsGE' {T t : ℝ} (ht : t ∈ Ico 0 T) : Icc 0 T ∈ 𝓝[≥] t :=
  mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, ht.2, fun x hx => ⟨ht.1.trans hx.2, hx.1.le⟩⟩

section flow

variable (E B : Field) (k T C : ℝ)

/-- A solution of the characteristic system on `[0, T]`. -/
def IsSol (γ : ℝ → Phase) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (Psi E B k t (γ t)) (Icc 0 T) t

variable {E B k T C}

lemma lip_Psi (hE : ContDiffOn ℝ ∞ E (fieldSlab T)) (hB : ContDiffOn ℝ ∞ B (fieldSlab T))
    (R : ℝ) : ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith K (Psi E B k t) (closedBall (0 : Phase) R) := by
  have hsub : Icc 0 T ×ˢ closedBall (0 : Phase) R ⊆ {w : ℝ × Phase | w.1 ∈ Icc 0 T} :=
    fun w hw => hw.1
  obtain ⟨K, hK⟩ := ((contDiffOn_Psi E B k T hE hB).mono hsub).exists_lipschitzOnWith
    (by simp) ((convex_Icc 0 T).prod (convex_closedBall 0 R))
    (isCompact_Icc.prod (isCompact_closedBall 0 R))
  refine ⟨K, fun t ht => LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have := hK.dist_le_mul (t, x) ⟨ht, hx⟩ (t, y) ⟨ht, hy⟩
  simpa [Prod.dist_eq] using this

lemma contOn_Psi (hE : ContDiffOn ℝ ∞ E (fieldSlab T)) (hB : ContDiffOn ℝ ∞ B (fieldSlab T))
    (z : Phase) : ContinuousOn (fun t => Psi E B k t z) (Icc 0 T) :=
  (contDiffOn_Psi E B k T hE hB).continuousOn.comp (f := fun t : ℝ => (t, z))
    (by fun_prop : Continuous fun t : ℝ => (t, z)).continuousOn (fun t ht => ht)


lemma sol_dev (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C)
    {γ : ℝ → Phase} (hγ : IsSol E B k T γ) :
    ∀ t ∈ Icc 0 T, ‖γ t - γ 0‖ ≤ (1 + |k| * C) * t := by
  intro t ht
  have := norm_image_sub_le_of_norm_deriv_le_segment' hγ
    (fun s hs => norm_Psi_le E B k C s _ (hC s (Ico_subset_Icc_self hs) _)) t ht
  simpa using this

lemma sol_unique (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C)
    (hE : ContDiffOn ℝ ∞ E (fieldSlab T)) (hB : ContDiffOn ℝ ∞ B (fieldSlab T))
    {γ₁ γ₂ : ℝ → Phase} (h₁ : IsSol E B k T γ₁) (h₂ : IsSol E B k T γ₂) (h0 : γ₁ 0 = γ₂ 0) :
    EqOn γ₁ γ₂ (Icc 0 T) := by
  set R := ‖γ₁ 0‖ + (1 + |k| * C) * T
  obtain ⟨K, hK⟩ := lip_Psi (k := k) hE hB R
  have mem : ∀ γ : ℝ → Phase, IsSol E B k T γ → γ 0 = γ₁ 0 →
      ∀ t ∈ Ico 0 T, γ t ∈ closedBall (0 : Phase) R := by
    intro γ hγ hγ0 t ht
    have hd := sol_dev hC hγ t (Ico_subset_Icc_self ht)
    rw [hγ0] at hd
    have hC0 : 0 ≤ 1 + |k| * C := by
      have := norm_Psi_le E B k C 0 0 (hC 0 ⟨le_rfl, ht.1.trans ht.2.le⟩ _)
      exact (norm_nonneg _).trans this
    rw [mem_closedBall, dist_zero_right]
    calc ‖γ t‖ = ‖(γ t - γ₁ 0) + γ₁ 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖γ t - γ₁ 0‖ + ‖γ₁ 0‖ := norm_add_le _ _
      _ ≤ (1 + |k| * C) * t + ‖γ₁ 0‖ := by linarith
      _ ≤ R := by
          have : (1 + |k| * C) * t ≤ (1 + |k| * C) * T :=
            mul_le_mul_of_nonneg_left ht.2.le hC0
          linarith
  have deriv : ∀ γ : ℝ → Phase, IsSol E B k T γ →
      ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (Psi E B k t (γ t)) (Ici t) t :=
    fun γ hγ t ht => (hγ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE' ht)
  have cont : ∀ γ : ℝ → Phase, IsSol E B k T γ → ContinuousOn γ (Icc 0 T) :=
    fun γ hγ t ht => (hγ t ht).continuousWithinAt
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => closedBall (0 : Phase) R)
    (fun t ht => hK t (Ico_subset_Icc_self ht)) (cont γ₁ h₁) (deriv γ₁ h₁) (mem γ₁ h₁ rfl)
    (cont γ₂ h₂) (deriv γ₂ h₂) (mem γ₂ h₂ h0.symm) h0


lemma C_nonneg (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C)
    (hT : 0 < T) : 0 ≤ C :=
  le_trans (by positivity) (hC 0 ⟨le_rfl, hT.le⟩ 0)

lemma isPL (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C)
    (hT : 0 < T) (hE : ContDiffOn ℝ ∞ E (fieldSlab T))
    (hB : ContDiffOn ℝ ∞ B (fieldSlab T)) (t₁ : Icc (0 : ℝ) T) (w : Phase) :
    ∃ K : ℝ≥0, IsPicardLindelof (Psi E B k) t₁ w
      (Real.toNNReal ((1 + |k| * C) * T + 1)) 1 (Real.toNNReal (1 + |k| * C)) K := by
  have hC0 := C_nonneg hC hT
  obtain ⟨K, hK⟩ := lip_Psi (k := k) hE hB (‖w‖ + ((1 + |k| * C) * T + 1))
  refine ⟨K, ⟨fun t ht => (hK t ht).mono ?_, fun x _ => contOn_Psi hE hB x,
    fun t ht x _ => (norm_Psi_le E B k C t x (hC t ht _)).trans (Real.le_coe_toNNReal _), ?_⟩⟩
  · apply closedBall_subset_closedBall'
    rw [dist_zero_right, Real.coe_toNNReal _ (by positivity)]
    linarith
  · rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), NNReal.coe_one]
    have h1 : max (T - t₁) (t₁ - 0) ≤ T := max_le (by linarith [t₁.2.1]) (by linarith [t₁.2.2])
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + |k| * C by positivity)
    linarith

lemma exists_sol (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C)
    (hT : 0 < T) (hE : ContDiffOn ℝ ∞ E (fieldSlab T))
    (hB : ContDiffOn ℝ ∞ B (fieldSlab T)) (t₁ : ℝ) (ht₁ : t₁ ∈ Icc 0 T) (w : Phase) :
    ∃ γ : ℝ → Phase, γ t₁ = w ∧ IsSol E B k T γ := by
  obtain ⟨K, hK⟩ := isPL hC hT hE hB ⟨t₁, ht₁⟩ w
  exact hK.exists_eq_forall_mem_Icc_hasDerivWithinAt (mem_closedBall_self zero_le_one)

lemma local_flow (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C)
    (hT : 0 < T) (hE : ContDiffOn ℝ ∞ E (fieldSlab T))
    (hB : ContDiffOn ℝ ∞ B (fieldSlab T)) (z₀ : Phase) :
    ∃ β : Phase × ℝ → Phase, (∀ x ∈ closedBall z₀ 1, β (x, 0) = x ∧
      IsSol E B k T (fun t => β (x, t))) ∧ ContinuousOn β (closedBall z₀ 1 ×ˢ Icc 0 T) := by
  obtain ⟨K, hK⟩ := isPL hC hT hE hB ⟨0, le_rfl, hT.le⟩ z₀
  obtain ⟨β, hβ, hcont⟩ := hK.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  refine ⟨β, fun x hx => ⟨(hβ x (by simpa using hx)).1, (hβ x (by simpa using hx)).2⟩, ?_⟩
  simpa using hcont


lemma norm_Psi_snd_le (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C)
    (t : ℝ) (z : Phase) (ht : t ∈ Icc 0 T) :
    ‖(Psi E B k t z).2‖ ≤ |k| * C := by
  have hv := norm_vel_le z.2
  have hCt := hC t ht z.1
  show ‖k • (E (t, z.1) + cross (vel z.2) (B (t, z.1)))‖ ≤ |k| * C
  rw [norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg k)
  calc ‖E (t, z.1) + cross (vel z.2) (B (t, z.1))‖
      ≤ ‖E (t, z.1)‖ + ‖cross (vel z.2) (B (t, z.1))‖ := norm_add_le _ _
    _ ≤ ‖E (t, z.1)‖ + ‖vel z.2‖ * ‖B (t, z.1)‖ := by gcongr; exact norm_cross_le _ _
    _ ≤ ‖E (t, z.1)‖ + 1 * ‖B (t, z.1)‖ := by gcongr
    _ ≤ C := by linarith


lemma flow_cont (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C) (hT : 0 < T) (hE : ContDiffOn ℝ ∞ E (fieldSlab T)) (hB : ContDiffOn ℝ ∞ B (fieldSlab T))
    (γ : Phase → ℝ → Phase) (hγ0 : ∀ z, γ z 0 = z) (hγs : ∀ z, IsSol E B k T (γ z))
    : Continuous (fun w : ℝ × Phase => γ w.2 (projIcc 0 T hT.le w.1)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, z₀⟩
  obtain ⟨β, hβ, hcont⟩ := local_flow hC hT hE hB (k := k) z₀
  set g : ℝ × Phase → Phase × ℝ := fun w => (w.2, (projIcc 0 T hT.le w.1 : ℝ))
  have hg : Continuous g := by
    have : Continuous fun w : ℝ × Phase => (projIcc 0 T hT.le w.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
    exact continuous_snd.prodMk this
  set U : Set (ℝ × Phase) := univ ×ˢ ball z₀ 1
  have hU : U ∈ 𝓝 (t₀, z₀) := prod_mem_nhds Filter.univ_mem (ball_mem_nhds z₀ one_pos)
  have hmaps : MapsTo g U (closedBall z₀ 1 ×ˢ Icc 0 T) :=
    fun w hw => ⟨ball_subset_closedBall hw.2, (projIcc 0 T hT.le w.1).2⟩
  have hcomp : ContinuousAt (β ∘ g) (t₀, z₀) :=
    ((hcont.continuousWithinAt (hmaps (mem_of_mem_nhds hU))).comp hg.continuousAt.continuousWithinAt
      hmaps).continuousAt hU
  apply hcomp.congr
  filter_upwards [hU] with w hw
  have heq := sol_unique hC hE hB (hβ w.2 (ball_subset_closedBall hw.2)).2 (hγs w.2)
    (by rw [(hβ w.2 (ball_subset_closedBall hw.2)).1, hγ0])
  exact heq (projIcc 0 T hT.le w.1).2

lemma flow_surj (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C) (hT : 0 < T) (hE : ContDiffOn ℝ ∞ E (fieldSlab T)) (hB : ContDiffOn ℝ ∞ B (fieldSlab T))
    (γ : Phase → ℝ → Phase) (hγ0 : ∀ z, γ z 0 = z) (hγs : ∀ z, IsSol E B k T (γ z))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    Function.Surjective (fun z => γ z (projIcc 0 T hT.le t)) := by
  intro w
  obtain ⟨δ, hδt, hδ⟩ := exists_sol hC hT hE hB (k := k) t ht w
  refine ⟨δ 0, ?_⟩
  have := sol_unique hC hE hB (hγs (δ 0)) hδ (hγ0 _) ht
  simp only [projIcc_of_mem hT.le ht]
  rw [this, hδt]

lemma flow_deriv (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C) (hT : 0 < T) (hE : ContDiffOn ℝ ∞ E (fieldSlab T)) (hB : ContDiffOn ℝ ∞ B (fieldSlab T))
    (γ : Phase → ℝ → Phase) (hγ0 : ∀ z, γ z 0 = z) (hγs : ∀ z, IsSol E B k T (γ z))
    (z : Phase) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => γ z (projIcc 0 T hT.le s))
      (Psi E B k t (γ z (projIcc 0 T hT.le t))) (Icc 0 T) t := by
  rw [projIcc_of_mem hT.le ht]
  exact (hγs z t ht).congr_of_mem (fun s hs => by rw [projIcc_of_mem hT.le hs]) ht

lemma flow_mom (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C) (hT : 0 < T) (hE : ContDiffOn ℝ ∞ E (fieldSlab T)) (hB : ContDiffOn ℝ ∞ B (fieldSlab T))
    (γ : Phase → ℝ → Phase) (hγ0 : ∀ z, γ z 0 = z) (hγs : ∀ z, IsSol E B k T (γ z))
    (z : Phase) (a b : ℝ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
    ‖(γ z b).2 - (γ z a).2‖ ≤ |k| * C * (b - a) := by
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.1 hb.2
  have hd : ∀ s ∈ Icc a b, HasDerivWithinAt (fun s => (γ z s).2) (Psi E B k s (γ z s)).2
      (Icc a b) s := by
    intro s hs
    have h1 := ((hγs z s (hsub hs)).mono hsub)
    exact (ContinuousLinearMap.snd ℝ Vec Vec).hasFDerivAt.comp_hasDerivWithinAt s h1
  exact norm_image_sub_le_of_norm_deriv_le_segment' hd
    (fun s hs => norm_Psi_snd_le hC s _ (hsub (Ico_subset_Icc_self hs))) b ⟨hab, le_rfl⟩

end flow

lemma decomp (D : ℝ × Phase →L[ℝ] ℝ) (u w : Vec) :
    D (1, (u, w)) = D (1, (0, 0)) + (∑ j, u j * D (0, (basis j, 0))) +
      (∑ j, w j * D (0, (0, basis j))) := by
  have key : ((1 : ℝ), (u, w)) = (1, (0, 0)) +
      (u 0 • ((0 : ℝ), (basis 0, (0 : Vec))) + u 1 • ((0 : ℝ), (basis 1, (0 : Vec))) +
        u 2 • ((0 : ℝ), (basis 2, (0 : Vec)))) +
      (w 0 • ((0 : ℝ), ((0 : Vec), basis 0)) + w 1 • ((0 : ℝ), ((0 : Vec), basis 1)) +
        w 2 • ((0 : ℝ), ((0 : Vec), basis 2))) := by
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · ext i; fin_cases i <;> simp [basis]
    · ext i; fin_cases i <;> simp [basis]
  rw [key]
  simp only [map_add, map_smul, smul_eq_mul, Fin.sum_univ_three]

lemma partial_x (f : ℝ × Phase → ℝ) (s : ℝ) (x p : Vec) (D : ℝ × Phase →L[ℝ] ℝ)
    (hD : HasFDerivAt f D (s, (x, p))) (j : Fin 3) :
    partialDeriv (fun y => f (s, y, p)) x j = D (0, (basis j, 0)) := by
  have hin : HasFDerivAt (fun y : Vec => ((s, (y, p)) : ℝ × Phase))
      ((0 : Vec →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Vec).prod 0)) x :=
    (hasFDerivAt_const s x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const p x))
  have := (hD.comp x hin).fderiv
  unfold partialDeriv
  rw [show (fun y => f (s, y, p)) = f ∘ (fun y : Vec => ((s, (y, p)) : ℝ × Phase)) from rfl,
    this]
  simp

lemma partial_p (f : ℝ × Phase → ℝ) (s : ℝ) (x p : Vec) (D : ℝ × Phase →L[ℝ] ℝ)
    (hD : HasFDerivAt f D (s, (x, p))) (j : Fin 3) :
    partialDeriv (fun w => f (s, x, w)) p j = D (0, (0, basis j)) := by
  have hin : HasFDerivAt (fun w : Vec => ((s, (x, w)) : ℝ × Phase))
      ((0 : Vec →L[ℝ] ℝ).prod ((0 : Vec →L[ℝ] Vec).prod (ContinuousLinearMap.id ℝ Vec))) p :=
    (hasFDerivAt_const s p).prodMk ((hasFDerivAt_const x p).prodMk (hasFDerivAt_id p))
  have := (hD.comp p hin).fderiv
  unfold partialDeriv
  rw [show (fun w => f (s, x, w)) = f ∘ (fun w : Vec => ((s, (x, w)) : ℝ × Phase)) from rfl,
    this]
  simp

lemma partial_t (f : ℝ × Phase → ℝ) (s : ℝ) (hs : 0 < s) (x p : Vec) (D : ℝ × Phase →L[ℝ] ℝ)
    (hD : HasFDerivAt f D (s, (x, p))) :
    derivWithin (fun r => f (r, x, p)) (Ici 0) s = D (1, (0, 0)) := by
  have hin : HasDerivAt (fun r : ℝ => ((r, (x, p)) : ℝ × Phase)) ((1 : ℝ), ((0 : Vec), (0 : Vec))) s :=
    (hasDerivAt_id s).prodMk ((hasDerivAt_const s x).prodMk (hasDerivAt_const s p))
  have := hD.comp_hasDerivAt s hin
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hs)]
  exact this.deriv

section cons

variable {E B : Field} {k T : ℝ}

lemma conserve (f : ℝ × Phase → ℝ) (hf : ContDiffOn ℝ ∞ f (densitySlab T))
    (hpde : ∀ t ∈ Ico 0 T, ∀ x p, derivWithin (fun r => f (r, x, p)) (Ici 0) t +
      (∑ j, vel p j * partialDeriv (fun y => f (t, y, p)) x j) +
      (∑ j, (Psi E B k t (x, p)).2 j * partialDeriv (fun w => f (t, x, w)) p j) = 0)
    (δ : ℝ → Phase) (hδ : IsSol E B k T δ) : ∀ t ∈ Icc 0 T, f (t, δ t) = f (0, δ 0) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | htpos
  · rw [← h0]
  have hδc : ContinuousOn δ (Icc 0 T) := fun s hs => (hδ s hs).continuousWithinAt
  have hcont : ContinuousOn (fun s => f (s, δ s)) (Icc 0 t) := by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    exact hf.continuousOn.comp (continuousOn_id.prodMk (hδc.mono hsub)) (fun s hs => hsub hs)
  have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun s => f (s, δ s)) 0 s := by
    intro s hs
    have hsT : s < T := lt_of_lt_of_le hs.2 ht.2
    have hmem : densitySlab T ∈ 𝓝 (s, δ s) :=
      continuous_fst.continuousAt.preimage_mem_nhds (Icc_mem_nhds hs.1 hsT)
    have hfd : HasFDerivAt f (fderiv ℝ f (s, δ s)) (s, δ s) :=
      ((hf.contDiffAt hmem).differentiableAt (by simp)).hasFDerivAt
    have hδd : HasDerivAt δ (Psi E B k s (δ s)) s :=
      (hδ s ⟨hs.1.le, hsT.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hsT)
    have hcomp := hfd.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hδd)
    set D := fderiv ℝ f (s, δ s)
    have hD : HasFDerivAt f D (s, ((δ s).1, (δ s).2)) := hfd
    have hp := hpde s ⟨hs.1.le, hsT⟩ (δ s).1 (δ s).2
    rw [partial_t f s hs.1 _ _ D hD] at hp
    simp only [partial_x f s _ _ D hD, partial_p f s _ _ D hD] at hp
    have h0 : D ((1 : ℝ), Psi E B k s (δ s)) = 0 := by
      have : Psi E B k s (δ s) = (vel (δ s).2, (Psi E B k s ((δ s).1, (δ s).2)).2) := rfl
      rw [this, decomp]
      exact hp
    rw [h0] at hcomp
    exact hcomp
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (fun s => f (s, δ s)) (fun _ => 0) htpos hcont
    hderiv
  have : f (t, δ t) - f (0, δ 0) = 0 := by
    have hne : t - 0 ≠ 0 := by linarith
    field_simp at heq
    linarith
  linarith

end cons

end OMA.VMH3

open OMA.VMH3 in
theorem OMA.solution :
    OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro E B f k T hT J q v F hf hE hB hpde hCex
  obtain ⟨C, hC⟩ := hCex
  choose γ hγ0 hγs using fun z => exists_sol hC hT hE hB (k := k) 0 ⟨le_rfl, hT.le⟩ z
  have hG : ∀ z, ∀ t ∈ Set.Icc 0 T, γ z (Set.projIcc 0 T hT.le t) = γ z t := fun z t ht => by
    rw [Set.projIcc_of_mem hT.le ht]
  refine ⟨fun z t => γ z (Set.projIcc 0 T hT.le t), flow_cont hC hT hE hB γ hγ0 hγs,
    fun z => ?_, fun t ht => flow_surj hC hT hE hB γ hγ0 hγs t ht, fun z t ht => ?_,
    fun z t ht => flow_deriv hC hT hE hB γ hγ0 hγs z t ht, |k| * C,
    mul_nonneg (abs_nonneg k) (C_nonneg hC hT), fun z a ha b hb => ?_⟩
  · simp only
    rw [hG z 0 ⟨le_rfl, hT.le⟩, hγ0]
  · simp only
    rw [hG z t ht, conserve f hf hpde (γ z) (hγs z) t ht, hγ0]
  · simp only
    rw [hG z a ha, hG z b hb]
    rcases le_total a b with hab | hba
    · rw [abs_of_nonneg (show (0 : ℝ) ≤ b - a by linarith)]
      exact flow_mom hC hT hE hB γ hγ0 hγs z a b ha hb hab
    · rw [abs_of_nonpos (show b - a ≤ 0 by linarith), norm_sub_rev]
      have := flow_mom hC hT hE hB γ hγ0 hγs z b a hb ha hba
      linarith
