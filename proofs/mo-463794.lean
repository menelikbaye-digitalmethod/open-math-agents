import OMAStatements.S_mo_463794

open scoped TensorProduct

namespace OMA.P_mo_463794

open OMA.S_mo_463794

private lemma isUltrametricDist_QpBar (p : ℕ) [Fact p.Prime] :
    IsUltrametricDist (QpBar p) := by
  refine IsUltrametricDist.mk fun x y z => ?_
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have hsub : x - z = (x - y) + (y - z) := by abel
  rw [hsub]
  exact isNonarchimedean_spectralNorm (K := ℚ_[p]) (L := QpBar p) (x - y) (y - z)

private lemma isUltrametricDist_Cp (p : ℕ) [Fact p.Prime] :
    IsUltrametricDist (Cp p) := by
  have : IsUltrametricDist (QpBar p) := isUltrametricDist_QpBar p
  refine IsUltrametricDist.mk fun x y z => ?_
  refine UniformSpace.Completion.induction_on₃ x y z ?_ (fun a b c => ?_)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · simp only [UniformSpace.Completion.dist_eq]
    exact dist_triangle_max a b c

private lemma norm_one_Cp (p : ℕ) [Fact p.Prime] : ‖(1 : Cp p)‖ = 1 := by
  rw [← UniformSpace.Completion.coe_one, UniformSpace.Completion.norm_coe, norm_one]

private lemma list_sum_map_neg {p : ℕ} [Fact p.Prime]
    {M L : Type*} [AddCommGroup M] [Module ℚ_[p] M] [AddCommGroup L] [Module ℚ_[p] L]
    (l : List (M × L)) :
    ((l.map fun x => (-x.1, x.2)).map fun x => x.1 ⊗ₜ[ℚ_[p]] x.2).sum =
      -(l.map fun x => x.1 ⊗ₜ[ℚ_[p]] x.2).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, TensorProduct.neg_tmul, neg_add]

private lemma list_sum_map_smul {p : ℕ} [Fact p.Prime]
    {M L : Type*} [AddCommGroup M] [Module ℚ_[p] M] [AddCommGroup L] [Module ℚ_[p] L]
    (a : ℚ_[p]) (l : List (M × L)) :
    ((l.map fun x => (a • x.1, x.2)).map fun x => x.1 ⊗ₜ[ℚ_[p]] x.2).sum =
      a • (l.map fun x => x.1 ⊗ₜ[ℚ_[p]] x.2).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, TensorProduct.smul_tmul', smul_add]

private lemma tensorNorm_set_nonempty {p : ℕ} [Fact p.Prime]
    {M L : Type*} [SeminormedAddCommGroup M] [NormedSpace ℚ_[p] M]
    [SeminormedAddCommGroup L] [NormedSpace ℚ_[p] L]
    (z : TensorProduct ℚ_[p] M L) :
    {r : ℝ | 0 ≤ r ∧ ∃ l : List (M × L),
      z = (l.map fun x => x.1 ⊗ₜ[ℚ_[p]] x.2).sum ∧ ∀ x ∈ l, ‖x.1‖ * ‖x.2‖ ≤ r}.Nonempty := by
  induction z using TensorProduct.induction_on with
  | zero =>
    exact ⟨0, le_rfl, [], by simp, by simp⟩
  | tmul m l =>
    exact ⟨‖m‖ * ‖l‖, mul_nonneg (norm_nonneg _) (norm_nonneg _), [(m, l)], by simp, by simp⟩
  | add z₁ z₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨r₁, hr₁, l₁, hl₁, hb₁⟩
    rcases ih₂ with ⟨r₂, hr₂, l₂, hl₂, hb₂⟩
    refine ⟨max r₁ r₂, le_trans hr₁ (le_max_left _ _), l₁ ++ l₂, ?_, ?_⟩
    · simp [hl₁, hl₂]
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact (hb₁ x h1).trans (le_max_left _ _)
      · exact (hb₂ x h2).trans (le_max_right _ _)

private lemma tensorNorm_bddBelow {p : ℕ} [Fact p.Prime]
    {M L : Type*} [SeminormedAddCommGroup M] [NormedSpace ℚ_[p] M]
    [SeminormedAddCommGroup L] [NormedSpace ℚ_[p] L]
    (z : TensorProduct ℚ_[p] M L) :
    BddBelow {r : ℝ | 0 ≤ r ∧ ∃ l : List (M × L),
      z = (l.map fun x => x.1 ⊗ₜ[ℚ_[p]] x.2).sum ∧ ∀ x ∈ l, ‖x.1‖ * ‖x.2‖ ≤ r} :=
  ⟨0, fun _ hr => hr.1⟩

private lemma tensorNorm_nonneg {p : ℕ} [Fact p.Prime]
    {M L : Type*} [SeminormedAddCommGroup M] [NormedSpace ℚ_[p] M]
    [SeminormedAddCommGroup L] [NormedSpace ℚ_[p] L]
    (z : TensorProduct ℚ_[p] M L) : 0 ≤ tensorNorm (p := p) z :=
  Real.sInf_nonneg fun _ hr => hr.1

private lemma tensorNorm_zero {p : ℕ} [Fact p.Prime]
    {M L : Type*} [SeminormedAddCommGroup M] [NormedSpace ℚ_[p] M]
    [SeminormedAddCommGroup L] [NormedSpace ℚ_[p] L] :
    tensorNorm (p := p) (0 : TensorProduct ℚ_[p] M L) = 0 := by
  apply le_antisymm _ (tensorNorm_nonneg 0)
  exact csInf_le (tensorNorm_bddBelow 0) ⟨le_rfl, [], by simp, by simp⟩

private lemma tensorNorm_neg {p : ℕ} [Fact p.Prime]
    {M L : Type*} [SeminormedAddCommGroup M] [NormedSpace ℚ_[p] M]
    [SeminormedAddCommGroup L] [NormedSpace ℚ_[p] L]
    (z : TensorProduct ℚ_[p] M L) :
    tensorNorm (p := p) (-z) = tensorNorm (p := p) z := by
  unfold tensorNorm
  congr 1
  ext r
  constructor
  · rintro ⟨hr, l, hl, hb⟩
    refine ⟨hr, l.map fun x => (-x.1, x.2), ?_, ?_⟩
    · rw [list_sum_map_neg, ← hl, neg_neg]
    · intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      simpa using hb y hy
  · rintro ⟨hr, l, hl, hb⟩
    refine ⟨hr, l.map fun x => (-x.1, x.2), ?_, ?_⟩
    · rw [list_sum_map_neg, ← hl]
    · intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      simpa using hb y hy

private lemma tensorNorm_add_le_max {p : ℕ} [Fact p.Prime]
    {M L : Type*} [SeminormedAddCommGroup M] [NormedSpace ℚ_[p] M]
    [SeminormedAddCommGroup L] [NormedSpace ℚ_[p] L]
    (z₁ z₂ : TensorProduct ℚ_[p] M L) :
    tensorNorm (p := p) (z₁ + z₂) ≤ max (tensorNorm (p := p) z₁) (tensorNorm (p := p) z₂) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r₁, ⟨hr₁, l₁, hl₁, hb₁⟩, hlt₁⟩ :=
    Real.lt_sInf_add_pos (tensorNorm_set_nonempty z₁) hε
  obtain ⟨r₂, ⟨hr₂, l₂, hl₂, hb₂⟩, hlt₂⟩ :=
    Real.lt_sInf_add_pos (tensorNorm_set_nonempty z₂) hε
  change r₁ < tensorNorm (p := p) z₁ + ε at hlt₁
  change r₂ < tensorNorm (p := p) z₂ + ε at hlt₂
  have hmem : max r₁ r₂ ∈ {r : ℝ | 0 ≤ r ∧ ∃ l : List (M × L),
      z₁ + z₂ = (l.map fun x => x.1 ⊗ₜ[ℚ_[p]] x.2).sum ∧ ∀ x ∈ l, ‖x.1‖ * ‖x.2‖ ≤ r} := by
    refine ⟨le_trans hr₁ (le_max_left _ _), l₁ ++ l₂, by simp [hl₁, hl₂], fun x hx => ?_⟩
    rcases List.mem_append.mp hx with h1 | h2
    · exact (hb₁ x h1).trans (le_max_left _ _)
    · exact (hb₂ x h2).trans (le_max_right _ _)
  have hle : tensorNorm (p := p) (z₁ + z₂) ≤ max r₁ r₂ :=
    csInf_le (tensorNorm_bddBelow (z₁ + z₂)) hmem
  exact hle.trans (max_le (by linarith [le_max_left (tensorNorm (p := p) z₁) (tensorNorm (p := p) z₂)])
    (by linarith [le_max_right (tensorNorm (p := p) z₁) (tensorNorm (p := p) z₂)]))

private lemma tensorNorm_smul_le {p : ℕ} [Fact p.Prime]
    {M L : Type*} [SeminormedAddCommGroup M] [NormedSpace ℚ_[p] M]
    [SeminormedAddCommGroup L] [NormedSpace ℚ_[p] L]
    (a : ℚ_[p]) (z : TensorProduct ℚ_[p] M L) :
    tensorNorm (p := p) (a • z) ≤ ‖a‖ * tensorNorm (p := p) z := by
  by_cases ha : a = 0
  · subst ha; simp [tensorNorm_zero]
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨r, ⟨hr, l, hl, hb⟩, hlt⟩ :=
      Real.lt_sInf_add_pos (tensorNorm_set_nonempty z) (div_pos hε ha_pos)
    have hmem : ‖a‖ * r ∈ {r' : ℝ | 0 ≤ r' ∧ ∃ l' : List (M × L),
        a • z = (l'.map fun x => x.1 ⊗ₜ[ℚ_[p]] x.2).sum ∧ ∀ x ∈ l', ‖x.1‖ * ‖x.2‖ ≤ r'} := by
      refine ⟨mul_nonneg ha_pos.le hr, l.map fun x => (a • x.1, x.2), ?_, ?_⟩
      · rw [list_sum_map_smul, ← hl]
      · intro x hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        dsimp only
        rw [norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hb y hy) ha_pos.le
    have hle : tensorNorm (p := p) (a • z) ≤ ‖a‖ * r :=
      csInf_le (tensorNorm_bddBelow (a • z)) hmem
    have hmul : ‖a‖ * r < ‖a‖ * tensorNorm (p := p) z + ε := by
      calc ‖a‖ * r < ‖a‖ * (tensorNorm (p := p) z + ε / ‖a‖) :=
            mul_lt_mul_of_pos_left hlt ha_pos
        _ = ‖a‖ * tensorNorm (p := p) z + ε := by field_simp
    exact hle.trans hmul.le

private lemma exists_best_approx {p : ℕ} [Fact p.Prime]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℚ_[p] L] [IsUltrametricDist L]
    (V : Submodule ℚ_[p] L) [FiniteDimensional ℚ_[p] V] (w₀ : L) :
    ∃ v₀ : V, ∀ v : V, ‖(v₀ : L) - w₀‖ ≤ ‖(v : L) - w₀‖ := by
  have : ProperSpace V := FiniteDimensional.proper ℚ_[p] V
  let K : Set V := {v : V | ‖(v : L) - w₀‖ ≤ ‖w₀‖}
  have h0K : (0 : V) ∈ K := by simp [K]
  have hK_closed : IsClosed K :=
    isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const
  have hK_sub : K ⊆ Metric.closedBall (0 : V) ‖w₀‖ := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(v : L)‖ ≤ ‖w₀‖
    have hadd : (v : L) = ((v : L) - w₀) + w₀ := by abel
    rw [hadd]
    exact (IsUltrametricDist.norm_add_le_max ((v : L) - w₀) w₀).trans (max_le hv le_rfl)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : V) ‖w₀‖).of_isClosed_subset hK_closed hK_sub
  obtain ⟨v₀, hv₀K, hv₀_min⟩ := hK_compact.exists_isMinOn ⟨0, h0K⟩
    (continuous_subtype_val.sub continuous_const).norm.continuousOn
  refine ⟨v₀, fun v => ?_⟩
  by_cases hv : v ∈ K
  · exact hv₀_min hv
  · have hlt : ‖w₀‖ < ‖(v : L) - w₀‖ := lt_of_not_ge hv
    exact hv₀K.trans hlt.le

private lemma extend_one_step {p : ℕ} [Fact p.Prime]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℚ_[p] L] [IsUltrametricDist L]
    (V : Submodule ℚ_[p] L) [FiniteDimensional ℚ_[p] V]
    (φ : V →ₗ[ℚ_[p]] ℚ_[p]) (hφ : ∀ v : V, ‖φ v‖ ≤ ‖(v : L)‖) (w₀ : L) :
    ∃ (φ' : ↥(V ⊔ Submodule.span ℚ_[p] {w₀}) →ₗ[ℚ_[p]] ℚ_[p]),
      (∀ v : V, φ' ⟨v.1, Submodule.mem_sup_left v.2⟩ = φ v) ∧
      (∀ u : ↥(V ⊔ Submodule.span ℚ_[p] {w₀}), ‖φ' u‖ ≤ ‖(u : L)‖) := by
  by_cases hw : w₀ ∈ V
  · have hsup : V ⊔ Submodule.span ℚ_[p] {w₀} = V :=
      sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw))
    let e : ↥(V ⊔ Submodule.span ℚ_[p] {w₀}) ≃ₗ[ℚ_[p]] V := LinearEquiv.ofEq _ _ hsup
    refine ⟨φ.comp e.toLinearMap, fun v => ?_, fun u => ?_⟩
    · exact congrArg φ (Subtype.ext rfl)
    · exact hφ (e u)
  · obtain ⟨v₀, hv₀⟩ := exists_best_approx V w₀
    let W := V ⊔ Submodule.span ℚ_[p] {w₀}
    let f : V × ℚ_[p] →ₗ[ℚ_[p]] W :=
      { toFun := fun x => ⟨(x.1 : L) + x.2 • w₀,
          Submodule.add_mem_sup x.1.2 (Submodule.smul_mem _ x.2 (Submodule.subset_span rfl))⟩
        map_add' := fun x y => by
          ext; simp [add_smul]; abel
        map_smul' := fun c x => by
          ext; simp [smul_add, mul_smul] }
    have hf_bij : Function.Bijective f := by
      constructor
      · intro x y hxy
        have hval : (x.1 : L) + x.2 • w₀ = (y.1 : L) + y.2 • w₀ := congrArg Subtype.val hxy
        have ha : x.2 = y.2 := by
          by_contra hne
          have hsub : (x.2 - y.2) • w₀ = (y.1 : L) - (x.1 : L) := by
            rw [sub_smul]
            apply eq_sub_of_add_eq
            calc x.2 • w₀ - y.2 • w₀ + (x.1 : L)
                = ((x.1 : L) + x.2 • w₀) - y.2 • w₀ := by abel
              _ = ((y.1 : L) + y.2 • w₀) - y.2 • w₀ := by rw [hval]
              _ = (y.1 : L) := by abel
          have hmem : w₀ ∈ V := by
            have h1 : (x.2 - y.2)⁻¹ • ((y.1 : L) - (x.1 : L)) ∈ V :=
              V.smul_mem _ (V.sub_mem y.1.2 x.1.2)
            rw [← hsub, inv_smul_smul₀ (sub_ne_zero.mpr hne)] at h1
            exact h1
          exact hw hmem
        have hv : x.1 = y.1 := by
          ext
          rw [ha] at hval
          exact add_right_cancel hval
        exact Prod.ext hv ha
      · intro u
        rcases Submodule.mem_sup.mp u.2 with ⟨v, hv, z, hz, huv⟩
        rcases Submodule.mem_span_singleton.mp hz with ⟨a, rfl⟩
        exact ⟨(⟨v, hv⟩, a), Subtype.ext huv⟩
    let e : (V × ℚ_[p]) ≃ₗ[ℚ_[p]] W := LinearEquiv.ofBijective f hf_bij
    let ψ : V × ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p] :=
      φ.coprod (LinearMap.smulRight LinearMap.id (φ v₀))
    let φ' : W →ₗ[ℚ_[p]] ℚ_[p] := ψ.comp e.symm.toLinearMap
    refine ⟨φ', fun v => ?_, fun u => ?_⟩
    · have hve : ⟨v.1, Submodule.mem_sup_left v.2⟩ = e (v, 0) := by
        ext; simp [e, f]
      rw [hve]
      simp [φ', ψ]
    · obtain ⟨⟨v, a⟩, rfl⟩ := e.surjective u
      have hval : φ' (e (v, a)) = φ v + a * φ v₀ := by
        simp [φ', ψ, smul_eq_mul]
      rw [hval]
      change ‖φ v + a * φ v₀‖ ≤ ‖(v : L) + a • w₀‖
      by_cases ha : a = 0
      · subst ha; simpa using hφ v
      · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
        have h1 : φ v + a * φ v₀ = a * φ (a⁻¹ • v + v₀) := by
          rw [map_add, map_smul, smul_eq_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
        rw [h1, norm_mul]
        have h2 : ‖φ (a⁻¹ • v + v₀)‖ ≤ ‖a⁻¹ • (v : L) + (v₀ : L)‖ := hφ (a⁻¹ • v + v₀)
        have h3 : ‖(v₀ : L) - w₀‖ ≤ ‖a⁻¹ • (v : L) + w₀‖ := by
          have hmin := hv₀ (-(a⁻¹ • v))
          have heq : ((-(a⁻¹ • v) : V) : L) - w₀ = -(a⁻¹ • (v : L) + w₀) := by
            simp only [Submodule.coe_neg, Submodule.coe_smul]; abel
          rw [heq, norm_neg] at hmin
          exact hmin
        have h4 : ‖a⁻¹ • (v : L) + (v₀ : L)‖ ≤ ‖a⁻¹ • (v : L) + w₀‖ := by
          have hsplit : a⁻¹ • (v : L) + (v₀ : L) = (a⁻¹ • (v : L) + w₀) + ((v₀ : L) - w₀) := by
            abel
          rw [hsplit]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl h3)
        calc ‖a‖ * ‖φ (a⁻¹ • v + v₀)‖
            ≤ ‖a‖ * ‖a⁻¹ • (v : L) + w₀‖ :=
              mul_le_mul_of_nonneg_left (h2.trans h4) ha_pos.le
          _ = ‖a • (a⁻¹ • (v : L) + w₀)‖ := (norm_smul a _).symm
          _ = ‖(v : L) + a • w₀‖ := by
              rw [smul_add, smul_inv_smul₀ ha]

private lemma exists_contractive_functional {p : ℕ} [Fact p.Prime]
    {L : Type*} [NormedRing L] [NormedAlgebra ℚ_[p] L] [IsUltrametricDist L]
    (h1 : ‖(1 : L)‖ = 1) (s : Finset L) :
    ∃ (φ : ↥(Submodule.span ℚ_[p] (insert (1 : L) (s : Set L))) →ₗ[ℚ_[p]] ℚ_[p]),
      φ ⟨1, Submodule.subset_span (Set.mem_insert _ _)⟩ = 1 ∧
      ∀ w : ↥(Submodule.span ℚ_[p] (insert (1 : L) (s : Set L))), ‖φ w‖ ≤ ‖(w : L)‖ := by
  classical
  have h1ne : (1 : L) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  induction s using Finset.induction with
  | empty =>
    have hset : insert (1 : L) ((∅ : Finset L) : Set L) = {(1 : L)} := by simp
    let W0 : Submodule ℚ_[p] L := Submodule.span ℚ_[p] (insert (1 : L) ((∅ : Finset L) : Set L))
    let f0 : ℚ_[p] →ₗ[ℚ_[p]] W0 :=
      { toFun := fun a => ⟨a • (1 : L),
          Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_insert _ _))⟩
        map_add' := fun a b => by ext; simp [add_smul]
        map_smul' := fun c a => by ext; simp [mul_smul] }
    have hf0_bij : Function.Bijective f0 := by
      constructor
      · intro a b hab
        have hval : a • (1 : L) = b • (1 : L) := congrArg Subtype.val hab
        have hsub : (a - b) • (1 : L) = 0 := by rw [sub_smul, hval, sub_self]
        rcases smul_eq_zero.mp hsub with h0 | h0
        · exact sub_eq_zero.mp h0
        · exact absurd h0 h1ne
      · intro u
        have hu : u.1 ∈ Submodule.span ℚ_[p] {(1 : L)} := by
          rw [← hset]; exact u.2
        rcases Submodule.mem_span_singleton.mp hu with ⟨a, ha⟩
        exact ⟨a, Subtype.ext ha⟩
    let e0 : ℚ_[p] ≃ₗ[ℚ_[p]] W0 := LinearEquiv.ofBijective f0 hf0_bij
    refine ⟨e0.symm.toLinearMap, ?_, ?_⟩
    · have h1e : (⟨1, Submodule.subset_span (Set.mem_insert _ _)⟩ : W0) = e0 1 := by
        ext; simp [e0, f0]
      rw [h1e]; simp
    · intro w
      obtain ⟨a, rfl⟩ := e0.surjective w
      simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      change ‖a‖ ≤ ‖a • (1 : L)‖
      rw [norm_smul, h1, mul_one]
  | insert w₀ s _ ih =>
    rcases ih with ⟨φ, hφ1, hφ_le⟩
    let V : Submodule ℚ_[p] L := Submodule.span ℚ_[p] (insert (1 : L) (s : Set L))
    have : FiniteDimensional ℚ_[p] V :=
      FiniteDimensional.span_of_finite ℚ_[p] (Set.toFinite _)
    obtain ⟨φ', hφ'_ext, hφ'_le⟩ := extend_one_step V φ hφ_le w₀
    have heq : Submodule.span ℚ_[p] (insert (1 : L) ((insert w₀ s : Finset L) : Set L)) =
        V ⊔ Submodule.span ℚ_[p] {w₀} := by
      rw [Finset.coe_insert, Set.insert_comm, Submodule.span_insert, sup_comm]
    let e : ↥(Submodule.span ℚ_[p] (insert (1 : L) ((insert w₀ s : Finset L) : Set L))) ≃ₗ[ℚ_[p]]
        ↥(V ⊔ Submodule.span ℚ_[p] {w₀}) := LinearEquiv.ofEq _ _ heq
    refine ⟨φ'.comp e.toLinearMap, ?_, fun w => hφ'_le (e w)⟩
    have h1eq : e ⟨1, Submodule.subset_span (Set.mem_insert _ _)⟩ =
        ⟨1, Submodule.mem_sup_left (Submodule.subset_span (Set.mem_insert _ _))⟩ := rfl
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h1eq]
    exact (hφ'_ext ⟨1, Submodule.subset_span (Set.mem_insert _ _)⟩).trans hφ1

private lemma norm_list_sum_le_of_ultrametric {M : Type*} [SeminormedAddCommGroup M]
    [IsUltrametricDist M] {r : ℝ} (hr : 0 ≤ r) (l : List M) (hl : ∀ x ∈ l, ‖x‖ ≤ r) :
    ‖l.sum‖ ≤ r := by
  induction l with
  | nil => simpa using hr
  | cons x xs ih =>
    simp only [List.sum_cons]
    refine (IsUltrametricDist.norm_add_le_max x xs.sum).trans (max_le ?_ ?_)
    · exact hl x (List.mem_cons_self ..)
    · exact ih fun y hy => hl y (List.mem_cons_of_mem x hy)

private lemma tensorNorm_tmul_one {p : ℕ} [Fact p.Prime]
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℚ_[p] M] [IsUltrametricDist M]
    {L : Type*} [NormedRing L] [NormedAlgebra ℚ_[p] L] [IsUltrametricDist L]
    (h1 : ‖(1 : L)‖ = 1) (m : M) :
    tensorNorm (p := p) (m ⊗ₜ[ℚ_[p]] (1 : L)) = ‖m‖ := by
  classical
  apply le_antisymm
  · have hmem : ‖m‖ ∈ {r : ℝ | 0 ≤ r ∧ ∃ l : List (M × L),
        m ⊗ₜ[ℚ_[p]] (1 : L) = (l.map fun x => x.1 ⊗ₜ[ℚ_[p]] x.2).sum ∧
        ∀ x ∈ l, ‖x.1‖ * ‖x.2‖ ≤ r} :=
      ⟨norm_nonneg m, [(m, 1)], by simp, by simp [h1]⟩
    exact csInf_le (tensorNorm_bddBelow _) hmem
  · refine le_csInf (tensorNorm_set_nonempty _) ?_
    rintro r ⟨hr, l, hl, hb⟩
    let s : Finset L := (l.map Prod.snd).toFinset
    obtain ⟨φ, hφ1, hφ_le⟩ := exists_contractive_functional (p := p) h1 s
    let W : Submodule ℚ_[p] L := Submodule.span ℚ_[p] (insert (1 : L) (s : Set L))
    obtain ⟨ψ, hψ⟩ := W.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W)
    let Φ : L →ₗ[ℚ_[p]] ℚ_[p] := φ.comp ψ
    have hΦW : ∀ w : W, Φ w.1 = φ w := fun w => by
      change φ (ψ (W.subtype w)) = φ w
      have := LinearMap.congr_fun hψ w
      simpa using congrArg φ this
    have hΦ1 : Φ 1 = 1 := by
      have := hΦW ⟨1, Submodule.subset_span (Set.mem_insert _ _)⟩
      exact this.trans hφ1
    have hΦl : ∀ x ∈ l, ‖Φ x.2‖ ≤ ‖x.2‖ := by
      intro x hx
      have hxW : x.2 ∈ W := Submodule.subset_span (Set.mem_insert_of_mem _
        (by simp only [s, Finset.mem_coe, List.mem_toFinset, List.mem_map]; exact ⟨x, hx, rfl⟩))
      rw [hΦW ⟨x.2, hxW⟩]
      exact hφ_le ⟨x.2, hxW⟩
    let B : M →ₗ[ℚ_[p]] L →ₗ[ℚ_[p]] M :=
      LinearMap.mk₂ ℚ_[p] (fun u y => Φ y • u)
        (fun u₁ u₂ y => smul_add (Φ y) u₁ u₂)
        (fun a u y => by rw [smul_comm])
        (fun u y₁ y₂ => by rw [map_add, add_smul])
        (fun a u y => by rw [map_smul, smul_eq_mul, mul_smul])
    let T : TensorProduct ℚ_[p] M L →ₗ[ℚ_[p]] M := TensorProduct.lift B
    have hT_tmul : ∀ (u : M) (y : L), T (u ⊗ₜ[ℚ_[p]] y) = Φ y • u := fun u y => rfl
    have hT_list : ∀ l' : List (M × L),
        T ((l'.map fun x => x.1 ⊗ₜ[ℚ_[p]] x.2).sum) = (l'.map fun x => Φ x.2 • x.1).sum := by
      intro l'
      induction l' with
      | nil => simp
      | cons x xs ih => simp [ih, hT_tmul]
    have hm_eq : m = (l.map fun x => Φ x.2 • x.1).sum := by
      have h1' := congrArg T hl
      rw [hT_tmul, hΦ1, one_smul, hT_list] at h1'
      exact h1'
    rw [hm_eq]
    refine norm_list_sum_le_of_ultrametric hr (l.map fun x => Φ x.2 • x.1) ?_
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    rw [norm_smul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (hΦl x hx) (norm_nonneg x.1)).trans (hb x hx)

private lemma isometry_of_tensorNorm {p : ℕ} [Fact p.Prime]
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℚ_[p] M] [IsUltrametricDist M]
    {L : Type*} [NormedRing L] [NormedAlgebra ℚ_[p] L] [IsUltrametricDist L]
    (h1 : ‖(1 : L)‖ = 1)
    (inst : SeminormedAddCommGroup (TensorProduct ℚ_[p] M L))
    (hdist : ∀ x y : TensorProduct ℚ_[p] M L,
      @dist _ inst.toDist x y = tensorNorm (p := p) (x - y)) :
    letI := inst
    Isometry (fun m : M =>
      ((m ⊗ₜ[ℚ_[p]] (1 : L) : TensorProduct ℚ_[p] M L) :
        UniformSpace.Completion (TensorProduct ℚ_[p] M L))) := by
  let _ := inst
  rw [isometry_iff_dist_eq]
  intro m₁ m₂
  rw [UniformSpace.Completion.dist_eq, hdist, ← TensorProduct.sub_tmul,
    tensorNorm_tmul_one h1 (m₁ - m₂), dist_eq_norm]

private lemma general_case (p : ℕ) [Fact p.Prime]
    (M : Type) [NormedAddCommGroup M] [NormedSpace ℚ_[p] M]
    [IsUltrametricDist M] [CompleteSpace M]
    (L : Type) [NormedRing L] [NormedAlgebra ℚ_[p] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (h1 : ‖(1 : L)‖ = 1) :
    (∀ m : M, tensorNorm (p := p) (m ⊗ₜ[ℚ_[p]] (1 : L)) = ‖m‖) ∧
    (∃ inst : SeminormedAddCommGroup (TensorProduct ℚ_[p] M L),
      letI := inst
      IsUltrametricDist (TensorProduct ℚ_[p] M L) ∧
      Nonempty (NormedSpace ℚ_[p] (TensorProduct ℚ_[p] M L)) ∧
      (∀ z : TensorProduct ℚ_[p] M L, ‖z‖ = tensorNorm (p := p) z) ∧
      (∀ x y : TensorProduct ℚ_[p] M L,
        dist x y = tensorNorm (p := p) (x - y))) ∧
    (∀ inst : SeminormedAddCommGroup (TensorProduct ℚ_[p] M L),
      letI := inst
      (∀ x y : TensorProduct ℚ_[p] M L,
        dist x y = tensorNorm (p := p) (x - y)) →
      Isometry (fun m : M =>
        ((m ⊗ₜ[ℚ_[p]] (1 : L) : TensorProduct ℚ_[p] M L) :
          UniformSpace.Completion (TensorProduct ℚ_[p] M L)))) := by
  refine ⟨fun m => tensorNorm_tmul_one h1 m, ?_,
    fun inst hdist => isometry_of_tensorNorm h1 inst hdist⟩
  let inst : SeminormedAddCommGroup (TensorProduct ℚ_[p] M L) :=
    AddGroupSeminorm.toSeminormedAddCommGroup
      { toFun := tensorNorm (p := p)
        map_zero' := tensorNorm_zero
        add_le' := fun z₁ z₂ =>
          (tensorNorm_add_le_max z₁ z₂).trans
            (max_le (le_add_of_nonneg_right (tensorNorm_nonneg z₂))
              (le_add_of_nonneg_left (tensorNorm_nonneg z₁)))
        neg' := tensorNorm_neg }
  refine ⟨inst, ?_, ?_, fun _ => rfl, fun x y => by
    let _ := inst
    exact dist_eq_norm x y⟩
  · let _ := inst
    refine IsUltrametricDist.mk fun x y z => ?_
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    change tensorNorm (p := p) (x - z) ≤
      max (tensorNorm (p := p) (x - y)) (tensorNorm (p := p) (y - z))
    have hsub : x - z = (x - y) + (y - z) := by abel
    rw [hsub]
    exact tensorNorm_add_le_max (x - y) (y - z)
  · let _ := inst
    exact ⟨{ (inferInstance : Module ℚ_[p] (TensorProduct ℚ_[p] M L)) with
      norm_smul_le := fun a z => tensorNorm_smul_le a z }⟩

private lemma cp_case (p : ℕ) [Fact p.Prime]
    (M : Type) [NormedAddCommGroup M] [NormedSpace ℚ_[p] M]
    [IsUltrametricDist M] [CompleteSpace M] :
    (∀ m : M, tensorNorm (p := p) (m ⊗ₜ[ℚ_[p]] (1 : Cp p)) = ‖m‖) ∧
    (∃ inst : SeminormedAddCommGroup (TensorProduct ℚ_[p] M (Cp p)),
      letI := inst
      IsUltrametricDist (TensorProduct ℚ_[p] M (Cp p)) ∧
      Nonempty (NormedSpace ℚ_[p] (TensorProduct ℚ_[p] M (Cp p))) ∧
      (∀ z : TensorProduct ℚ_[p] M (Cp p), ‖z‖ = tensorNorm (p := p) z) ∧
      (∀ x y : TensorProduct ℚ_[p] M (Cp p),
        dist x y = tensorNorm (p := p) (x - y)) ∧
      Isometry (fun m : M =>
        ((m ⊗ₜ[ℚ_[p]] (1 : Cp p) : TensorProduct ℚ_[p] M (Cp p)) :
          UniformSpace.Completion (TensorProduct ℚ_[p] M (Cp p))))) := by
  have : IsUltrametricDist (Cp p) := isUltrametricDist_Cp p
  obtain ⟨htmul, ⟨inst, hultra, hns, hnorm, hdist⟩, hiso⟩ :=
    general_case p M (Cp p) (norm_one_Cp p)
  exact ⟨htmul, ⟨inst, hultra, hns, hnorm, hdist, hiso inst hdist⟩⟩

end OMA.P_mo_463794

theorem OMA.solution : type_of% @OMA.S_mo_463794.main := fun p _ =>
  ⟨OMA.P_mo_463794.isUltrametricDist_Cp p,
   OMA.P_mo_463794.norm_one_Cp p,
   fun M _ _ _ _ L _ _ _ _ h1 => OMA.P_mo_463794.general_case p M L h1,
   fun M _ _ _ _ => OMA.P_mo_463794.cp_case p M⟩

