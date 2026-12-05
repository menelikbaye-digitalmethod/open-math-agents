import FormalConjectures.HilbertProblems.«5»

-- Reduction Hilbert5.hilbert_smith_padic_formulation.R1 of p-adic formulation
-- Credit: @Cameron-Lyons

/-!
# Low-dimensional (`n ≤ 1`) resolution & second-countable `Type 0` descent for the `p`-adic Hilbert–Smith Conjecture

We prove unconditionally:
1. **Dimension `n = 0` (`not_faithfulVAdd_padicInt_dim_zero`)**:
   Every connected Hausdorff space modeled on `EuclideanSpace ℝ (Fin 0)` has clopen singletons,
   hence is a subsingleton, ruling out faithful `ℤ_[p]`-actions since `(1 : ℤ_[p]) ≠ 0`.
2. **Dimension `n = 1` without second-countability (`not_faithfulVAdd_padicInt_dim_one`)**:
   Every connected Hausdorff `1`-manifold `X : Type u` (not assumed second-countable or
   paracompact, so including e.g. the long line) admits no continuous faithful `ℤ_[p]`-action.
   Using `generalized_tube_lemma`, `ContinuousOn.strictMonoOn_of_injOn_Icc'`, the identity
   `p^(k+1) z = 2 (p^k w)` in `ℤ_[p]` (so elements of `p^(k+1) ℤ_[p]` act locally as squares of
   continuous injections and are therefore strictly increasing), infimum fixed points of compact
   `p^m ℤ_[p]`-orbits, and clopenness of `interior {x | ∀ z, (p^m * z) +ᵥ x = x}`, we force
   `p^m ℤ_[p]` to fix all of `X`, contradicting faithfulness.
3. **Second-countable `ℤ_[p]`-invariant open connected exhaustion & `Type 0` descent
   (`not_faithfulVAdd_of_secondCountable_type0`)**:
   For any connected Hausdorff `ChartedSpace (EuclideanSpace ℝ (Fin n)) X` (`X : Type u`, without
   assuming second-countability) carrying a continuous faithful `ℤ_[p]`-action, we choose witnesses
   `y_k` moved by `(p : ℤ_[p])^k` for every `k : ℕ`, connect points via open connected
   second-countable sets, iterate `ℤ`-saturation while maintaining connectedness and
   second-countability, use density of `ℤ` and `ℕ` in `ℤ_[p]` together with `PadicInt.unitCoeff_spec`
   to establish full `ℤ_[p]`-invariance and faithfulness on the open union `W`, prove `Small.{0} W`
   via countable-basis separation into `Set ℕ`, and pull the entire manifold and faithful
   `ℤ_[p]`-action back to `Shrink.{0} W : Type 0` with `[SecondCountableTopology]`.
4. **Regime split (`H1`, `H2`, `main`)**:
   Splits the remaining second-countable `Type 0` statement for `n ≥ 2` into `H1` (`n = 2 ∨ n = 3`,
   the classical Montgomery–Zippin and Pardon 3-manifold theorems) and `H2` (`4 ≤ n`, higher
   dimensions).
-/

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1

theorem not_faithfulVAdd_padicInt_dim_zero {X : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) X]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X] :
    ¬ FaithfulVAdd ℤ_[p] X := by
  intro hfaith
  have hsub_eucl : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    (EuclideanSpace.equiv (Fin 0) ℝ).injective.subsingleton
  have hopen_sing : ∀ x : X, IsOpen ({x} : Set X) := by
    intro x
    let e := chartAt (EuclideanSpace ℝ (Fin 0)) x
    have hx : x ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin 0)) x
    have heq : e.source = ({x} : Set X) := by
      ext y
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hy ↦ e.injOn hy hx (hsub_eucl.elim (e y) (e x)), ?_⟩
      rintro rfl
      exact hx
    simpa [heq] using e.open_source
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hclopen : IsClopen ({x₀} : Set X) := ⟨isClosed_singleton, hopen_sing x₀⟩
  have huniv : ({x₀} : Set X) = Set.univ := hclopen.eq_univ ⟨x₀, Set.mem_singleton x₀⟩
  have hall_eq : ∀ y : X, y = x₀ := fun y ↦
    Set.mem_singleton_iff.mp (huniv.symm ▸ Set.mem_univ y)
  have hvadd : ∀ y : X, (1 : ℤ_[p]) +ᵥ y = (0 : ℤ_[p]) +ᵥ y := fun y ↦
    (hall_eq _).trans (hall_eq _).symm
  exact one_ne_zero (hfaith.eq_of_vadd_eq_vadd hvadd)

theorem padicInt_pow_succ_eq_two_mul (p : ℕ) [Fact p.Prime] (k : ℕ) (z : ℤ_[p]) :
    ∃ w : ℤ_[p], (p : ℤ_[p]) ^ (k + 1) * z = 2 * ((p : ℤ_[p]) ^ k * w) := by
  have hp : p.Prime := Fact.out
  rcases hp.eq_two_or_odd' with rfl | hodd
  · refine ⟨z, ?_⟩
    push_cast
    ring
  · have hnorm_le : ‖(2 : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one (2 : ℤ_[p])
    have hnot_lt : ¬ ‖(2 : ℤ_[p])‖ < 1 := by
      intro hlt
      have hdvd_z : (p : ℤ) ∣ (2 : ℤ) :=
        (PadicInt.norm_int_lt_one_iff_dvd 2).mp (by simpa using hlt)
      have hdvd : p ∣ 2 := Int.ofNat_dvd.mp hdvd_z
      have hle2 : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
      rcases hodd with ⟨m, rfl⟩
      have hge2 := hp.two_le
      omega
    have hnorm_eq : ‖(2 : ℤ_[p])‖ = 1 := le_antisymm hnorm_le (not_lt.mp hnot_lt)
    obtain ⟨u, hu⟩ := PadicInt.isUnit_iff.mpr hnorm_eq
    refine ⟨(p : ℤ_[p]) * (↑(u⁻¹) : ℤ_[p]) * z, ?_⟩
    have hmul : (u : ℤ_[p]) * (↑(u⁻¹) : ℤ_[p]) = 1 := Units.mul_inv u
    calc
      (p : ℤ_[p]) ^ (k + 1) * z
          = ((u : ℤ_[p]) * (↑(u⁻¹) : ℤ_[p])) * ((p : ℤ_[p]) ^ (k + 1) * z) := by
            rw [hmul, one_mul]
      _ = 2 * ((p : ℤ_[p]) ^ k * ((p : ℤ_[p]) * (↑(u⁻¹) : ℤ_[p]) * z)) := by
            rw [hu]
            ring

theorem exists_pow_vadd_compact_subset {X : Type*} [TopologicalSpace X]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ k : ℕ, ∀ (z : ℤ_[p]) (x : X), x ∈ K → ((p : ℤ_[p]) ^ k * z) +ᵥ x ∈ U := by
  let N : Set (ℤ_[p] × X) := (fun q : ℤ_[p] × X ↦ q.1 +ᵥ q.2) ⁻¹' U
  have hN_open : IsOpen N := hU.preimage continuous_vadd
  have hsub : ({0} : Set ℤ_[p]) ×ˢ K ⊆ N := by
    rintro ⟨a, x⟩ hax
    have ha : a = 0 := Set.mem_singleton_iff.mp hax.1
    have hx : x ∈ K := hax.2
    subst ha
    change (0 : ℤ_[p]) +ᵥ x ∈ U
    rw [zero_vadd]
    exact hKU hx
  obtain ⟨V, W, hV_open, _, h0V, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hN_open hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open 0 (h0V (Set.mem_singleton 0))
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have htend : Filter.Tendsto (fun k : ℕ ↦ ((p : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨k, fun z x hxK ↦ ?_⟩
  have hnorm_pow : ‖(p : ℤ_[p]) ^ k‖ = ((p : ℝ)⁻¹) ^ k := by
    rw [PadicInt.norm_p_pow, zpow_neg, zpow_natCast, inv_pow]
  have hnorm_prod : ‖(p : ℤ_[p]) ^ k * z‖ < ε := by
    calc
      ‖(p : ℤ_[p]) ^ k * z‖ ≤ ‖(p : ℤ_[p]) ^ k‖ * ‖z‖ := norm_mul_le _ _
      _ ≤ ((p : ℝ)⁻¹) ^ k * 1 := by
            rw [hnorm_pow]
            exact mul_le_mul_of_nonneg_left (PadicInt.norm_le_one z) (by positivity)
      _ = ((p : ℝ)⁻¹) ^ k := mul_one _
      _ < ε := hk
  have hzV : (p : ℤ_[p]) ^ k * z ∈ V := by
    apply hball
    simpa [Metric.mem_ball, dist_zero_right] using hnorm_prod
  exact @hVW ((p : ℤ_[p]) ^ k * z, x) ⟨hzV, hKW hxK⟩

theorem coord_conj_strictMono_or_strictAnti {X : Type*} [TopologicalSpace X]
    {p : ℕ} [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X]
    (e : OpenPartialHomeomorph X ℝ) {c δ : ℝ} (hδ : 0 < δ)
    (hIcc : Set.Icc (c - δ) (c + δ) ⊆ e.target) (a : ℤ_[p])
    (hmap : ∀ y ∈ Set.Icc (c - δ) (c + δ), a +ᵥ e.symm y ∈ e.source) :
    StrictMonoOn (fun y ↦ e (a +ᵥ e.symm y)) (Set.Icc (c - δ) (c + δ)) ∨
      StrictAntiOn (fun y ↦ e (a +ᵥ e.symm y)) (Set.Icc (c - δ) (c + δ)) := by
  have hcont_vadd : ContinuousOn (fun y : ℝ ↦ a +ᵥ e.symm y) (Set.Icc (c - δ) (c + δ)) :=
    (continuous_const.vadd continuous_id).comp_continuousOn (e.continuousOn_invFun.mono hIcc)
  have hcont : ContinuousOn (fun y : ℝ ↦ e (a +ᵥ e.symm y)) (Set.Icc (c - δ) (c + δ)) :=
    e.continuousOn.comp hcont_vadd hmap
  have hinj : Set.InjOn (fun y : ℝ ↦ e (a +ᵥ e.symm y)) (Set.Icc (c - δ) (c + δ)) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hv : a +ᵥ e.symm y₁ = a +ᵥ e.symm y₂ := e.injOn (hmap y₁ hy₁) (hmap y₂ hy₂) heq
    have hsymm : e.symm y₁ = e.symm y₂ := by
      have h := congrArg ((-a) +ᵥ ·) hv
      simpa [neg_vadd_vadd] using h
    exact e.symm.injOn (hIcc hy₁) (hIcc hy₂) hsymm
  exact ContinuousOn.strictMonoOn_of_injOn_Icc' (by linarith) hcont hinj

theorem fixed_on_interval_of_strictMonoOn {X : Type*} [TopologicalSpace X]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X]
    (e : OpenPartialHomeomorph X ℝ) {c δ₁ δ₂ : ℝ}
    (hIcc₁ : Set.Icc (c - δ₁) (c + δ₁) ⊆ e.target) (m : ℕ)
    (hmap₁ : ∀ (z : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c - δ₁) (c + δ₁) →
      ((p : ℤ_[p]) ^ m * z) +ᵥ e.symm y ∈ e.source)
    (hmono : ∀ z : ℤ_[p],
      StrictMonoOn (fun y ↦ e (((p : ℤ_[p]) ^ m * z) +ᵥ e.symm y)) (Set.Icc (c - δ₁) (c + δ₁)))
    (hmap₂ : ∀ (z : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c - δ₂) (c + δ₂) →
      ((p : ℤ_[p]) ^ m * z) +ᵥ e.symm y ∈ e.source ∩ e ⁻¹' Set.Ioo (c - δ₁) (c + δ₁)) :
    ∀ (x : X), x ∈ e.source ∩ e ⁻¹' Set.Ioo (c - δ₂) (c + δ₂) →
      ∀ z : ℤ_[p], ((p : ℤ_[p]) ^ m * z) +ᵥ x = x := by
  let ψ : ℤ_[p] → ℝ → ℝ := fun a y ↦ e (a +ᵥ e.symm y)
  intro x hx z
  let y₀ : ℝ := e x
  have hy₀ : y₀ ∈ Set.Icc (c - δ₂) (c + δ₂) := ⟨hx.2.1.le, hx.2.2.le⟩
  have hsymm_y₀ : e.symm y₀ = x := e.left_inv hx.1
  let f : ℤ_[p] → ℝ := fun w ↦ ψ ((p : ℤ_[p]) ^ m * w) y₀
  have hf_cont : Continuous f := by
    have hinner : Continuous (fun w : ℤ_[p] ↦ ((p : ℤ_[p]) ^ m * w) +ᵥ e.symm y₀) :=
      (continuous_const.mul continuous_id).vadd continuous_const
    exact e.continuousOn.comp_continuous hinner (fun w ↦ (hmap₂ w y₀ hy₀).1)
  let S : Set ℝ := Set.range f
  have hS_comp : IsCompact S := isCompact_range hf_cont
  have hS_ne : S.Nonempty := ⟨f 0, 0, rfl⟩
  have hS_sub : S ⊆ Set.Icc (c - δ₁) (c + δ₁) := by
    rintro _ ⟨w, rfl⟩
    have hw := (hmap₂ w y₀ hy₀).2
    exact ⟨hw.1.le, hw.2.le⟩
  let μ : ℝ := sInf S
  have hμ_mem : μ ∈ S := hS_comp.sInf_mem hS_ne
  obtain ⟨z₀, hz₀⟩ := hμ_mem
  have hμ_Icc : μ ∈ Set.Icc (c - δ₁) (c + δ₁) := hS_sub ⟨z₀, hz₀⟩
  have hsymm_μ : e.symm μ = ((p : ℤ_[p]) ^ m * z₀) +ᵥ e.symm y₀ := by
    rw [← hz₀]
    exact e.left_inv (hmap₂ z₀ y₀ hy₀).1
  have hψ_comp : ∀ w : ℤ_[p], ψ ((p : ℤ_[p]) ^ m * w) μ = f (w + z₀) := by
    intro w
    dsimp [ψ, f]
    rw [hsymm_μ, vadd_vadd, ← mul_add]
  have hμ_le_pos : μ ≤ ψ ((p : ℤ_[p]) ^ m * z) μ := by
    rw [hψ_comp z]
    exact csInf_le hS_comp.bddBelow ⟨z + z₀, rfl⟩
  have hneg_mem : ψ ((p : ℤ_[p]) ^ m * (-z)) μ ∈ S := by
    rw [hψ_comp (-z)]
    exact ⟨-z + z₀, rfl⟩
  have hμ_le_neg : μ ≤ ψ ((p : ℤ_[p]) ^ m * (-z)) μ :=
    csInf_le hS_comp.bddBelow hneg_mem
  have hneg_Icc : ψ ((p : ℤ_[p]) ^ m * (-z)) μ ∈ Set.Icc (c - δ₁) (c + δ₁) :=
    hS_sub hneg_mem
  have hpos_le_μ : ψ ((p : ℤ_[p]) ^ m * z) μ ≤ μ := by
    have hstep := (hmono z).monotoneOn hμ_Icc hneg_Icc hμ_le_neg
    have hcancel : ψ ((p : ℤ_[p]) ^ m * z) (ψ ((p : ℤ_[p]) ^ m * (-z)) μ) = μ := by
      have hsrc : ((p : ℤ_[p]) ^ m * (-z)) +ᵥ e.symm μ ∈ e.source := by
        rw [hsymm_μ, vadd_vadd, ← mul_add]
        exact (hmap₂ (-z + z₀) y₀ hy₀).1
      dsimp [ψ]
      rw [e.left_inv hsrc, vadd_vadd]
      have hzero : (p : ℤ_[p]) ^ m * z + (p : ℤ_[p]) ^ m * (-z) = 0 := by ring
      rw [hzero, zero_vadd, e.right_inv (hIcc₁ hμ_Icc)]
    change ψ ((p : ℤ_[p]) ^ m * z) μ ≤ ψ ((p : ℤ_[p]) ^ m * z) (ψ ((p : ℤ_[p]) ^ m * (-z)) μ) at hstep
    rwa [hcancel] at hstep
  have hψ_eq : ψ ((p : ℤ_[p]) ^ m * z) μ = μ := le_antisymm hpos_le_μ hμ_le_pos
  have hvadd_μ : ((p : ℤ_[p]) ^ m * z) +ᵥ e.symm μ = e.symm μ := by
    have hsrc : ((p : ℤ_[p]) ^ m * z) +ᵥ e.symm μ ∈ e.source := hmap₁ z μ hμ_Icc
    have h := congrArg e.symm hψ_eq
    simpa [ψ, e.left_inv hsrc] using h
  rw [hsymm_μ, vadd_vadd, add_comm, ← vadd_vadd] at hvadd_μ
  have hvadd_y₀ : ((p : ℤ_[p]) ^ m * z) +ᵥ e.symm y₀ = e.symm y₀ := by
    have h := congrArg ((-((p : ℤ_[p]) ^ m * z₀)) +ᵥ ·) hvadd_μ
    simpa [neg_vadd_vadd] using h
  rwa [hsymm_y₀] at hvadd_y₀

theorem not_faithfulVAdd_padicInt_dim_one {X : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X] :
    ¬ FaithfulVAdd ℤ_[p] X := by
  intro hfaith
  let L : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).toHomeomorph
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let e₀ : OpenPartialHomeomorph X ℝ :=
    (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).transHomeomorph L
  have hx₀_src : x₀ ∈ e₀.source := mem_chart_source (EuclideanSpace ℝ (Fin 1)) x₀
  let c₀ : ℝ := e₀ x₀
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.isOpen_iff.mp e₀.open_target c₀ (e₀.map_source hx₀_src)
  have hIoo₀ : Set.Ioo (c₀ - r₀) (c₀ + r₀) ⊆ e₀.target := by
    simpa [Real.ball_eq_Ioo] using hball₀
  let O₀ : Set X := e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - r₀) (c₀ + r₀)
  have hO₀_open : IsOpen O₀ := e₀.isOpen_inter_preimage isOpen_Ioo
  let δ₀ : ℝ := r₀ / 2
  have hδ₀_def : δ₀ = r₀ / 2 := rfl
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hIcc_δ₀ : Set.Icc (c₀ - δ₀) (c₀ + δ₀) ⊆ e₀.target := fun y ⟨h1, h2⟩ ↦
    hIoo₀ ⟨by linarith, by linarith⟩
  let K₀ : Set X := e₀.symm '' Set.Icc (c₀ - δ₀) (c₀ + δ₀)
  have hK₀_comp : IsCompact K₀ :=
    isCompact_Icc.image_of_continuousOn (e₀.continuousOn_invFun.mono hIcc_δ₀)
  have hK₀_sub : K₀ ⊆ O₀ := by
    rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
    have hy_t : y ∈ e₀.target := hIcc_δ₀ ⟨h1, h2⟩
    exact ⟨e₀.map_target hy_t, by rw [Set.mem_preimage, e₀.right_inv hy_t]; exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨k₁, hk₁⟩ := exists_pow_vadd_compact_subset p hK₀_comp hO₀_open hK₀_sub
  let O₁ : Set X := e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - δ₀) (c₀ + δ₀)
  have hO₁_open : IsOpen O₁ := e₀.isOpen_inter_preimage isOpen_Ioo
  let δ₁ : ℝ := r₀ / 4
  have hδ₁_def : δ₁ = r₀ / 4 := rfl
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hIcc_δ₁ : Set.Icc (c₀ - δ₁) (c₀ + δ₁) ⊆ e₀.target := fun y ⟨h1, h2⟩ ↦
    hIoo₀ ⟨by linarith, by linarith⟩
  let K₁ : Set X := e₀.symm '' Set.Icc (c₀ - δ₁) (c₀ + δ₁)
  have hK₁_comp : IsCompact K₁ :=
    isCompact_Icc.image_of_continuousOn (e₀.continuousOn_invFun.mono hIcc_δ₁)
  have hK₁_sub : K₁ ⊆ O₁ := by
    rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
    have hy_t : y ∈ e₀.target := hIcc_δ₁ ⟨h1, h2⟩
    exact ⟨e₀.map_target hy_t, by rw [Set.mem_preimage, e₀.right_inv hy_t]; exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨k₂, hk₂⟩ := exists_pow_vadd_compact_subset p hK₁_comp hO₁_open hK₁_sub
  let k : ℕ := max k₁ k₂
  let δ₂ : ℝ := r₀ / 8
  have hδ₂_def : δ₂ = r₀ / 8 := rfl
  have hδ₂_pos : 0 < δ₂ := by positivity
  have hIcc_δ₂ : Set.Icc (c₀ - δ₂) (c₀ + δ₂) ⊆ e₀.target := fun y ⟨h1, h2⟩ ↦
    hIoo₀ ⟨by linarith, by linarith⟩
  let K₂ : Set X := e₀.symm '' Set.Icc (c₀ - δ₂) (c₀ + δ₂)
  have hK₂_comp : IsCompact K₂ :=
    isCompact_Icc.image_of_continuousOn (e₀.continuousOn_invFun.mono hIcc_δ₂)
  let O₁' : Set X := e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - δ₁) (c₀ + δ₁)
  have hO₁'_open : IsOpen O₁' := e₀.isOpen_inter_preimage isOpen_Ioo
  have hK₂_sub : K₂ ⊆ O₁' := by
    rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
    have hy_t : y ∈ e₀.target := hIcc_δ₂ ⟨h1, h2⟩
    exact ⟨e₀.map_target hy_t, by rw [Set.mem_preimage, e₀.right_inv hy_t]; exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨k₃, hk₃⟩ := exists_pow_vadd_compact_subset p hK₂_comp hO₁'_open hK₂_sub
  let m : ℕ := max (k + 1) k₃
  have hk₁_from_k : ∀ (w : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c₀ - δ₀) (c₀ + δ₀) →
      ((p : ℤ_[p]) ^ k * w) +ᵥ e₀.symm y ∈ O₀ := by
    intro w y hy
    have hpow : (p : ℤ_[p]) ^ k * w = (p : ℤ_[p]) ^ k₁ * ((p : ℤ_[p]) ^ (k - k₁) * w) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_max_left k₁ k₂)]
    rw [hpow]
    exact hk₁ _ _ ⟨y, hy, rfl⟩
  have hk₂_from_k : ∀ (w : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c₀ - δ₁) (c₀ + δ₁) →
      ((p : ℤ_[p]) ^ k * w) +ᵥ e₀.symm y ∈ O₁ := by
    intro w y hy
    have hpow : (p : ℤ_[p]) ^ k * w = (p : ℤ_[p]) ^ k₂ * ((p : ℤ_[p]) ^ (k - k₂) * w) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_max_right k₁ k₂)]
    rw [hpow]
    exact hk₂ _ _ ⟨y, hy, rfl⟩
  have hmono_m : ∀ z : ℤ_[p],
      StrictMonoOn (fun y ↦ e₀ (((p : ℤ_[p]) ^ m * z) +ᵥ e₀.symm y))
        (Set.Icc (c₀ - δ₁) (c₀ + δ₁)) := by
    intro z
    have hpow_m : (p : ℤ_[p]) ^ m * z =
        (p : ℤ_[p]) ^ (k + 1) * ((p : ℤ_[p]) ^ (m - (k + 1)) * z) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_max_left (k + 1) k₃)]
    obtain ⟨w, hw⟩ := padicInt_pow_succ_eq_two_mul p k ((p : ℤ_[p]) ^ (m - (k + 1)) * z)
    let a : ℤ_[p] := (p : ℤ_[p]) ^ k * w
    have hmz_eq : (p : ℤ_[p]) ^ m * z = a + a := by
      rw [hpow_m, hw, two_mul]
    have hdich := coord_conj_strictMono_or_strictAnti e₀ hδ₀_pos hIcc_δ₀ a
      (fun y hy ↦ (hk₁_from_k w y hy).1)
    have ha_Icc : ∀ y ∈ Set.Icc (c₀ - δ₁) (c₀ + δ₁),
        e₀ (a +ᵥ e₀.symm y) ∈ Set.Icc (c₀ - δ₀) (c₀ + δ₀) := fun y hy ↦
      ⟨(hk₂_from_k w y hy).2.1.le, (hk₂_from_k w y hy).2.2.le⟩
    have hcomp : ∀ y ∈ Set.Icc (c₀ - δ₁) (c₀ + δ₁),
        e₀ (((p : ℤ_[p]) ^ m * z) +ᵥ e₀.symm y) = e₀ (a +ᵥ e₀.symm (e₀ (a +ᵥ e₀.symm y))) := by
      intro y hy
      rw [hmz_eq, ← vadd_vadd, e₀.left_inv (hk₂_from_k w y hy).1]
    intro y₁ hy₁ y₂ hy₂ hy₁₂
    dsimp only
    rw [hcomp y₁ hy₁, hcomp y₂ hy₂]
    have hy₁_sub : y₁ ∈ Set.Icc (c₀ - δ₀) (c₀ + δ₀) := ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩
    have hy₂_sub : y₂ ∈ Set.Icc (c₀ - δ₀) (c₀ + δ₀) := ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩
    rcases hdich with hmon | hant
    · exact hmon (ha_Icc y₁ hy₁) (ha_Icc y₂ hy₂) (hmon hy₁_sub hy₂_sub hy₁₂)
    · exact hant (ha_Icc y₂ hy₂) (ha_Icc y₁ hy₁) (hant hy₁_sub hy₂_sub hy₁₂)
  have hmap₁_m : ∀ (z : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c₀ - δ₁) (c₀ + δ₁) →
      ((p : ℤ_[p]) ^ m * z) +ᵥ e₀.symm y ∈ e₀.source := by
    intro z y hy
    have hpow : (p : ℤ_[p]) ^ m * z =
        (p : ℤ_[p]) ^ k * ((p : ℤ_[p]) ^ (m - k) * z) := by
      rw [← mul_assoc, ← pow_add,
          Nat.add_sub_of_le ((Nat.le_succ k).trans (le_max_left (k + 1) k₃))]
    rw [hpow]
    exact (hk₂_from_k _ y hy).1
  have hmap₂_m : ∀ (z : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c₀ - δ₂) (c₀ + δ₂) →
      ((p : ℤ_[p]) ^ m * z) +ᵥ e₀.symm y ∈ e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - δ₁) (c₀ + δ₁) := by
    intro z y hy
    have hpow : (p : ℤ_[p]) ^ m * z =
        (p : ℤ_[p]) ^ k₃ * ((p : ℤ_[p]) ^ (m - k₃) * z) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_max_right (k + 1) k₃)]
    rw [hpow]
    exact hk₃ _ _ ⟨y, hy, rfl⟩
  have hfix_nhds₀ := fixed_on_interval_of_strictMonoOn p e₀ hIcc_δ₁ m
    hmap₁_m hmono_m hmap₂_m
  let F : Set X := {x : X | ∀ z : ℤ_[p], ((p : ℤ_[p]) ^ m * z) +ᵥ x = x}
  have hF_closed : IsClosed F := by
    have heq : F = ⋂ z : ℤ_[p], {x : X | ((p : ℤ_[p]) ^ m * z) +ᵥ x = x} := by
      ext x; simp [F]
    rw [heq]
    exact isClosed_iInter (fun z ↦ isClosed_eq (continuous_const.vadd continuous_id) continuous_id)
  let U : Set X := interior F
  have hO₂_open : IsOpen (e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - δ₂) (c₀ + δ₂)) :=
    e₀.isOpen_inter_preimage isOpen_Ioo
  have hx₀_O₂ : x₀ ∈ e₀.source ∩ e₀ ⁻¹' Set.Ioo (c₀ - δ₂) (c₀ + δ₂) :=
    ⟨hx₀_src, by rw [Set.mem_preimage]; exact ⟨by linarith, by linarith⟩⟩
  have hx₀_U : x₀ ∈ U :=
    mem_interior.mpr ⟨_, hfix_nhds₀, hO₂_open, hx₀_O₂⟩
  have hU_closed : IsClosed U := by
    rw [← closure_subset_iff_isClosed]
    intro x₁ hx₁_cl
    by_cases hx₁_U : x₁ ∈ U
    · exact hx₁_U
    · exfalso
      have hx₁_F : x₁ ∈ F :=
        (closure_minimal interior_subset hF_closed) hx₁_cl
      let e₁ : OpenPartialHomeomorph X ℝ :=
        (chartAt (EuclideanSpace ℝ (Fin 1)) x₁).transHomeomorph L
      have hx₁_src : x₁ ∈ e₁.source := mem_chart_source (EuclideanSpace ℝ (Fin 1)) x₁
      let c₁ : ℝ := e₁ x₁
      obtain ⟨r₁, hr₁, hball₁⟩ :=
        Metric.isOpen_iff.mp e₁.open_target c₁ (e₁.map_source hx₁_src)
      have hIoo₁ : Set.Ioo (c₁ - r₁) (c₁ + r₁) ⊆ e₁.target := by
        simpa [Real.ball_eq_Ioo] using hball₁
      let B₁ : Set X := e₁.source ∩ e₁ ⁻¹' Set.Ioo (c₁ - r₁) (c₁ + r₁)
      have hB₁_open : IsOpen B₁ := e₁.isOpen_inter_preimage isOpen_Ioo
      have hx₁_B₁ : x₁ ∈ B₁ := ⟨hx₁_src, by rw [Set.mem_preimage]; exact ⟨by linarith, by linarith⟩⟩
      let N₁ : Set (ℤ_[p] × X) :=
        (fun q : ℤ_[p] × X ↦ ((p : ℤ_[p]) ^ m * q.1) +ᵥ q.2) ⁻¹' B₁
      have hN₁_open : IsOpen N₁ :=
        hB₁_open.preimage ((continuous_const.mul continuous_fst).vadd continuous_snd)
      have hsub₁ : (Set.univ : Set ℤ_[p]) ×ˢ ({x₁} : Set X) ⊆ N₁ := by
        rintro ⟨z, y⟩ hzy
        have hy : y = x₁ := Set.mem_singleton_iff.mp hzy.2
        subst y
        change ((p : ℤ_[p]) ^ m * z) +ᵥ x₁ ∈ B₁
        rw [hx₁_F z]
        exact hx₁_B₁
      obtain ⟨V₁, W₁, _, hW₁_open, huniv_V₁, hx₁_W₁, hVW₁⟩ :=
        generalized_tube_lemma isCompact_univ isCompact_singleton hN₁_open hsub₁
      have hc₁_pre : c₁ ∈ e₁.target ∩ e₁.symm ⁻¹' (W₁ ∩ B₁) := by
        refine ⟨e₁.map_source hx₁_src, ?_⟩
        change e₁.symm (e₁ x₁) ∈ W₁ ∩ B₁
        rw [e₁.left_inv hx₁_src]
        exact ⟨hx₁_W₁ (Set.mem_singleton x₁), hx₁_B₁⟩
      have hopen_pre : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (W₁ ∩ B₁)) :=
        e₁.symm.isOpen_inter_preimage (hW₁_open.inter hB₁_open)
      obtain ⟨η₁, hη₁, hball_η₁⟩ := Metric.isOpen_iff.mp hopen_pre c₁ hc₁_pre
      let τ₁ : ℝ := min (r₁ / 2) (η₁ / 2)
      have hτ₁_pos : 0 < τ₁ := lt_min (by positivity) (by positivity)
      have hτ₁_lt_r₁ : τ₁ < r₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hτ₁_lt_η₁ : τ₁ < η₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hIcc_τ₁ : Set.Icc (c₁ - τ₁) (c₁ + τ₁) ⊆ e₁.target := fun y ⟨h1, h2⟩ ↦
        hIoo₁ ⟨by linarith, by linarith⟩
      have hmap_τ₁ : ∀ (z : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c₁ - τ₁) (c₁ + τ₁) →
          ((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm y ∈ B₁ := by
        intro z y ⟨h1, h2⟩
        have hy_ball : y ∈ Metric.ball c₁ η₁ := by
          rw [Real.ball_eq_Ioo]
          exact ⟨by linarith, by linarith⟩
        have hy_W₁ : e₁.symm y ∈ W₁ := (hball_η₁ hy_ball).2.1
        exact @hVW₁ (z, e₁.symm y) ⟨huniv_V₁ (Set.mem_univ z), hy_W₁⟩
      let B_τ₁ : Set X := e₁.source ∩ e₁ ⁻¹' Set.Ioo (c₁ - τ₁) (c₁ + τ₁)
      have hB_τ₁_open : IsOpen B_τ₁ := e₁.isOpen_inter_preimage isOpen_Ioo
      have hx₁_B_τ₁ : x₁ ∈ B_τ₁ :=
        ⟨hx₁_src, by rw [Set.mem_preimage]; exact ⟨by linarith, by linarith⟩⟩
      obtain ⟨x₂, hx₂_B, hx₂_U⟩ := mem_closure_iff.mp hx₁_cl B_τ₁ hB_τ₁_open hx₁_B_τ₁
      have hx₂_ne : x₂ ≠ x₁ := fun h ↦ hx₁_U (h ▸ hx₂_U)
      have hx₂_F : x₂ ∈ F := interior_subset hx₂_U
      let y₂ : ℝ := e₁ x₂
      have hy₂_Icc : y₂ ∈ Set.Icc (c₁ - τ₁) (c₁ + τ₁) := ⟨hx₂_B.2.1.le, hx₂_B.2.2.le⟩
      have hc₁_Icc : c₁ ∈ Set.Icc (c₁ - τ₁) (c₁ + τ₁) := ⟨by linarith, by linarith⟩
      have hy₂_ne : y₂ ≠ c₁ := fun h ↦ hx₂_ne (e₁.injOn hx₂_B.1 hx₁_src h)
      have hmono_x₁ : ∀ z : ℤ_[p],
          StrictMonoOn (fun y ↦ e₁ (((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm y))
            (Set.Icc (c₁ - τ₁) (c₁ + τ₁)) := by
        intro z
        rcases coord_conj_strictMono_or_strictAnti e₁ hτ₁_pos hIcc_τ₁ ((p : ℤ_[p]) ^ m * z)
            (fun y hy ↦ (hmap_τ₁ z y hy).1) with hmon | hant
        · exact hmon
        · exfalso
          have hfix_c₁ : e₁ (((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm c₁) = c₁ := by
            change e₁ (((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm (e₁ x₁)) = c₁
            rw [e₁.left_inv hx₁_src, hx₁_F z]
          have hfix_y₂ : e₁ (((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm y₂) = y₂ := by
            change e₁ (((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm (e₁ x₂)) = e₁ x₂
            rw [e₁.left_inv hx₂_B.1, hx₂_F z]
          rcases lt_or_gt_of_ne hy₂_ne with hlt | hgt
          · have h := hant hy₂_Icc hc₁_Icc hlt
            dsimp only at h
            rw [hfix_y₂, hfix_c₁] at h
            linarith
          · have h := hant hc₁_Icc hy₂_Icc hgt
            dsimp only at h
            rw [hfix_c₁, hfix_y₂] at h
            linarith
      let N₂ : Set (ℤ_[p] × X) :=
        (fun q : ℤ_[p] × X ↦ ((p : ℤ_[p]) ^ m * q.1) +ᵥ q.2) ⁻¹' B_τ₁
      have hN₂_open : IsOpen N₂ :=
        hB_τ₁_open.preimage ((continuous_const.mul continuous_fst).vadd continuous_snd)
      have hsub₂ : (Set.univ : Set ℤ_[p]) ×ˢ ({x₁} : Set X) ⊆ N₂ := by
        rintro ⟨z, y⟩ hzy
        have hy : y = x₁ := Set.mem_singleton_iff.mp hzy.2
        subst y
        change ((p : ℤ_[p]) ^ m * z) +ᵥ x₁ ∈ B_τ₁
        rw [hx₁_F z]
        exact hx₁_B_τ₁
      obtain ⟨V₂, W₂, _, hW₂_open, huniv_V₂, hx₁_W₂, hVW₂⟩ :=
        generalized_tube_lemma isCompact_univ isCompact_singleton hN₂_open hsub₂
      have hc₁_pre₂ : c₁ ∈ e₁.target ∩ e₁.symm ⁻¹' (W₂ ∩ B_τ₁) := by
        refine ⟨e₁.map_source hx₁_src, ?_⟩
        change e₁.symm (e₁ x₁) ∈ W₂ ∩ B_τ₁
        rw [e₁.left_inv hx₁_src]
        exact ⟨hx₁_W₂ (Set.mem_singleton x₁), hx₁_B_τ₁⟩
      have hopen_pre₂ : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (W₂ ∩ B_τ₁)) :=
        e₁.symm.isOpen_inter_preimage (hW₂_open.inter hB_τ₁_open)
      obtain ⟨η₂, hη₂, hball_η₂⟩ := Metric.isOpen_iff.mp hopen_pre₂ c₁ hc₁_pre₂
      let τ₂ : ℝ := min (τ₁ / 2) (η₂ / 2)
      have hτ₂_pos : 0 < τ₂ := lt_min (by positivity) (by positivity)
      have hτ₂_lt_η₂ : τ₂ < η₂ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hmap_τ₂ : ∀ (z : ℤ_[p]) (y : ℝ), y ∈ Set.Icc (c₁ - τ₂) (c₁ + τ₂) →
          ((p : ℤ_[p]) ^ m * z) +ᵥ e₁.symm y ∈ B_τ₁ := by
        intro z y ⟨h1, h2⟩
        have hy_ball : y ∈ Metric.ball c₁ η₂ := by
          rw [Real.ball_eq_Ioo]
          exact ⟨by linarith, by linarith⟩
        have hy_W₂ : e₁.symm y ∈ W₂ := (hball_η₂ hy_ball).2.1
        exact @hVW₂ (z, e₁.symm y) ⟨huniv_V₂ (Set.mem_univ z), hy_W₂⟩
      have hfix_nhds₁ := fixed_on_interval_of_strictMonoOn p e₁ hIcc_τ₁ m
        (fun z y hy ↦ (hmap_τ₁ z y hy).1) hmono_x₁ hmap_τ₂
      have hB_τ₂_open : IsOpen (e₁.source ∩ e₁ ⁻¹' Set.Ioo (c₁ - τ₂) (c₁ + τ₂)) :=
        e₁.isOpen_inter_preimage isOpen_Ioo
      have hx₁_B_τ₂ : x₁ ∈ e₁.source ∩ e₁ ⁻¹' Set.Ioo (c₁ - τ₂) (c₁ + τ₂) :=
        ⟨hx₁_src, by rw [Set.mem_preimage]; exact ⟨by linarith, by linarith⟩⟩
      exact hx₁_U (mem_interior.mpr ⟨_, hfix_nhds₁, hB_τ₂_open, hx₁_B_τ₂⟩)
  have hclopen : IsClopen U := ⟨hU_closed, isOpen_interior⟩
  have hU_univ : U = Set.univ := hclopen.eq_univ ⟨x₀, hx₀_U⟩
  have hpm_fix : ∀ x : X, ((p : ℤ_[p]) ^ m) +ᵥ x = (0 : ℤ_[p]) +ᵥ x := by
    intro x
    have hxU : x ∈ U := by rw [hU_univ]; trivial
    have hxF : x ∈ F := interior_subset hxU
    have h1 := hxF 1
    rw [mul_one] at h1
    rw [h1, zero_vadd]
  have hpm_zero : (p : ℤ_[p]) ^ m = 0 := hfaith.eq_of_vadd_eq_vadd hpm_fix
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact pow_ne_zero m hp_ne hpm_zero

theorem secondCountable_iUnion_open {X : Type*} [TopologicalSpace X] {ι : Type*} [Countable ι]
    {V : ι → Set X} (hV_open : ∀ i, IsOpen (V i))
    (hV_sc : ∀ i, SecondCountableTopology (V i)) :
    SecondCountableTopology (⋃ i, V i : Set X) := by
  let W : Set X := ⋃ i, V i
  let C_fam : ∀ i : ι, Set (Set W) := fun i ↦
    (fun s : Set (V i) ↦ (Subtype.val : W → X) ⁻¹' ((Subtype.val : V i → X) '' s)) ''
      (@TopologicalSpace.countableBasis (V i) _ (hV_sc i))
  let C : Set (Set W) := ⋃ i : ι, C_fam i
  have hC_count : C.Countable :=
    Set.countable_iUnion (fun i ↦
      (@TopologicalSpace.countable_countableBasis (V i) _ (hV_sc i)).image _)
  have hC_basis : TopologicalSpace.IsTopologicalBasis C := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro u hu
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
      obtain ⟨s, hs, rfl⟩ := hi
      have hs_open : IsOpen s :=
        @TopologicalSpace.isOpen_of_mem_countableBasis (V i) _ (hV_sc i) s hs
      have himg_open : IsOpen ((Subtype.val : V i → X) '' s) :=
        (hV_open i).isOpenMap_subtype_val s hs_open
      exact himg_open.preimage continuous_subtype_val
    · intro w O hwO hO_open
      obtain ⟨O_X, hOX_open, rfl⟩ := isOpen_induced_iff.mp hO_open
      obtain ⟨i, hwi⟩ := Set.mem_iUnion.mp w.2
      let w_i : V i := ⟨w.1, hwi⟩
      let O_i : Set (V i) := (Subtype.val : V i → X) ⁻¹' O_X
      have hOi_open : IsOpen O_i := hOX_open.preimage continuous_subtype_val
      have hwi_Oi : w_i ∈ O_i := hwO
      have hbasis_i := @TopologicalSpace.isBasis_countableBasis (V i) _ (hV_sc i)
      obtain ⟨s, hs_B, hwi_s, hs_sub⟩ :=
        hbasis_i.mem_nhds_iff.mp (hOi_open.mem_nhds hwi_Oi)
      refine ⟨(Subtype.val : W → X) ⁻¹' ((Subtype.val : V i → X) '' s),
        Set.mem_iUnion.mpr ⟨i, s, hs_B, rfl⟩, ⟨w_i, hwi_s, rfl⟩, ?_⟩
      rintro z ⟨z_i, hzi_s, hzi_eq⟩
      change z.1 ∈ O_X
      rw [← hzi_eq]
      exact hs_sub hzi_s
  exact @TopologicalSpace.IsTopologicalBasis.secondCountableTopology W _ C hC_basis hC_count

theorem secondCountable_union_open {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA_open : IsOpen A) (hB_open : IsOpen B)
    (hA_sc : SecondCountableTopology A) (hB_sc : SecondCountableTopology B) :
    SecondCountableTopology (A ∪ B : Set X) := by
  have heq : A ∪ B = ⋃ b : Bool, (if b then A else B) := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Bool.exists_bool]
    exact or_comm
  rw [heq]
  refine secondCountable_iUnion_open (fun b ↦ ?_) (fun b ↦ ?_)
  · cases b <;> assumption
  · cases b <;> assumption

theorem exists_open_connected_secondCountable_nhds {X : Type*} [TopologicalSpace X] (n : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (x : X) :
    ∃ B : Set X, IsOpen B ∧ IsConnected B ∧ SecondCountableTopology B ∧ x ∈ B := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hx : x ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  let b : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball (e x) r
  let B : Set X := e.source ∩ e ⁻¹' b
  have hB_open : IsOpen B := e.isOpen_inter_preimage Metric.isOpen_ball
  have hxB : x ∈ B := ⟨hx, Metric.mem_ball_self hr⟩
  have hB_eq_img : B = e.symm '' b := by
    ext z
    constructor
    · rintro ⟨hz_src, hz_b⟩
      exact ⟨e z, hz_b, e.left_inv hz_src⟩
    · rintro ⟨y, hy_b, rfl⟩
      have hy_t : y ∈ e.target := hball hy_b
      exact ⟨e.map_target hy_t, by rw [Set.mem_preimage, e.right_inv hy_t]; exact hy_b⟩
  have hb_conn : IsConnected b :=
    (convex_ball (e x) r).isConnected ⟨e x, Metric.mem_ball_self hr⟩
  have hB_conn : IsConnected B := by
    rw [hB_eq_img]
    exact hb_conn.image e.symm (e.continuousOn_invFun.mono hball)
  let hhomeo : B ≃ₜ b :=
    { toFun := fun z ↦ ⟨e z.1, z.2.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, e.map_target (hball y.2), by
        rw [Set.mem_preimage, e.right_inv (hball y.2)]
        exact y.2⟩
      left_inv := fun z ↦ Subtype.ext (e.left_inv z.2.1)
      right_inv := fun y ↦ Subtype.ext (e.right_inv (hball y.2))
      continuous_toFun :=
        (e.continuousOn.comp_continuous continuous_subtype_val (fun z ↦ z.2.1)).subtype_mk _
      continuous_invFun :=
        (e.continuousOn_invFun.comp_continuous continuous_subtype_val
          (fun y ↦ hball y.2)).subtype_mk _ }
  have hB_sc : SecondCountableTopology B := by
    convert TopologicalSpace.secondCountableTopology_induced B b hhomeo
    exact hhomeo.isInducing.eq_induced
  exact ⟨B, hB_open, hB_conn, hB_sc, hxB⟩

theorem exists_open_connected_secondCountable_pair {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (x₀ y : X) :
    ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ SecondCountableTopology V ∧ x₀ ∈ V ∧ y ∈ V := by
  let S : Set X :=
    {z : X | ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ SecondCountableTopology V ∧ x₀ ∈ V ∧ z ∈ V}
  have hx₀S : x₀ ∈ S := by
    obtain ⟨B, hBo, hBc, hBsc, hx₀B⟩ := exists_open_connected_secondCountable_nhds n x₀
    exact ⟨B, hBo, hBc, hBsc, hx₀B, hx₀B⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro z ⟨V, hVo, hVc, hVsc, hx₀V, hzV⟩
    obtain ⟨B, hBo, hBc, hBsc, hzB⟩ := exists_open_connected_secondCountable_nhds n z
    refine ⟨B, ?_, hBo, hzB⟩
    intro w hwB
    have hunion_eq : V ∪ B = ⋃ b : Bool, (if b then V else B) := by
      ext u; simp only [Set.mem_union, Set.mem_iUnion, Bool.exists_bool]; exact or_comm
    have hunion_pre : IsPreconnected (V ∪ B) := by
      rw [hunion_eq]
      refine isPreconnected_iUnion ⟨z, Set.mem_iInter.mpr (fun b ↦ ?_)⟩ (fun b ↦ ?_)
      · cases b <;> assumption
      · cases b
        · exact hBc.isPreconnected
        · exact hVc.isPreconnected
    exact ⟨V ∪ B, hVo.union hBo, ⟨⟨x₀, Or.inl hx₀V⟩, hunion_pre⟩,
      secondCountable_union_open hVo hBo hVsc hBsc, Or.inl hx₀V, Or.inr hwB⟩
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro z hzSc
    obtain ⟨B, hBo, hBc, hBsc, hzB⟩ := exists_open_connected_secondCountable_nhds n z
    refine ⟨B, ?_, hBo, hzB⟩
    intro w hwB hwS
    obtain ⟨V, hVo, hVc, hVsc, hx₀V, hwV⟩ := hwS
    have hunion_eq : V ∪ B = ⋃ b : Bool, (if b then V else B) := by
      ext u; simp only [Set.mem_union, Set.mem_iUnion, Bool.exists_bool]; exact or_comm
    have hunion_pre : IsPreconnected (V ∪ B) := by
      rw [hunion_eq]
      refine isPreconnected_iUnion ⟨w, Set.mem_iInter.mpr (fun b ↦ ?_)⟩ (fun b ↦ ?_)
      · cases b <;> assumption
      · cases b
        · exact hBc.isPreconnected
        · exact hVc.isPreconnected
    exact hzSc ⟨V ∪ B, hVo.union hBo, ⟨⟨x₀, Or.inl hx₀V⟩, hunion_pre⟩,
      secondCountable_union_open hVo hBo hVsc hBsc, Or.inl hx₀V, Or.inr hzB⟩
  have hS_clopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
  have hS_univ : S = Set.univ := hS_clopen.eq_univ ⟨x₀, hx₀S⟩
  have hyS : y ∈ S := by rw [hS_univ]; trivial
  exact hyS

theorem small_of_t2_secondCountable {W : Type*} [TopologicalSpace W] [T2Space W]
    [SecondCountableTopology W] : Small.{0} W := by
  let B : Set (Set W) := TopologicalSpace.countableBasis W
  obtain ⟨idx, hidx_inj⟩ :=
    Set.countable_iff_exists_injOn.mp (TopologicalSpace.countable_countableBasis W)
  let φ : W → Set ℕ := fun w ↦ {m : ℕ | ∃ u ∈ B, idx u = m ∧ w ∈ u}
  have hφ_inj : Function.Injective φ := by
    intro w₁ w₂ heq
    by_contra hw_ne
    obtain ⟨U₁, U₂, hU₁_open, hU₂_open, hw₁_U₁, hw₂_U₂, hdisj⟩ := t2_separation hw_ne
    obtain ⟨u, hu_B, hw₁_u, hu_sub⟩ :=
      (TopologicalSpace.isBasis_countableBasis W).mem_nhds_iff.mp (hU₁_open.mem_nhds hw₁_U₁)
    have hmem₁ : idx u ∈ φ w₁ := ⟨u, hu_B, rfl, hw₁_u⟩
    rw [heq] at hmem₁
    obtain ⟨u', hu'_B, hidx_eq, hw₂_u'⟩ := hmem₁
    have hu_eq : u' = u := hidx_inj hu'_B hu_B hidx_eq
    rw [hu_eq] at hw₂_u'
    exact Set.disjoint_left.mp hdisj (hu_sub hw₂_u') hw₂_U₂
  exact @small_of_injective W (Set ℕ) inferInstance φ hφ_inj

theorem not_faithfulVAdd_of_secondCountable_type0 (n : ℕ)
    (h_sc0 : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
      [SecondCountableTopology Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
      ¬ FaithfulVAdd ℤ_[p] Y)
    {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X] :
    ¬ FaithfulVAdd ℤ_[p] X := by
  intro hfaith
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hex_witness : ∀ k : ℕ, ∃ y : X, ((p : ℤ_[p]) ^ k) +ᵥ y ≠ y := by
    intro k
    by_contra hall
    push Not at hall
    have hvadd : ∀ y : X, ((p : ℤ_[p]) ^ k) +ᵥ y = (0 : ℤ_[p]) +ᵥ y := fun y ↦ by
      rw [hall y, zero_vadd]
    exact pow_ne_zero k hp_ne (hfaith.eq_of_vadd_eq_vadd hvadd)
  choose y hy using hex_witness
  choose V₀ hV₀_open hV₀_conn hV₀_sc hx₀_V₀ hy_V₀ using
    fun k : ℕ ↦ exists_open_connected_secondCountable_pair n x₀ (y k)
  let A₀ : Set X := ⋃ k : ℕ, V₀ k
  have hA₀_open : IsOpen A₀ := isOpen_iUnion hV₀_open
  have hx₀_A₀ : x₀ ∈ A₀ := Set.mem_iUnion.mpr ⟨0, hx₀_V₀ 0⟩
  have hA₀_conn : IsConnected A₀ :=
    ⟨⟨x₀, hx₀_A₀⟩,
      isPreconnected_iUnion ⟨x₀, Set.mem_iInter.mpr hx₀_V₀⟩ (fun k ↦ (hV₀_conn k).isPreconnected)⟩
  have hA₀_sc : SecondCountableTopology A₀ := secondCountable_iUnion_open hV₀_open hV₀_sc
  choose C hC_open hC_conn hC_sc hx₀_C hmx₀_C using
    fun m : ℤ ↦ exists_open_connected_secondCountable_pair n x₀ ((m : ℤ_[p]) +ᵥ x₀)
  let vaddHomeo : ℤ_[p] → X ≃ₜ X := fun a ↦
    { toFun := fun x ↦ a +ᵥ x
      invFun := fun x ↦ (-a) +ᵥ x
      left_inv := fun x ↦ neg_vadd_vadd a x
      right_inv := fun x ↦ vadd_neg_vadd a x
      continuous_toFun := continuous_const.vadd continuous_id
      continuous_invFun := continuous_const.vadd continuous_id }
  let step : Set X → Set X := fun S ↦
    S ∪ ⋃ m : ℤ, (((m : ℤ_[p]) +ᵥ ·) '' S ∪ C m)
  have hstep : ∀ {S : Set X},
      IsOpen S → IsConnected S → SecondCountableTopology S → x₀ ∈ S →
      IsOpen (step S) ∧ IsConnected (step S) ∧ SecondCountableTopology (step S) ∧ x₀ ∈ step S := by
    intro S hSo hSc hSsc hx₀S
    let T : ℤ → Set X := fun m ↦ ((m : ℤ_[p]) +ᵥ ·) '' S
    have hTo : ∀ m : ℤ, IsOpen (T m) := fun m ↦ (vaddHomeo (m : ℤ_[p])).isOpenMap S hSo
    have hTc : ∀ m : ℤ, IsConnected (T m) := fun m ↦
      hSc.image _ (continuous_const.vadd continuous_id).continuousOn
    have hTsc : ∀ m : ℤ, SecondCountableTopology (T m) := fun m ↦ by
      let hsub : S ≃ₜ T m := (vaddHomeo (m : ℤ_[p])).image S
      convert TopologicalSpace.secondCountableTopology_induced (T m) S hsub.symm
      exact hsub.symm.isInducing.eq_induced
    let U_m : ℤ → Set X := fun m ↦ T m ∪ C m
    have hUmo : ∀ m : ℤ, IsOpen (U_m m) := fun m ↦ (hTo m).union (hC_open m)
    have hUmsc : ∀ m : ℤ, SecondCountableTopology (U_m m) := fun m ↦
      secondCountable_union_open (hTo m) (hC_open m) (hTsc m) (hC_sc m)
    have hUmc : ∀ m : ℤ, IsConnected (U_m m) := fun m ↦ by
      have heq : U_m m = ⋃ b : Bool, (if b then T m else C m) := by
        ext u; simp only [U_m, Set.mem_union, Set.mem_iUnion, Bool.exists_bool]; exact or_comm
      have hmx₀_Tm : (m : ℤ_[p]) +ᵥ x₀ ∈ T m := ⟨x₀, hx₀S, rfl⟩
      refine ⟨⟨x₀, Or.inr (hx₀_C m)⟩, ?_⟩
      rw [heq]
      refine isPreconnected_iUnion
        ⟨(m : ℤ_[p]) +ᵥ x₀, Set.mem_iInter.mpr (fun b ↦ ?_)⟩ (fun b ↦ ?_)
      · cases b
        · exact hmx₀_C m
        · exact hmx₀_Tm
      · cases b
        · exact (hC_conn m).isPreconnected
        · exact (hTc m).isPreconnected
    have hstep_open : IsOpen (step S) := hSo.union (isOpen_iUnion hUmo)
    have hstep_sc : SecondCountableTopology (step S) :=
      secondCountable_union_open hSo (isOpen_iUnion hUmo) hSsc
        (secondCountable_iUnion_open hUmo hUmsc)
    have hU_union_conn : IsConnected (⋃ m : ℤ, U_m m) :=
      ⟨⟨x₀, Set.mem_iUnion.mpr ⟨0, Or.inr (hx₀_C 0)⟩⟩,
        isPreconnected_iUnion
          ⟨x₀, Set.mem_iInter.mpr (fun m ↦ Or.inr (hx₀_C m))⟩
          (fun m ↦ (hUmc m).isPreconnected)⟩
    have hstep_eq : step S = ⋃ b : Bool, (if b then S else ⋃ m : ℤ, U_m m) := by
      ext u; simp [step, U_m, T, Bool.exists_bool, or_comm]
    have hstep_conn : IsConnected (step S) := by
      refine ⟨⟨x₀, Or.inl hx₀S⟩, ?_⟩
      rw [hstep_eq]
      refine isPreconnected_iUnion ⟨x₀, Set.mem_iInter.mpr (fun b ↦ ?_)⟩ (fun b ↦ ?_)
      · cases b
        · exact Set.mem_iUnion.mpr ⟨0, Or.inr (hx₀_C 0)⟩
        · exact hx₀S
      · cases b
        · exact hU_union_conn.isPreconnected
        · exact hSc.isPreconnected
    exact ⟨hstep_open, hstep_conn, hstep_sc, Or.inl hx₀S⟩
  have hiter : ∀ d : ℕ, IsOpen (step^[d] A₀) ∧ IsConnected (step^[d] A₀) ∧
      SecondCountableTopology (step^[d] A₀) ∧ x₀ ∈ step^[d] A₀ := by
    intro d
    induction d with
    | zero => exact ⟨hA₀_open, hA₀_conn, hA₀_sc, hx₀_A₀⟩
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact hstep ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
  let W_set : Set X := ⋃ d : ℕ, step^[d] A₀
  have hW_open : IsOpen W_set := isOpen_iUnion (fun d ↦ (hiter d).1)
  have hW_conn : IsConnected W_set :=
    ⟨⟨x₀, Set.mem_iUnion.mpr ⟨0, hx₀_A₀⟩⟩,
      isPreconnected_iUnion ⟨x₀, Set.mem_iInter.mpr (fun d ↦ (hiter d).2.2.2)⟩
        (fun d ↦ (hiter d).2.1.isPreconnected)⟩
  have hW_sc : SecondCountableTopology W_set :=
    secondCountable_iUnion_open (fun d ↦ (hiter d).1) (fun d ↦ (hiter d).2.2.1)
  have hW_int : ∀ (m : ℤ) (w : X), w ∈ W_set → (m : ℤ_[p]) +ᵥ w ∈ W_set := by
    intro m w hw
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hw
    refine Set.mem_iUnion.mpr ⟨d + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inl ⟨w, hd, rfl⟩⟩)
  have hW_inv : ∀ (z : ℤ_[p]) (w : X), w ∈ W_set → z +ᵥ w ∈ W_set := by
    intro z w hw
    let x : X := z +ᵥ w
    have hneg : (-z) +ᵥ x ∈ W_set := by
      simpa [x, neg_vadd_vadd] using hw
    let P : Set ℤ_[p] := (fun a : ℤ_[p] ↦ a +ᵥ x) ⁻¹' W_set
    have hP_open : IsOpen P := hW_open.preimage (continuous_id.vadd continuous_const)
    have hneg_cl : (-z : ℤ_[p]) ∈ closure (Set.range (Int.cast : ℤ → ℤ_[p])) :=
      PadicInt.denseRange_intCast (-z)
    obtain ⟨_, hP_mem, m, rfl⟩ := mem_closure_iff.mp hneg_cl P hP_open hneg
    have hmx : (m : ℤ_[p]) +ᵥ x ∈ W_set := hP_mem
    have hback := hW_int (-m) ((m : ℤ_[p]) +ᵥ x) hmx
    have hsum : ((-m : ℤ) : ℤ_[p]) + (m : ℤ_[p]) = 0 := by push_cast; ring
    rwa [vadd_vadd, hsum, zero_vadd] at hback
  let W_opens : TopologicalSpace.Opens X := ⟨W_set, hW_open⟩
  have : ConnectedSpace W_opens := isConnected_iff_connectedSpace.mp hW_conn
  have : SecondCountableTopology W_opens := hW_sc
  let : AddAction ℤ_[p] W_opens :=
    { vadd := fun z w ↦ ⟨z +ᵥ w.1, hW_inv z w.1 w.2⟩
      zero_vadd := fun w ↦ Subtype.ext (zero_vadd ℤ_[p] w.1)
      add_vadd := fun z₁ z₂ w ↦ Subtype.ext (add_vadd z₁ z₂ w.1) }
  have : ContinuousVAdd ℤ_[p] W_opens :=
    ⟨((continuous_fst.vadd (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩
  have hW_faith : FaithfulVAdd ℤ_[p] W_opens := by
    refine ⟨fun {z₁ z₂} h ↦ ?_⟩
    let z : ℤ_[p] := z₁ - z₂
    have hz_fix : ∀ w : X, w ∈ W_set → z +ᵥ w = w := by
      intro w hw
      have hw' : (-z₂) +ᵥ w ∈ W_set := hW_inv (-z₂) w hw
      have heq := congrArg Subtype.val (h ⟨(-z₂) +ᵥ w, hw'⟩)
      change z₁ +ᵥ ((-z₂) +ᵥ w) = z₂ +ᵥ ((-z₂) +ᵥ w) at heq
      rw [vadd_vadd, vadd_neg_vadd] at heq
      simpa [z, sub_eq_add_neg] using heq
    by_contra hne
    have hz_ne : z ≠ 0 := sub_ne_zero.mpr hne
    have hspec := PadicInt.unitCoeff_spec hz_ne
    let k : ℕ := z.valuation
    let u : ℤ_[p]ˣ := PadicInt.unitCoeff hz_ne
    have hyk_W : y k ∈ W_set :=
      Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨k, hy_V₀ k⟩⟩
    let S_fix : Set ℤ_[p] := {a : ℤ_[p] | (a * z) +ᵥ y k = y k}
    have hS_closed : IsClosed S_fix :=
      isClosed_eq ((continuous_id.mul continuous_const).vadd continuous_const) continuous_const
    have hnat_mem : Set.range (Nat.cast : ℕ → ℤ_[p]) ⊆ S_fix := by
      rintro _ ⟨m, rfl⟩
      induction m with
      | zero =>
        change ((0 : ℕ) : ℤ_[p]) * z +ᵥ y k = y k
        simp
      | succ m ih =>
        change ((m + 1 : ℕ) : ℤ_[p]) * z +ᵥ y k = y k
        have hexp : ((m + 1 : ℕ) : ℤ_[p]) * z = z + (m : ℤ_[p]) * z := by
          push_cast; ring
        rw [hexp, add_vadd]
        have hm_eq : ((m : ℤ_[p]) * z) +ᵥ y k = y k := ih
        rw [hm_eq]
        exact hz_fix (y k) hyk_W
    have huinv_mem : (↑(u⁻¹) : ℤ_[p]) ∈ S_fix :=
      (closure_minimal hnat_mem hS_closed) (PadicInt.denseRange_natCast (↑(u⁻¹) : ℤ_[p]))
    have hpk_eq : (↑(u⁻¹) : ℤ_[p]) * z = (p : ℤ_[p]) ^ k := by
      calc
        (↑(u⁻¹) : ℤ_[p]) * z = (↑(u⁻¹) : ℤ_[p]) * ((u : ℤ_[p]) * (p : ℤ_[p]) ^ k) := by
          rw [← hspec]
        _ = ((↑(u⁻¹) : ℤ_[p]) * (u : ℤ_[p])) * (p : ℤ_[p]) ^ k := by ring
        _ = (p : ℤ_[p]) ^ k := by rw [Units.inv_mul u, one_mul]
    have hfix_yk : ((p : ℤ_[p]) ^ k) +ᵥ y k = y k := by
      change ((↑(u⁻¹) : ℤ_[p]) * z) +ᵥ y k = y k at huinv_mem
      rwa [hpk_eq] at huinv_mem
    exact hy k hfix_yk
  have : Small.{0} W_opens := small_of_t2_secondCountable
  let e : W_opens ≃ Shrink.{0} W_opens := equivShrink.{0} W_opens
  let Y : Type := Shrink.{0} W_opens
  let tY : TopologicalSpace Y := TopologicalSpace.induced e.symm inferInstance
  let he : W_opens ≃ₜ Y :=
    { toEquiv := e
      continuous_toFun := by
        rw [continuous_induced_rng]
        change Continuous (e.symm ∘ e)
        simpa [Function.comp_def] using continuous_id'
      continuous_invFun := continuous_induced_dom }
  have : T2Space Y := he.t2Space
  have : ConnectedSpace Y := he.surjective.connectedSpace he.continuous
  have : SecondCountableTopology Y :=
    TopologicalSpace.secondCountableTopology_induced Y W_opens e.symm
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) Y := he.chartedSpace
  let : AddAction ℤ_[p] Y :=
    { vadd := fun z y ↦ e (z +ᵥ e.symm y)
      zero_vadd := fun y ↦ by simp
      add_vadd := fun z₁ z₂ y ↦ by simp [add_vadd] }
  have : ContinuousVAdd ℤ_[p] Y :=
    ⟨he.continuous.comp (continuous_fst.vadd (he.symm.continuous.comp continuous_snd))⟩
  have hY_faith : FaithfulVAdd ℤ_[p] Y := by
    refine ⟨fun {z₁ z₂} h ↦ hW_faith.eq_of_vadd_eq_vadd (fun w ↦ ?_)⟩
    have hw := h (e w)
    change e (z₁ +ᵥ e.symm (e w)) = e (z₂ +ᵥ e.symm (e w)) at hw
    rw [e.symm_apply_apply] at hw
    exact e.injective hw
  exact h_sc0 p hY_faith

/-- Low-dimensional second-countable regime (`n = 2` or `n = 3`, solved classically by
Montgomery–Zippin and Pardon) of the `p`-adic Hilbert–Smith conjecture in `Type 0`. -/
def H1 : Prop :=
  ∀ (n : ℕ), (n = 2 ∨ n = 3) →
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
      ¬ FaithfulVAdd ℤ_[p] Y

/-- Higher-dimensional second-countable regime (`4 ≤ n`) of the `p`-adic Hilbert–Smith conjecture
in `Type 0`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
      ¬ FaithfulVAdd ℤ_[p] Y

theorem main : H1 → H2 → type_of% @Hilbert5.hilbert_smith_padic_formulation := by
  intro h1 h2 n X _ _ _ _ p _ _ _
  have hcases : n = 0 ∨ n = 1 ∨ (n = 2 ∨ n = 3) ∨ 4 ≤ n := by omega
  rcases hcases with rfl | rfl | h23 | h4
  · exact not_faithfulVAdd_padicInt_dim_zero p
  · exact not_faithfulVAdd_padicInt_dim_one p
  · exact not_faithfulVAdd_of_secondCountable_type0 n (h1 n h23) p
  · exact not_faithfulVAdd_of_secondCountable_type0 n (h2 n h4) p

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1
