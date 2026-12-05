import OMAStatements.S_mo_347589

namespace OMA.P_mo_347589

open OMA.S_mo_347589 Set
open scoped ContDiff

/-- Projection of R^n onto its first k coordinates. -/
noncomputable def pr (k n : ℕ) (h : k ≤ n) : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.castLE h j)

/-- Inclusion of R^k in R^n as the first k coordinates. -/
noncomputable def inc (k n : ℕ) : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    if h : i.1 < k then ContinuousLinearMap.proj (⟨i.1, h⟩ : Fin k) else 0

theorem pr_inc {k n : ℕ} (h : k ≤ n) (y : Fin k → ℝ) : pr k n h (inc k n y) = y := by
  funext j
  simp [pr, inc]

theorem inc_zero_coord {k n : ℕ} (y : Fin k → ℝ) (i : Fin n) (hi : k ≤ i.1) :
    inc k n y i = 0 := by
  simp [inc, Nat.not_lt.mpr hi]

theorem inc_pr {k n : ℕ} (h : k ≤ n) (z : Fin n → ℝ) (hz : ∀ i : Fin n, k ≤ i.1 → z i = 0) :
    inc k n (pr k n h z) = z := by
  funext i
  by_cases hi : i.1 < k
  · simp [pr, inc, hi, Fin.castLE]
  · simp [inc, hi, hz i (Nat.not_lt.mp hi)]

theorem spivak_to_milnor {n k : ℕ} (h : k ≤ n) (M : Set (Fin n → ℝ))
    (hS : IsSpivakManifold k M) : IsMilnorManifold k M := by
  intro p hp
  obtain ⟨U, V, hU, hV, hpU, f, g, hf, hg, hfUV, hgVU, hgf, hfg, him⟩ := hS p hp
  have key : ∀ x ∈ M ∩ U, f x ∈ V ∩ {y | ∀ i : Fin n, k ≤ i.1 → y i = 0} := by
    intro x hx
    rw [← him]
    exact mem_image_of_mem f hx
  refine ⟨U, hU, hpU, (inc k n) ⁻¹' V, hV.preimage (inc k n).continuous,
    fun x => pr k n h (f x), fun y => g (inc k n y), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    show inc k n (pr k n h (f x)) ∈ V
    rw [inc_pr h _ (key x hx).2]
    exact (key x hx).1
  · intro y hy
    have hy' : inc k n y ∈ f '' (M ∩ U) := by
      rw [him]
      exact ⟨hy, fun i hi => inc_zero_coord y i hi⟩
    obtain ⟨x, hx, hxy⟩ := hy'
    show g (inc k n y) ∈ M ∩ U
    rw [← hxy, hgf x hx.2]
    exact hx
  · intro x hx
    show g (inc k n (pr k n h (f x))) = x
    rw [inc_pr h _ (key x hx).2]
    exact hgf x hx.2
  · intro y hy
    show pr k n h (f (g (inc k n y))) = y
    rw [hfg _ hy, pr_inc]
  · intro x hx
    exact ⟨U, hU, hx.2, fun x => pr k n h (f x), (pr k n h).contDiff.comp_contDiffOn hf,
      fun _ _ => rfl⟩
  · intro y hy
    exact ⟨(inc k n) ⁻¹' V, hV.preimage (inc k n).continuous, hy, fun y => g (inc k n y),
      hg.comp (inc k n).contDiff.contDiffOn (fun y hy => hy), fun _ _ => rfl⟩

/-- A linear map that sends the kernel of `B` injectively into the kernel of `pr`. -/
theorem exists_compl {n k : ℕ} (h : k ≤ n) (A : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ))
    (B : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ)) (hBA : ∀ y, B (A y) = y) :
    ∃ N : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
      (∀ x, pr k n h (N x) = 0) ∧ ∀ x, B x = 0 → N x = 0 → x = 0 := by
  have rk : ∀ (C : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)), Function.Surjective C →
      Module.finrank ℝ (LinearMap.ker C) + k = n := by
    intro C hC
    have h1 := LinearMap.finrank_range_add_finrank_ker C
    rw [LinearMap.range_eq_top.mpr hC, finrank_top] at h1
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    omega
  have hBs : Function.Surjective (B : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)) :=
    fun y => ⟨A y, hBA y⟩
  have hps : Function.Surjective ((pr k n h : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ)) :
      (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)) := fun y => ⟨inc k n y, pr_inc h y⟩
  have e : LinearMap.ker (B : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)) ≃ₗ[ℝ]
      LinearMap.ker ((pr k n h : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ)) :
        (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)) :=
    LinearEquiv.ofFinrankEq _ _ (by have := rk _ hBs; have := rk _ hps; omega)
  have hP : ∀ x, ((LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) -
      (A : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ)).comp (B : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ))) x ∈
      LinearMap.ker (B : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)) := by
    intro x
    simp [LinearMap.mem_ker, hBA]
  refine ⟨LinearMap.toContinuousLinearMap ((Submodule.subtype _).comp
    (e.toLinearMap.comp (LinearMap.codRestrict _ _ hP))), ?_, ?_⟩
  · intro x
    simp
  · intro x hBx hNx
    have h1 : e (LinearMap.codRestrict _ _ hP x) = 0 := by
      apply Subtype.ext
      simpa using hNx
    have h2 := e.map_eq_zero_iff.mp h1
    have h3 := congrArg Subtype.val h2
    simpa [hBx] using h3

theorem exists_equiv {n : ℕ} (T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hT : ∀ x, T x = 0 → x = 0) :
    ∃ T' : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ), (T' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = T := by
  have hinj : Function.Injective (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :=
    (injective_iff_map_eq_zero _).mpr hT
  refine ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, ?_⟩
  ext x i
  simp

theorem milnor_to_spivak {n k : ℕ} (h : k ≤ n) (M : Set (Fin n → ℝ))
    (hMil : IsMilnorManifold k M) : IsSpivakManifold k M := by
  intro p hp
  obtain ⟨W, hW, hpW, V, hV, φ, ψ, hφ, hψ, hψφ, hφψ, sφ, sψ⟩ := hMil p hp
  have hpMW : p ∈ M ∩ W := ⟨hp, hpW⟩
  obtain ⟨q, hq⟩ : ∃ q, q = φ p := ⟨_, rfl⟩
  have hqV : q ∈ V := hq ▸ hφ hpMW
  obtain ⟨U1, hU1, hpU1, F, hF, hFφ⟩ := sφ p hpMW
  obtain ⟨V1, hV1, hqV1, G, hG, hGψ⟩ := sψ q hqV
  have hGq : G q = p := by
    rw [hGψ q ⟨hqV, hqV1⟩, hq]
    exact hψφ p hpMW
  have hFp : F p = q := by
    rw [hFφ p ⟨hpMW, hpU1⟩, hq]
  -- a neighbourhood of q on which F ∘ G = id
  obtain ⟨V2, hV2def⟩ : ∃ V2 : Set (Fin k → ℝ), V2 = (V ∩ V1) ∩ G ⁻¹' (U1 ∩ W) := ⟨_, rfl⟩
  have hV2 : IsOpen V2 := by
    rw [hV2def]
    exact (hG.continuousOn.mono inter_subset_right).isOpen_inter_preimage (hV.inter hV1)
      (hU1.inter hW)
  have hV2sub : ∀ y ∈ V2, (y ∈ V ∧ y ∈ V1) ∧ G y ∈ U1 ∧ G y ∈ W := by
    intro y hy
    rw [hV2def] at hy
    exact hy
  have hqV2 : q ∈ V2 := by
    rw [hV2def]
    refine ⟨⟨hqV, hqV1⟩, ?_⟩
    show G q ∈ U1 ∩ W
    rw [hGq]
    exact ⟨hpU1, hpW⟩
  have hGM : ∀ y ∈ V2, G y ∈ M ∩ W := by
    intro y hy
    rw [hGψ y (hV2sub y hy).1]
    exact hψ (hV2sub y hy).1.1
  have hFG : ∀ y ∈ V2, F (G y) = y := by
    intro y hy
    rw [hFφ (G y) ⟨hGM y hy, (hV2sub y hy).2.1⟩, hGψ y (hV2sub y hy).1]
    exact hφψ y (hV2sub y hy).1.1
  -- derivatives
  obtain ⟨A, hA⟩ : ∃ A, A = fderiv ℝ G q := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = fderiv ℝ F p := ⟨_, rfl⟩
  have hFd : HasFDerivAt F B p := by
    rw [hB]
    exact ((hF.contDiffAt (hU1.mem_nhds hpU1)).differentiableAt (by simp)).hasFDerivAt
  have hGd : HasFDerivAt G A q := by
    rw [hA]
    exact ((hG.contDiffAt (hV1.mem_nhds hqV1)).differentiableAt (by simp)).hasFDerivAt
  have hBA : ∀ y, B (A y) = y := by
    have hFd' : HasFDerivAt F B (G q) := by rw [hGq]; exact hFd
    have h1 : HasFDerivAt (F ∘ G) (B.comp A) q := hFd'.comp q hGd
    have h2 : HasFDerivAt (F ∘ G) (ContinuousLinearMap.id ℝ (Fin k → ℝ)) q :=
      (hasFDerivAt_id q).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hV2.mem_nhds hqV2) hFG)
    have h3 := h1.unique h2
    intro y
    have := congrArg (fun L => L y) h3
    simpa using this
  obtain ⟨N, hN1, hN2⟩ := exists_compl h A B hBA
  obtain ⟨T, hT⟩ : ∃ T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
      T = (inc k n).comp B + N.comp (ContinuousLinearMap.id ℝ (Fin n → ℝ) - A.comp B) :=
    ⟨_, rfl⟩
  have hTinj : ∀ x, T x = 0 → x = 0 := by
    intro x hx
    rw [hT] at hx
    have hx' : inc k n (B x) + N (x - A (B x)) = 0 := by simpa using hx
    have hBx : B x = 0 := by
      have := congrArg (pr k n h) hx'
      rw [map_add, pr_inc, hN1, add_zero, map_zero] at this
      exact this
    rw [hBx, map_zero, map_zero, zero_add, sub_zero] at hx'
    exact hN2 x hBx hx'
  obtain ⟨T', hT'⟩ := exists_equiv T hTinj
  -- the flattening map
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : (Fin n → ℝ) → (Fin n → ℝ),
      ∀ x, Θ x = inc k n (F x) + N (x - G (F x)) := ⟨_, fun _ => rfl⟩
  have hΘfun : Θ = fun x => inc k n (F x) + N (x - G (F x)) := funext hΘ
  have hΘd : HasFDerivAt Θ (T' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) p := by
    rw [hT', hT, hΘfun]
    have hGd' : HasFDerivAt G A (F p) := by rw [hFp]; exact hGd
    exact ((inc k n).hasFDerivAt.comp p hFd).add
      (N.hasFDerivAt.comp p ((hasFDerivAt_id p).sub (hGd'.comp p hFd)))
  obtain ⟨S0, hS0def⟩ : ∃ S0 : Set (Fin n → ℝ), S0 = W ∩ (U1 ∩ F ⁻¹' V2) := ⟨_, rfl⟩
  have hS0 : IsOpen S0 := by
    rw [hS0def]
    exact hW.inter (hF.continuousOn.isOpen_inter_preimage hU1 hV2)
  have hS0sub : ∀ x ∈ S0, x ∈ W ∧ x ∈ U1 ∧ F x ∈ V2 := by
    intro x hx
    rw [hS0def] at hx
    exact hx
  have hpS0 : p ∈ S0 := by
    rw [hS0def]
    refine ⟨hpW, hpU1, ?_⟩
    show F p ∈ V2
    rw [hFp]
    exact hqV2
  have hΘsm : ContDiffOn ℝ ∞ Θ S0 := by
    have hFS : ContDiffOn ℝ ∞ F S0 := hF.mono fun x hx => (hS0sub x hx).2.1
    have hGF : ContDiffOn ℝ ∞ (fun x => G (F x)) S0 :=
      hG.comp hFS fun x hx => (hV2sub _ (hS0sub x hx).2.2).1.2
    rw [hΘfun]
    exact ((inc k n).contDiff.comp_contDiffOn hFS).add
      (N.contDiff.comp_contDiffOn (contDiffOn_id.sub hGF))
  obtain ⟨S, hSdef⟩ : ∃ S : Set (Fin n → ℝ), S = S0 ∩ (fderiv ℝ Θ) ⁻¹'
      (range ((↑) : ((Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))) :=
    ⟨_, rfl⟩
  have hS : IsOpen S := by
    rw [hSdef]
    exact (hΘsm.continuousOn_fderiv_of_isOpen hS0 (by simp)).isOpen_inter_preimage hS0
      ContinuousLinearEquiv.isOpen
  have hSsub : ∀ x ∈ S, x ∈ S0 ∧ ∃ L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
      (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = fderiv ℝ Θ x := by
    intro x hx
    rw [hSdef] at hx
    exact hx
  have hpS : p ∈ S := by
    rw [hSdef]
    exact ⟨hpS0, T', hΘd.fderiv.symm⟩
  have hΘat : ∀ x ∈ S0, ContDiffAt ℝ ∞ Θ x := fun x hx => hΘsm.contDiffAt (hS0.mem_nhds hx)
  obtain ⟨e, he, hpe⟩ : ∃ e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ),
      (e : (Fin n → ℝ) → (Fin n → ℝ)) = Θ ∧ p ∈ e.source :=
    ⟨(hΘat p hpS0).toOpenPartialHomeomorph Θ hΘd (by simp),
      rfl, (hΘat p hpS0).mem_toOpenPartialHomeomorph_source hΘd (by simp)⟩
  -- on S0 ∩ M the map Θ is inc ∘ F
  have hΘM : ∀ x ∈ M, x ∈ S0 → Θ x = inc k n (F x) := by
    intro x hxM hx
    obtain ⟨hxW, hxU1, hFx⟩ := hS0sub x hx
    have h1 : F x = φ x := hFφ x ⟨⟨hxM, hxW⟩, hxU1⟩
    have h2 : G (F x) = x := by
      rw [hGψ _ (hV2sub _ hFx).1, h1]
      exact hψφ x ⟨hxM, hxW⟩
    rw [hΘ, h2, sub_self, map_zero, add_zero]
  have hΘG : ∀ y ∈ V2, Θ (G y) = inc k n y := by
    intro y hy
    rw [hΘ, hFG y hy, sub_self, map_zero, add_zero]
  obtain ⟨V3, hV3def⟩ : ∃ V3 : Set (Fin n → ℝ),
      V3 = (pr k n h) ⁻¹' (V2 ∩ G ⁻¹' (e.source ∩ S)) := ⟨_, rfl⟩
  have hV3 : IsOpen V3 := by
    rw [hV3def]
    refine IsOpen.preimage (pr k n h).continuous ?_
    exact (hG.continuousOn.mono fun y hy => (hV2sub y hy).1.2).isOpen_inter_preimage hV2
      (e.open_source.inter hS)
  have hV3sub : ∀ z ∈ V3, pr k n h z ∈ V2 ∧ G (pr k n h z) ∈ e.source ∧ G (pr k n h z) ∈ S := by
    intro z hz
    rw [hV3def] at hz
    exact hz
  have hV3mem : ∀ z, pr k n h z ∈ V2 → G (pr k n h z) ∈ e.source → G (pr k n h z) ∈ S →
      z ∈ V3 := by
    intro z h1 h2 h3
    rw [hV3def]
    exact ⟨h1, h2, h3⟩
  refine ⟨(e.source ∩ e ⁻¹' V3) ∩ S, (e.target ∩ e.symm ⁻¹' S) ∩ V3,
    (e.isOpen_inter_preimage hV3).inter hS, (e.isOpen_inter_preimage_symm hS).inter hV3,
    ?_, Θ, e.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨hpe, ?_⟩, hpS⟩
    show e p ∈ V3
    rw [he, hΘM p hp hpS0, hFp]
    apply hV3mem
    · rw [pr_inc]; exact hqV2
    · rw [pr_inc, hGq]; exact hpe
    · rw [pr_inc, hGq]; exact hpS
  · exact hΘsm.mono fun x hx => (hSsub x hx.2).1
  · intro z hz
    obtain ⟨⟨hzt, hzS⟩, -⟩ := hz
    obtain ⟨hx0, L, hL⟩ := hSsub _ hzS
    have hd : HasFDerivAt e (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (e.symm z) := by
      rw [he, hL]
      exact ((hΘat _ hx0).differentiableAt (by simp)).hasFDerivAt
    have hc : ContDiffAt ℝ ∞ e (e.symm z) := by
      rw [he]
      exact hΘat _ hx0
    exact (e.contDiffAt_symm hzt hd hc).contDiffWithinAt
  · intro x hx
    obtain ⟨⟨hxs, hxV3⟩, hxS⟩ := hx
    have hex : Θ x = e x := by rw [he]
    rw [hex]
    refine ⟨⟨e.map_source hxs, ?_⟩, hxV3⟩
    show e.symm (e x) ∈ S
    rw [e.left_inv hxs]
    exact hxS
  · intro z hz
    obtain ⟨⟨hzt, hzS⟩, hzV3⟩ := hz
    refine ⟨⟨e.map_target hzt, ?_⟩, hzS⟩
    show e (e.symm z) ∈ V3
    rw [e.right_inv hzt]
    exact hzV3
  · intro x hx
    have hex : Θ x = e x := by rw [he]
    rw [hex]
    exact e.left_inv hx.1.1
  · intro z hz
    have hex : Θ (e.symm z) = e (e.symm z) := by rw [he]
    rw [hex]
    exact e.right_inv hz.1.1
  · apply Subset.antisymm
    · rintro z ⟨x, ⟨hxM, ⟨hxs, hxV3⟩, hxS⟩, rfl⟩
      have hex : Θ x = e x := by rw [he]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [hex]; exact e.map_source hxs
      · show e.symm (Θ x) ∈ S
        rw [hex, e.left_inv hxs]
        exact hxS
      · rw [hex]; exact hxV3
      · rw [hΘM x hxM (hSsub x hxS).1]
        exact fun i hi => inc_zero_coord _ i hi
    · rintro z ⟨⟨⟨hzt, hzS⟩, hzV3⟩, hzZ⟩
      obtain ⟨hy2, hGs, hGS⟩ := hV3sub z hzV3
      have hz' : Θ (G (pr k n h z)) = z := by
        rw [hΘG _ hy2]
        exact inc_pr h z hzZ
      have hez : e (G (pr k n h z)) = z := by rw [he]; exact hz'
      refine ⟨G (pr k n h z), ⟨(hGM _ hy2).1, ⟨hGs, ?_⟩, hGS⟩, hz'⟩
      show e (G (pr k n h z)) ∈ V3
      rw [hez]
      exact hzV3

end OMA.P_mo_347589

theorem OMA.solution : type_of% @OMA.S_mo_347589.main := by
  intro n k h M
  exact ⟨OMA.P_mo_347589.milnor_to_spivak h M, OMA.P_mo_347589.spivak_to_milnor h M⟩
