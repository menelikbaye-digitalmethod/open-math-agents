import OMAStatements.S_mo_278333
/- References:
MrUser and Christian Remling, Interchanging direct sum and direct integral, 2017, https://mathoverflow.net/questions/278333
-/
namespace MO278333
open MeasureTheory Filter
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
variable (H : ℕ → Type) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

noncomputable def coord (i : ℕ) := (lp.evalCLM ℂ H 2 i).compLpL 2 (μ := μ)

lemma coord_ae (s : Lp (lp H 2) 2 μ) (i : ℕ) :
    ∀ᵐ w ∂μ, (coord μ H i s) w = s w i :=
  (lp.evalCLM ℂ H 2 i).coeFn_compLpL s

lemma sqsum {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] (s : lp E 2) :
    HasSum (fun i => ‖s i‖ ^ 2) (‖s‖ ^ 2) := by
  simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) s

lemma norm_int {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Lp E 2 μ) : ‖s‖^2 = ∫ w, ‖s w‖^2 ∂μ := by
  have h := L2.inner_def (𝕜 := ℂ) s s
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

lemma coord_sum (s : Lp (lp H 2) 2 μ) :
    HasSum (fun i => ‖coord μ H i s‖ ^ 2) (‖s‖ ^ 2) := by
  let F := fun (i : ℕ) (w : Ω) => ‖s w i‖ ^ 2
  have hm (i : ℕ) : AEStronglyMeasurable (F i) μ :=
    (((lp.evalCLM ℂ H 2 i).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable s)).norm.pow 2)
  have hF (w : Ω) : HasSum (fun i => F i w) (‖s w‖ ^ 2) := sqsum (s w)
  have hi : Integrable (fun w => ∑' i, F i w) μ := by
    exact ((Lp.memLp s).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).congr (ae_of_all _ fun w => (hF w).tsum_eq.symm)
  have hs := hasSum_integral_of_dominated_convergence (F := F) (bound := F)
    hm (fun i => ae_of_all _ fun w => by simp [F])
    (ae_of_all _ fun w => (hF w).summable) hi (ae_of_all _ hF)
  rw [norm_int μ s]
  apply hs.congr_fun
  intro i
  rw [norm_int]
  exact integral_congr_ae ((coord_ae μ H s i).mono fun w h => by simp [F, h])

noncomputable def forward : Lp (lp H 2) 2 μ →ₗᵢ[ℂ] lp (fun i => Lp (H i) 2 μ) 2 where
  toFun s := ⟨fun i => coord μ H i s, (memℓp_gen_iff (by norm_num)).2
    (by simpa using (coord_sum μ H s).summable)⟩
  map_add' x y := lp.ext (funext (fun i => (coord μ H i).map_add x y))
  map_smul' c x := lp.ext (funext (fun i => (coord μ H i).map_smul c x))
  norm_map' s := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (sqsum _).unique (coord_sum μ H s)

variable [∀ i, CompleteSpace (H i)]

lemma forward_onto : Function.Surjective (forward μ H) := by
  classical
  let T := forward μ H
  let R := T.toLinearMap.range
  have hc : IsClosed (R : Set (lp (fun i => Lp (H i) 2 μ) 2)) := T.isometry.isClosedEmbedding.isClosed_range
  have single_mem (i : ℕ) (u : Lp (H i) 2 μ) : lp.single 2 i u ∈ R := by
    let L := lp.singleContinuousLinearMap ℂ H 2 i
    refine ⟨L.compLpL 2 μ u, lp.ext (funext fun j => ?_)⟩
    change coord μ H j (L.compLpL 2 μ u) = _
    by_cases h : i = j
    · subst j
      rw [lp.single_apply, Pi.single_eq_same]
      apply Lp.ext
      filter_upwards [coord_ae μ H (L.compLpL 2 μ u) i, L.coeFn_compLpL u] with w h₁ h₂
      simp [h₁, h₂, L, lp.single_apply]
    · rw [lp.single_apply, Pi.single_eq_of_ne (Ne.symm h)]
      apply Lp.ext
      filter_upwards [coord_ae μ H (L.compLpL 2 μ u) j, L.coeFn_compLpL u,
        Lp.coeFn_zero (H j) 2 μ] with w h₁ h₂ h₃
      change _ = (0 : Lp (H j) 2 μ) w
      rw [h₁, h₂, h₃]
      exact Pi.single_eq_of_ne (Ne.symm h) _
  intro y
  exact hc.mem_of_tendsto (lp.hasSum_single (by norm_num) y)
    (Eventually.of_forall fun s => R.sum_mem fun i _ => single_mem i (y i))
end MO278333

namespace MO278333
open MeasureTheory Filter OMA.S_mo_278333
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)

lemma closed_sections {E : Type} [NormedAddCommGroup E] (A : Ω → Set E)
    (hA : ∀ w, IsClosed (A w)) :
    IsClosed {s : Lp E 2 μ | ∀ᵐ w ∂μ, s w ∈ A w} := by
  apply IsSeqClosed.isClosed
  intro u s hu hlim
  obtain ⟨r, _, hr⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have h : ∀ᵐ w ∂μ, ∀ n, u (r n) w ∈ A w := ae_all_iff.2 fun n => hu (r n)
  filter_upwards [h, hr] with w hw hconv
  exact (hA w).mem_of_tendsto hconv (Eventually.of_forall hw)

lemma complete_direct (d : Ω → ℕ∞) : CompleteSpace (directIntegralSubmodule μ d) := by
  refine @IsClosed.completeSpace_coe _ _ _ _ ?_
  apply closed_sections μ (fun w => {v : SeqL2 | ∀ k : ℕ, d w ≤ k → v k = 0})
  intro w
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun k => isClosed_iInter fun _ =>
    isClosed_eq (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 k).continuous continuous_const

lemma complete_sum (d : ℕ → Ω → ℕ∞) : CompleteSpace (sumDirectIntegralSubmodule μ d) := by
  refine @IsClosed.completeSpace_coe _ _ _ _ ?_
  apply closed_sections μ (fun w => {v : lp (fun _ : ℕ => SeqL2) 2 |
    ∀ i k : ℕ, d i w ≤ k → (v i) k = 0})
  intro w
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun k => isClosed_iInter fun _ =>
    isClosed_eq ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 k).continuous.comp
      (lp.evalCLM ℂ (fun _ : ℕ => SeqL2) 2 i).continuous) continuous_const
end MO278333

namespace MO278333
open MeasureTheory OMA.S_mo_278333
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (d : ℕ → Ω → ℕ∞)
variable (T : Lp (lp (fun _ : ℕ => SeqL2) 2) 2 μ ≃ₗᵢ[ℂ] lp (fun _ : ℕ => Lp SeqL2 2 μ) 2)
variable (hT : ∀ s i, ∀ᵐ w ∂μ, (T s i) w = s w i)

lemma support_iff (hT : ∀ s i, ∀ᵐ w ∂μ, (T s i) w = s w i) (s : Lp (lp (fun _ : ℕ => SeqL2) 2) 2 μ) :
    s ∈ sumDirectIntegralSubmodule μ d ↔ ∀ i, T s i ∈ directIntegralSubmodule μ (d i) := by
  constructor
  · intro hs i
    change ∀ᵐ w ∂μ, ∀ i k : ℕ, d i w ≤ k → s w i k = 0 at hs
    filter_upwards [hs, hT s i] with w hw he
    rw [he]
    exact hw i
  · intro hs
    have ha := ae_all_iff.2 (fun i => (show ∀ᵐ w ∂μ, ∀ k : ℕ, d i w ≤ k → T s i w k = 0 from hs i))
    filter_upwards [ha, ae_all_iff.2 (hT s)] with w hw he i
    simpa only [he i] using hw i

noncomputable def restrictMap : sumDirectIntegralSubmodule μ d →ₗᵢ[ℂ]
    lp (fun i => directIntegralSubmodule μ (d i)) 2 where
  toFun s := ⟨fun i => ⟨T s.val i, (support_iff μ d T hT s.val).1 s.property i⟩,
    (memℓp_gen_iff (by norm_num)).2 ((memℓp_gen_iff (f := (T s.val : (i : ℕ) → Lp SeqL2 2 μ)) (by norm_num)).1 (lp.memℓp (T s.val)))⟩
  map_add' x y := by
    apply lp.ext
    funext i
    apply Subtype.ext
    exact congrArg (fun a : lp (fun _ : ℕ => Lp SeqL2 2 μ) 2 => a i) (T.map_add x.val y.val)
  map_smul' c x := by
    apply lp.ext
    funext i
    apply Subtype.ext
    exact congrArg (fun a : lp (fun _ : ℕ => Lp SeqL2 2 μ) 2 => a i) (T.map_smul c x.val)
  norm_map' x := by
    refine Eq.trans ?_ (T.norm_map x.val)
    exact le_antisymm (lp.norm_mono (by norm_num) fun _ => le_rfl)
        (lp.norm_mono (by norm_num) fun _ => le_rfl)

lemma restrict_onto : Function.Surjective (restrictMap μ d T hT) := by
  intro y
  let z : lp (fun _ : ℕ => Lp SeqL2 2 μ) 2 :=
    ⟨fun i => (y i).val, (memℓp_gen_iff (by norm_num)).2
      ((memℓp_gen_iff (f := (y : (i : ℕ) → directIntegralSubmodule μ (d i))) (by norm_num)).1 (lp.memℓp y))⟩
  obtain ⟨s, hs⟩ := T.surjective z
  have hm : s ∈ sumDirectIntegralSubmodule μ d :=
    (support_iff μ d T hT s).2 (by rw [hs]; exact fun i => (y i).property)
  refine ⟨⟨s, hm⟩, lp.ext (funext fun i => Subtype.ext ?_)⟩
  exact congrArg (fun a : lp (fun _ : ℕ => Lp SeqL2 2 μ) 2 => a i) hs
end MO278333

open MeasureTheory OMA.S_mo_278333 MO278333

theorem OMA.solution : type_of% @OMA.S_mo_278333.main := by
  constructor
  · intro Ω _ μ _ H _ _ _
    exact ⟨LinearIsometryEquiv.ofSurjective (forward μ H) (forward_onto μ H), coord_ae μ H⟩
  · intro Ω _ μ _ d _
    let H := fun _ : ℕ => SeqL2
    let T := LinearIsometryEquiv.ofSurjective (forward μ H) (forward_onto μ H)
    have hT : ∀ s i, ∀ᵐ w ∂μ, (T s i) w = s w i := coord_ae μ H
    exact ⟨complete_sum μ d, (fun i => complete_direct μ (d i)),
      LinearIsometryEquiv.ofSurjective (restrictMap μ d T hT) (restrict_onto μ d T hT),
      fun s i => hT s.val i⟩
