import OMAStatements.S_mo_410461

open MeasureTheory Filter Set
open scoped Manifold ContDiff Topology

namespace OMA.S_mo_410461

private theorem word_append {G X : Type*} [Mul G] (c : X → ℝ → G) (v w : List X) (f : G → ℂ) :
    wordDeriv c (v ++ w) f = wordDeriv c v (wordDeriv c w f) := by
  induction v with
  | nil => rfl
  | cons x v ih => simp only [List.cons_append, wordDeriv, ih]

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] [ChartedSpace H G]

/-- Differentiate a smooth scalar family in its real parameter. -/
private theorem smooth_param [IsManifold I ∞ G] (F : G → ℝ → ℂ) (a : G → ℝ)
    (hF : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ (Function.uncurry F))
    (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => deriv (F g) (a g)) := by
  intro p
  have hd := (hF (p, a p)).mfderiv F a (ha p) (m := ∞) (by simp)
  simp only [inTangentCoordinates_model_space, mfderiv_eq_fderiv] at hd
  exact hd.clm_apply (f := fun _ => (1 : ℝ)) contMDiffAt_const

private theorem smooth_complex_mul {k f : G → ℂ}
    (hk : ContMDiff I 𝓘(ℝ, ℂ) ∞ k) (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => k g * f g) :=
  (contMDiff_iff_contDiff.mpr (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ))).comp (hk.prodMk_space hf)

variable [Group G]

private theorem trace_smooth {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (hρ : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => ρ g i j))
    (B : Matrix (Fin n) (Fin n) ℂ) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => (B * ρ g).trace) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact contMDiff_finsetSum fun i _ =>
    contMDiff_finsetSum fun j _ => smooth_complex_mul contMDiff_const (hρ j i)

private theorem trace_derivative {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (hρ : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => ρ g i j)) {c : ℝ → G}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (B : Matrix (Fin n) (Fin n) ℂ) (g : G) :
    displacementDeriv c (fun h => (B * ρ h).trace) g =
      (B * generator ρ c * ρ g).trace := by
  have hd (i j : Fin n) : HasDerivAt (fun t => ρ (c t) i j) (generator ρ c i j) 0 :=
    ((contMDiff_iff_contDiff.mp ((hρ i j).comp hc)).differentiable (by simp) 0).hasDerivAt
  apply HasDerivAt.deriv
  simp only [map_mul, ← mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  apply HasDerivAt.mul_const
  apply HasDerivAt.fun_sum
  intro k _
  exact (hd k j).const_mul _

variable [LieGroup I ∞ G]

private theorem smooth_displacement {c : ℝ → G} {f : G → ℂ}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (displacementDeriv c f) := by
  apply smooth_param (fun g t => f (c t * g)) (fun _ => 0) _ contMDiff_const
  exact hf.comp ((hc.comp contMDiff_snd).mul contMDiff_fst)

private theorem orbit_hasDerivAt {c : ℝ → G} {f : G → ℂ}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (g : G) (t : ℝ) :
    HasDerivAt (fun u => f (c u * g)) (deriv (fun u => f (c u * g)) t) t := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun u => f (c u * g)) :=
    hf.comp (hc.mul contMDiff_const)
  exact ((contMDiff_iff_contDiff.mp h).differentiable (by simp) t).hasDerivAt

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Haar invariance makes the integral of an invariant directional derivative vanish. -/
private theorem integral_displacement (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {c : ℝ → G} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    {f : G → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) :
    (∫ g, displacementDeriv c f g ∂μ) = 0 := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let F (t : ℝ) (g : G) := f (c t * g)
  let F' (t : ℝ) (g : G) := deriv (fun u => F u g) t
  have hs : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ (fun p : G × ℝ => F' p.2 p.1) := by
    apply smooth_param (fun (p : G × ℝ) t => f (c t * p.1)) Prod.snd _ contMDiff_snd
    exact hf.comp ((hc.comp contMDiff_snd).mul (contMDiff_fst.comp contMDiff_fst))
  have hslice (t : ℝ) : Continuous (F t) :=
    hf.continuous.comp (continuous_const.mul continuous_id)
  have hslice' : Continuous (F' 0) :=
    hs.continuous.comp (continuous_id.prodMk continuous_const)
  have hcompact := isCompact_univ (X := G) |>.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hs.continuous.continuousOn
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (bound := fun _ => C)
    (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (.of_forall fun t => (hslice t).aestronglyMeasurable)
    ((hslice 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hslice'.aestronglyMeasurable
    (.of_forall fun g t ht => hC (g, t) ⟨mem_univ _, ht⟩)
    (integrable_const C)
    (.of_forall fun g t _ => orbit_hasDerivAt hc hf g t)).2
  have heq : (fun t => ∫ g, F t g ∂μ) = fun _ => ∫ g, f g ∂μ :=
    funext fun t => integral_mul_left_eq_self f (c t)
  rw [heq] at hder
  exact hder.unique (hasDerivAt_const _ _)

private theorem integral_by_parts (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {c : ℝ → G} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hc0 : c 0 = 1)
    {k f : G → ℂ} (hk : ContMDiff I 𝓘(ℝ, ℂ) ∞ k) (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) :
    (∫ g, displacementDeriv c k g * f g ∂μ) = -(∫ g, k g * displacementDeriv c f g ∂μ) := by
  have h := integral_displacement μ hc (smooth_complex_mul hk hf)
  have heq (g : G) : displacementDeriv c (fun y => k y * f y) g =
      displacementDeriv c k g * f g + k g * displacementDeriv c f g := by
    have hp := ((orbit_hasDerivAt hc hk g 0).fun_mul (orbit_hasDerivAt hc hf g 0)).deriv
    simpa only [displacementDeriv, Pi.mul_apply, hc0, one_mul] using hp
  simp_rw [heq] at h
  rw [integral_add] at h
  · exact eq_neg_of_add_eq_zero_left h
  · exact ((smooth_displacement hc hk).continuous.mul hf.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (hk.continuous.mul (smooth_displacement hc hf).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end OMA.S_mo_410461

open OMA.S_mo_410461

theorem OMA.solution : type_of% @OMA.S_mo_410461.main := by
  intro E H G X L _ _ _ I _ _ _ _ _ _ _ _ μ _ _ c hc0 hc dim ρ hρ hPW w
  induction w with
  | nil =>
    exact ⟨by simp [wordDeriv], by simpa [wordDeriv] using hPW⟩
  | cons x w ih =>
    let B (l : L) := (w.reverse.map (fun y => generator (ρ l) (c y))).prod
    have hk (l : L) : wordDeriv c w (fun g => (ρ l g).trace) = fun g => (B l * ρ l g).trace :=
      funext (ih.1 l)
    constructor
    · intro l g
      simp only [wordDeriv, hk l, List.reverse_cons, List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton]
      exact trace_derivative (ρ l) (hρ l) (hc x) (B l) g
    · intro f hf
      have h := (ih.2 (displacementDeriv (c x) f) (smooth_displacement (hc x) hf)).neg
      have hterm (l : L) :
          (∫ g, (B l * generator (ρ l) (c x) * ρ l g).trace * f g ∂μ) =
          -(∫ g, (B l * ρ l g).trace * displacementDeriv (c x) f g ∂μ) := by
        simpa only [trace_derivative (ρ l) (hρ l) (hc x)] using
          integral_by_parts μ (hc x) (hc0 x) (trace_smooth (ρ l) (hρ l) (B l)) hf
      simp only [B] at hterm
      simpa only [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, List.length_cons, word_append, wordDeriv, pow_succ, mul_neg_one,
        neg_mul, hterm, mul_neg, mul_one, Pi.neg_apply] using h
