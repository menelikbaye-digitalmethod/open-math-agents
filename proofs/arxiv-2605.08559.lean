import OMAStatements.S_arxiv_2605_08559
import Mathlib

-- Problem: finite-sample reconstruction of convex Lipschitz functionals on a compact convex
-- subset of a separable Hilbert space, preserving convexity and the Lipschitz constant
-- (arXiv 2605.08559, main theorem of the abstract).
-- Upstream: statements/arxiv-2605.08559.lean (declaration OMA.S_arxiv_2605_08559.main)
-- Credit: @marcusbuffett
-- Proof: take a finite δ-net S of C with 2Lδ ≤ ε and the inf-convolution
--   R ρ x = inf over w in the standard simplex on S of Σ w_s ρ(s) + L ‖x - Σ w_s s‖.
-- It only reads ρ on S. The objective is jointly convex in (x, w) and L-Lipschitz in x, so
-- R ρ is convex and L-Lipschitz on H. On C, Jensen and the Lipschitz bound give R ρ ≥ ρ, and
-- the vertex at a net point within δ of x gives R ρ x ≤ ρ x + 2Lδ ≤ ρ x + ε.

namespace OMA.P260508559

open Set Metric

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The objective of the inf-convolution: a convex combination of the samples plus `L` times
the distance to the matching convex combination of the sample points. -/
noncomputable def val (L : NNReal) (S : Finset H) (f : H → ℝ) (x : H) (w : S → ℝ) : ℝ :=
  ∑ i, w i * f i + (L : ℝ) * ‖x - ∑ i, w i • (i : H)‖

/-- The reconstruction: infimum of the objective over the standard simplex on `S`. -/
noncomputable def recon (L : NNReal) (S : Finset H) (f : H → ℝ) (x : H) : ℝ :=
  ⨅ w : stdSimplex ℝ S, val L S f x w.1

lemma val_lb (L : NNReal) (S : Finset H) (f : H → ℝ) (x : H) (w : stdSimplex ℝ S) :
    -(∑ j : S, |f j|) ≤ val L S f x w.1 := by
  have h1 : ∀ i : S, w.1 i * (-(∑ j : S, |f j|)) ≤ w.1 i * f i := by
    intro i
    apply mul_le_mul_of_nonneg_left _ (w.2.1 i)
    have : |f i| ≤ ∑ j : S, |f j| :=
      Finset.single_le_sum (f := fun j : S => |f j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
    linarith [neg_abs_le (f i)]
  have h2 : ∑ i : S, w.1 i * (-(∑ j : S, |f j|)) = -(∑ j : S, |f j|) := by
    rw [← Finset.sum_mul, w.2.2, one_mul]
  have h3 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h1 i)
  have h4 : (0 : ℝ) ≤ (L : ℝ) * ‖x - ∑ i, w.1 i • (i : H)‖ :=
    mul_nonneg L.2 (norm_nonneg _)
  unfold val
  linarith

lemma bdd (L : NNReal) (S : Finset H) (f : H → ℝ) (x : H) :
    BddBelow (range fun w : stdSimplex ℝ S => val L S f x w.1) :=
  ⟨-(∑ j : S, |f j|), by rintro _ ⟨w, rfl⟩; exact val_lb L S f x w⟩

lemma recon_le (L : NNReal) (S : Finset H) (f : H → ℝ) (x : H) (w : stdSimplex ℝ S) :
    recon L S f x ≤ val L S f x w.1 :=
  ciInf_le (bdd L S f x) w

lemma val_lip (L : NNReal) (S : Finset H) (f : H → ℝ) (x y : H) (w : S → ℝ) :
    val L S f x w ≤ val L S f y w + L * dist x y := by
  unfold val
  have h : ‖x - ∑ i, w i • (i : H)‖ ≤ ‖y - ∑ i, w i • (i : H)‖ + dist x y := by
    rw [dist_eq_norm]
    calc ‖x - ∑ i, w i • (i : H)‖ = ‖(y - ∑ i, w i • (i : H)) + (x - y)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have := mul_le_mul_of_nonneg_left h L.coe_nonneg
  rw [mul_add] at this
  linarith

lemma val_comb (L : NNReal) (S : Finset H) (f : H → ℝ) (x y : H) (w₁ w₂ : S → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    val L S f (a • x + b • y) (a • w₁ + b • w₂) ≤ a * val L S f x w₁ + b * val L S f y w₂ := by
  unfold val
  have e1 : ∑ i, (a • w₁ + b • w₂) i * f i = a * ∑ i, w₁ i * f i + b * ∑ i, w₂ i * f i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have e2 : a • x + b • y - ∑ i, (a • w₁ + b • w₂) i • (i : H)
      = a • (x - ∑ i, w₁ i • (i : H)) + b • (y - ∑ i, w₂ i • (i : H)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, smul_sub]
    abel
  rw [e1, e2]
  have hn : ‖a • (x - ∑ i, w₁ i • (i : H)) + b • (y - ∑ i, w₂ i • (i : H))‖
      ≤ a * ‖x - ∑ i, w₁ i • (i : H)‖ + b * ‖y - ∑ i, w₂ i • (i : H)‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have := mul_le_mul_of_nonneg_left hn L.coe_nonneg
  nlinarith [this]

section nonempty

variable (L : NNReal) (S : Finset H) [Nonempty S]

instance : Nonempty (stdSimplex ℝ S) := by
  classical exact ⟨⟨Pi.single (Classical.arbitrary S) 1, single_mem_stdSimplex ℝ _⟩⟩

lemma le_recon (f : H → ℝ) (x : H) (c : ℝ) (h : ∀ w : stdSimplex ℝ S, c ≤ val L S f x w.1) :
    c ≤ recon L S f x :=
  le_ciInf h

lemma recon_lip (f : H → ℝ) : LipschitzWith L (recon L S f) := by
  refine LipschitzWith.of_le_add_mul L fun x y => ?_
  have : recon L S f x - L * dist x y ≤ recon L S f y := by
    refine le_recon L S f y _ fun w => ?_
    have h1 := recon_le L S f x w
    have h2 := val_lip L S f x y w.1
    linarith
  linarith

lemma recon_convex (f : H → ℝ) : ConvexOn ℝ univ (recon L S f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have key : ∀ w₁ w₂ : stdSimplex ℝ S,
      recon L S f (a • x + b • y) ≤ a * val L S f x w₁.1 + b * val L S f y w₂.1 := by
    intro w₁ w₂
    have hw : a • w₁.1 + b • w₂.1 ∈ stdSimplex ℝ S := convex_stdSimplex ℝ S w₁.2 w₂.2 ha hb hab
    exact (recon_le L S f _ ⟨_, hw⟩).trans (val_comb L S f x y w₁.1 w₂.1 ha hb)
  have step : ∀ w₂ : stdSimplex ℝ S,
      recon L S f (a • x + b • y) - b * val L S f y w₂.1 ≤ a * recon L S f x := by
    intro w₂
    have e : a * recon L S f x = ⨅ w : stdSimplex ℝ S, a * val L S f x w.1 :=
      Real.mul_iInf_of_nonneg ha _
    rw [e]
    exact le_ciInf fun w₁ => by linarith [key w₁ w₂]
  have step2 : recon L S f (a • x + b • y) - a * recon L S f x ≤ b * recon L S f y := by
    have e : b * recon L S f y = ⨅ w : stdSimplex ℝ S, b * val L S f y w.1 :=
      Real.mul_iInf_of_nonneg hb _
    rw [e]
    exact le_ciInf fun w₂ => by linarith [step w₂]
  linarith

end nonempty

theorem solve : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (C : Set H), IsCompact C → Convex ℝ C →
    ∀ (L : NNReal) (ε : ℝ), 0 < ε →
    ∃ S : Finset H, (S : Set H) ⊆ C ∧ ∃ R : (H → ℝ) → H → ℝ,
      (∀ f g : H → ℝ, (∀ s ∈ S, f s = g s) → R f = R g) ∧
      ∀ ρ : H → ℝ, ConvexOn ℝ C ρ → LipschitzOnWith L ρ C →
        ConvexOn ℝ Set.univ (R ρ) ∧ LipschitzWith L (R ρ) ∧
        ∀ x ∈ C, |R ρ x - ρ x| ≤ ε := by
  intro H _ _ _ _ C hCc hCv L ε hε
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · refine ⟨∅, by simp, fun _ _ => 0, fun _ _ _ => rfl, fun ρ _ _ => ⟨convexOn_const 0 convex_univ,
      LipschitzWith.const' 0, fun x hx => absurd hx (Set.notMem_empty x)⟩⟩
  set δ : ℝ := ε / (2 * ((L : ℝ) + 1)) with hδ
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hδ0 : 0 < δ := div_pos hε (by positivity)
  have hLδ : 2 * ((L : ℝ) * δ) ≤ ε := by
    have hδe : δ * (2 * ((L : ℝ) + 1)) = ε := by
      rw [hδ]; field_simp
    nlinarith
  obtain ⟨t, htC, htf, hcov⟩ := finite_cover_balls_of_compact hCc hδ0
  set S : Finset H := htf.toFinset
  have hSC : (S : Set H) ⊆ C := by intro s hs; exact htC (htf.mem_toFinset.mp hs)
  have hnet : ∀ x ∈ C, ∃ s ∈ S, dist x s < δ := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact ⟨s, htf.mem_toFinset.mpr hs, hxs⟩
  obtain ⟨s₀, hs₀, -⟩ := hnet c hc
  have : Nonempty S := ⟨⟨s₀, hs₀⟩⟩
  refine ⟨S, hSC, recon L S, ?_, ?_⟩
  · intro f g hfg
    funext x
    unfold recon val
    congr 1
    funext w
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hfg i i.2]
  intro ρ hρc hρl
  refine ⟨recon_convex L S ρ, recon_lip L S ρ, fun x hx => ?_⟩
  have hlipx : ∀ y ∈ C, ρ x ≤ ρ y + L * dist x y := by
    intro y hy
    have := hρl.dist_le_mul x hx y hy
    rw [Real.dist_eq] at this
    linarith [le_abs_self (ρ x - ρ y)]
  -- lower bound: Jensen and the Lipschitz bound
  have hlow : ρ x ≤ recon L S ρ x := by
    refine le_recon L S ρ x _ fun w => ?_
    have hy : ∑ i, w.1 i • (i : H) ∈ C :=
      hCv.sum_mem (fun i _ => w.2.1 i) w.2.2 (fun i _ => hSC i.2)
    have hj : ρ (∑ i, w.1 i • (i : H)) ≤ ∑ i, w.1 i • ρ i :=
      hρc.map_sum_le (fun i _ => w.2.1 i) w.2.2 (fun i _ => hSC i.2)
    simp only [smul_eq_mul] at hj
    have hl := hlipx _ hy
    rw [dist_eq_norm] at hl
    unfold val
    linarith
  -- upper bound: the vertex at a nearby sample point
  obtain ⟨s, hs, hxs⟩ := hnet x hx
  have hup : recon L S ρ x ≤ ρ x + ε := by
    have h1 : recon L S ρ x ≤ val L S ρ x (Pi.single ⟨s, hs⟩ 1) :=
      recon_le L S ρ x ⟨_, single_mem_stdSimplex ℝ _⟩
    have hv : val L S ρ x (Pi.single ⟨s, hs⟩ 1) = ρ s + L * ‖x - s‖ := by
      unfold val
      simp [Pi.single_apply]
    rw [hv] at h1
    have h2 : ρ s ≤ ρ x + L * dist s x := by
      have := hρl.dist_le_mul s (hSC hs) x hx
      rw [Real.dist_eq] at this
      linarith [le_abs_self (ρ s - ρ x)]
    rw [← dist_eq_norm, dist_comm] at h1
    have h3 : (L : ℝ) * dist s x ≤ L * δ := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_left hxs.le hL0
    linarith
  rw [abs_le]
  constructor <;> linarith

end OMA.P260508559

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_08559.main := by
  exact OMA.P260508559.solve
