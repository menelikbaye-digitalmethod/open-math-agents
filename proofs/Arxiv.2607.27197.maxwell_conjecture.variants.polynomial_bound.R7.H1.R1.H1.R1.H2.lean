import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H1_R1
import Mathlib

/-! Finite Morse samples persist under joint changes of charges and sites.
The implicit-function and finite-sample arguments adapt the checked R3.H1
proof. Here the equation is the spatial differential of the potential. -/

namespace OMA.MaxwellLevelPersistence

open Arxiv.«2607.27197» Filter InnerProductSpace
open scoped Topology Gradient BigOperators

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Dual := E →L[ℝ] ℝ
abbrev Params (n : ℕ) := (Fin n → ℝ) × (Fin n → E)

lemma grad_zero {V : E → ℝ} {x} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

lemma hessian_iff (V : E → ℝ) (x : E) :
    HasNondegenerateHessianAt V x ↔ (fderiv ℝ (fderiv ℝ V) x).IsInvertible := by
  let L := fderiv ℝ (fderiv ℝ V) x
  change (∀ v : E, v ≠ 0 → ∃ w, iteratedFDeriv ℝ 2 V x ![v,w] ≠ 0) ↔ L.IsInvertible
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∀ v : E, v ≠ 0 → ∃ w, L v w ≠ 0) ↔ L.IsInvertible
  constructor
  · intro h
    have hk : L.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hn
      obtain ⟨w, hw⟩ := h v hn
      change L v = 0 at hv
      exact hw (by rw [hv]; rfl)
    have hdim : Module.finrank ℝ E = Module.finrank ℝ Dual :=
      (toDual ℝ E).toLinearEquiv.finrank_eq
    have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (LinearMap.ker_eq_bot.mp hk))
    exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, rfl⟩
  · rintro ⟨A,hA⟩ v hv
    by_contra! h
    apply hv
    apply A.injective
    rw [map_zero]
    change (A : E →L[ℝ] Dual) v = 0
    rw [hA]
    ext w
    exact h w

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private lemma spatialDeriv {F : P × E → Dual} {p : P × E} (h : DifferentiableAt ℝ F p) :
    fderiv ℝ (fun x => F (p.1, x)) p.2 = (fderiv ℝ F p).comp (.inr ℝ P E) := by
  rcases p with ⟨t, x⟩
  exact (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv

variable [CompleteSpace P]

/-- The implicit branch preserves both the field equation and spatial invertibility. -/
theorem fieldBranch {F : P × E → Dual} {p₀ : P} {x : E}
    (hs : ContDiffAt ℝ 1 F (p₀,x)) (hzero : F (p₀,x) = 0)
    (hinv : (fderiv ℝ (fun y => F (p₀,y)) x).IsInvertible) :
    ∃ g : P → E, Tendsto g (𝓝 p₀) (𝓝 x) ∧
      ∀ᶠ t in 𝓝 p₀, F (t, g t) = 0 ∧ (fderiv ℝ (fun y => F (t,y)) (g t)).IsInvertible := by
  let p : P × E := (p₀,x)
  change (fderiv ℝ (fun y => F (p.1, y)) p.2).IsInvertible at hinv
  rw [spatialDeriv (hs.differentiableAt one_ne_zero)] at hinv
  let g := hs.implicitFunction one_ne_zero hinv
  have hg : Tendsto g (𝓝 p₀) (𝓝 x) :=
    (hs.hasStrictFDerivAt one_ne_zero).tendsto_implicitFunctionOfProdDomain hinv
  refine ⟨g, hg, ?_⟩
  have hc : ContinuousAt (fun q : P × E =>
      (fderiv ℝ F q).comp (.inr ℝ P E)) p := by
    have hf := (hs.fderiv_right (m := 0) (by simp)).continuousAt
    exact hf.clm_comp continuousAt_const
  have hopen : IsOpen {L : E →L[ℝ] Dual | L.IsInvertible} := ContinuousLinearEquiv.isOpen
  have hinv' := hc.tendsto (hopen.mem_nhds hinv)
  have hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q :=
    (hs.eventually (by norm_num)).mono fun q hq => hq.differentiableAt one_ne_zero
  have hp : Tendsto (fun t => (t,g t)) (𝓝 p₀) (𝓝 p) := tendsto_id.prodMk_nhds hg
  filter_upwards [hs.eventually_apply_implicitFunction one_ne_zero hinv, hp hinv', hp hd]
    with t he hi hed
  exact ⟨he.trans hzero, spatialDeriv hed ▸ hi⟩

private theorem pointBranch {n : ℕ} (p : Params n) {x : E}
    (hx : x ∈ nondegenerateEquilibria p.1 p.2) :
    ∃ g : Params n → E, Tendsto g (𝓝 p) (𝓝 x) ∧
      ∀ᶠ z in 𝓝 p, g z ∈ nondegenerateEquilibria z.1 z.2 := by
  let F := fun z : Params n × E => fderiv ℝ (potential z.1.1 z.1.2) z.2
  have haway : ∀ j, x ≠ p.2 j := fun j h => hx.1.1 ⟨j, h.symm⟩
  have hs : ContDiffAt ℝ 1 F (p,x) := by
    apply ContDiffAt.fderiv (g := fun z : Params n × E => z.2) (n := 2)
    · change ContDiffAt ℝ 2 (fun z : (Params n × E) × E =>
        ∑ j, z.1.1.1 j / dist z.2 (z.1.1.2 j)) ((p,x),x)
      apply ContDiffAt.sum
      intro j _
      simp only [dist_eq_norm]
      apply ContDiffAt.div
      · fun_prop
      · apply ContDiffAt.norm (𝕜 := ℝ)
        · fun_prop
        · exact sub_ne_zero.mpr (haway j)
      · exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (haway j))
    · exact contDiffAt_snd
    · norm_num
  have hz : F (p,x) = 0 := grad_zero.mp hx.1.2
  obtain ⟨g, hg, he⟩ := fieldBranch hs hz ((hessian_iff _ _).mp hx.2)
  refine ⟨g, hg, ?_⟩
  have hav : ∀ᶠ z in 𝓝 p, ∀ j, g z ≠ z.2 j := by
    apply eventually_all.mpr
    intro j
    have hv : Continuous (fun z : Params n => z.2 j) :=
      (continuous_apply j).comp continuous_snd
    exact (hg.prodMk_nhds hv.continuousAt) (isClosed_diagonal.isOpen_compl.mem_nhds (haway j))
  filter_upwards [he, hav] with z he hz
  exact ⟨⟨fun ⟨j, hj⟩ => hz j hj.symm, grad_zero.mpr he.1⟩, (hessian_iff _ _).mpr he.2⟩

theorem sampleEventually {n : ℕ} (p : Params n) (S : Set E) (hS : S.Finite)
    (hs : S ⊆ nondegenerateEquilibria p.1 p.2) :
    ∀ᶠ z in 𝓝 p, Nonempty (S ↪ nondegenerateEquilibria z.1 z.2) := by
  classical
  let := hS.fintype
  choose g hg hm using fun i : S => pointBranch p (hs i.2)
  have hinj : ∀ᶠ z in 𝓝 p, Function.Injective (fun i : S => g i z) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    · have hn : (i.val,j.val) ∈ (Set.diagonal E)ᶜ := fun he => hij (Subtype.ext he)
      filter_upwards [(hg i).prodMk_nhds (hg j) (isClosed_diagonal.isOpen_compl.mem_nhds hn)]
        with z hz
      exact fun he => (hz he).elim
  filter_upwards [hinj, eventually_all.mpr hm] with z hinj hmem
  exact ⟨⟨fun i => ⟨g i z, hmem i⟩, fun _ _ h => hinj (congrArg Subtype.val h)⟩⟩

end OMA.MaxwellLevelPersistence

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H1_R1.H2 := by
  intro n p S hS hs
  exact OMA.MaxwellLevelPersistence.sampleEventually p S hS hs
