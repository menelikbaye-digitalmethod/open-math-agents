import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H1_R1_H1_R1
import Mathlib

/-! A Morse critical value separates locally from every other Morse critical value. -/

namespace OMA.MaxwellValueCharts

open Arxiv.«2607.27197» Filter InnerProductSpace MeasureTheory
open scoped Topology Gradient RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)

abbrev Dual := E →L[ℝ] ℝ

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
lemma dist_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x-a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x-a)

lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) (dCharge q a x) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  dsimp [dCharge]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp
noncomputable def coulomb (v : E) : E := (‖v‖ ^ 3)⁻¹ • v
noncomputable def undo (w : E) : E := (Real.sqrt ‖w‖ ^ 3)⁻¹ • w

lemma norm_coulomb (v : E) : ‖coulomb v‖ = (‖v‖⁻¹)^2 := by
  by_cases h : v = 0
  · simp [h, coulomb]
  rw [coulomb, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp [norm_ne_zero_iff.mpr h]

lemma undo_coulomb (v : E) : undo (coulomb v) = v := by
  by_cases h : v = 0
  · simp [h, coulomb, undo]
  rw [undo, norm_coulomb, Real.sqrt_sq (by positivity), coulomb, smul_smul]
  simp [norm_ne_zero_iff.mpr h]


open scoped BigOperators

variable {n : ℕ} (r : ℝ) (q : Fin n → ℝ) (a : Fin n → E)

noncomputable abbrev V (b x : E) := potential (Fin.cons r q) (Fin.cons b a) x

lemma splitV (b x : E) : V r q a b x = r / dist b x + potential q a x := by
  simp [V, potential, Fin.sum_univ_succ, dist_comm b x]

lemma smoothV {b x : E} (ha : x ∉ Set.range (Fin.cons b a)) :
    ContDiffAt ℝ 2 (Function.uncurry (V r q a)) (b,x) := by
  have h : ∀ i, x ≠ (Fin.cons b a : Fin (n+1) → E) i := by
    intro i he
    exact ha ⟨i, he.symm⟩
  have he : Function.uncurry (V r q a) = fun z : E × E =>
      r / ‖z.1-z.2‖ + ∑ i, q i / ‖z.2-a i‖ := by
    funext z
    change V r q a z.1 z.2 = _
    rw [splitV]
    simp only [potential, dist_eq_norm]
  rw [he]
  apply ContDiffAt.add
  · apply ContDiffAt.div contDiffAt_const
    · apply ContDiffAt.norm (𝕜 := ℝ) (contDiffAt_fst.sub contDiffAt_snd)
      exact sub_ne_zero.mpr (h 0).symm
    · exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h 0).symm)
  · apply ContDiffAt.sum
    intro j _
    apply ContDiffAt.div contDiffAt_const
    · apply ContDiffAt.norm (𝕜 := ℝ) (contDiffAt_snd.sub contDiffAt_const)
      exact sub_ne_zero.mpr (h j.succ)
    · exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h j.succ))

lemma branch {b x : E} (hx : x ∈ nondegenerateEquilibria (Fin.cons r q) (Fin.cons b a)) :
    ∃ g : E → E, g b = x ∧ ContDiffAt ℝ 1 g b ∧
      ∀ᶠ z : E × E in 𝓝 (b,x), z.2 ∈ equilibria (Fin.cons r q) (Fin.cons z.1 a) →
        g z.1 = z.2 := by
  let F := fun z : E × E => fderiv ℝ (V r q a z.1) z.2
  have hs : ContDiffAt ℝ 1 F (b,x) := by
    apply ContDiffAt.fderiv (g := fun z : E × E => z.2) (n := 2)
    · change ContDiffAt ℝ 2 ((Function.uncurry (V r q a)) ∘ (fun z : (E × E) × E => (z.1.1,z.2))) ((b,x),x)
      exact (smoothV r q a hx.1.1).comp ((b,x),x)
        ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    · exact contDiffAt_snd
    · norm_num
  have hzero : F (b,x) = 0 := grad_zero.mp hx.1.2
  have hi := (hessian_iff _ _).mp hx.2
  have hPart : fderiv ℝ (fun y => F (b,y)) x =
      (fderiv ℝ F (b,x)).comp (.inr ℝ E E) :=
    ((hs.differentiableAt one_ne_zero).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) b x)).fderiv
  change (fderiv ℝ (fun y => F (b,y)) x).IsInvertible at hi
  rw [hPart] at hi
  refine ⟨hs.implicitFunction one_ne_zero hi, hs.implicitFunction_apply_self ..,
    hs.contDiffAt_implicitFunction one_ne_zero hi, ?_⟩
  filter_upwards [hs.eventually_apply_eq_iff_implicitFunction one_ne_zero hi] with z hz h
  exact hz.mp ((grad_zero.mp h.2).trans hzero.symm)

lemma envelope {b x : E} (hx : x ∈ equilibria (Fin.cons r q) (Fin.cons b a))
    {g : E → E} (hg : ContDiffAt ℝ 1 g b) (he : g b = x) :
    HasFDerivAt (fun c => V r q a c (g c)) (dCharge r x b) b := by
  let U := Function.uncurry (V r q a)
  let L := fderiv ℝ U (b,x)
  have hU : HasFDerivAt U L (b,x) := ((smoothV r q a hx.1).differentiableAt (by norm_num)).hasFDerivAt
  have hsp : L.comp (.inr ℝ E E) = 0 := by
    rw [← (hU.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) b x)).fderiv]
    exact grad_zero.mp hx.2
  have hbx : b ≠ x := fun h => hx.1 ⟨0,h⟩
  have hhead : L.comp (.inl ℝ E E) = dCharge r x b := by
    have hp := hU.comp b (hasFDerivAt_prodMk_left (𝕜 := ℝ) b x)
    change HasFDerivAt (fun c => V r q a c x) _ b at hp
    simp only [splitV] at hp
    exact hp.unique ((charge_derivative r x b hbx).add_const _)
  have hg' := (hg.differentiableAt one_ne_zero).hasFDerivAt
  have hcomp := (he ▸ hU : HasFDerivAt U L (b,g b)).comp b
    ((hasFDerivAt_id b).prodMk hg')
  apply HasFDerivAt.congr_fderiv hcomp
  rw [← hhead]
  symm
  ext v
  change L (v,0) = L (v, fderiv ℝ g b v)
  have hv : L (0, fderiv ℝ g b v) = 0 := congrArg (fun k : E →L[ℝ] ℝ => k (fderiv ℝ g b v)) hsp
  rw [show (v,fderiv ℝ g b v) = (v,0) + (0, fderiv ℝ g b v) by simp, map_add, hv, add_zero]

lemma sep {r : ℝ} (hr : r ≠ 0) {b x y : E} (hxy : x ≠ y) :
    dCharge r x b ≠ dCharge r y b := by
  intro h
  have hk (z : E) : dCharge r z b = (innerSL ℝ) ((-r) • coulomb (b-z)) := by
    simp [dCharge, coulomb, map_smul, smul_smul, dist_eq_norm, div_eq_mul_inv]
  rw [hk, hk] at h
  have hh := (toDual ℝ E).injective h
  have hC : coulomb (b-x) = coulomb (b-y) :=
    (smul_right_injective E (neg_ne_zero.mpr hr)) hh
  exact hxy (sub_right_injective ((Function.LeftInverse.injective undo_coulomb) hC))

end OMA.MaxwellValueCharts



/-
A countable-local-chart principle for separating values on regular fibers.
-/

open Set Filter
open scoped Topology

namespace MaxwellCriticalValueSeparation

/-- If every incidence point has an open chart whose projected bad part is
nowhere dense, the full projected bad set is meagre. -/
theorem projected_incidence_meagre
    {Z P : Type*} [TopologicalSpace Z] [SecondCountableTopology Z]
    [TopologicalSpace P] (π : Z → P) (I : Set Z)
    (hlocal : ∀ z ∈ I, ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧
      IsNowhereDense (π '' (I ∩ U))) :
    IsMeagre (π '' I) := by
  classical
  choose U hUopen hUin hUbad using fun z : I => hlocal z z.property
  have hcover : I ⊆ ⋃ z : I, U z := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hUin ⟨z, hz⟩⟩
  obtain ⟨J, hJcount, hJcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof I).elim_countable_subcover U hUopen hcover
  have hsmall : IsMeagre (⋃ j ∈ J, π '' (I ∩ U j)) :=
    isMeagre_biUnion hJcount (fun j _ => (hUbad j).isMeagre)
  apply hsmall.mono
  rintro p ⟨z, hz, rfl⟩
  obtain ⟨j, hj, hzU⟩ := Set.mem_iUnion₂.mp (hJcover hz)
  exact Set.mem_iUnion₂.mpr ⟨j, hj, ⟨z, ⟨hz, hzU⟩, rfl⟩⟩

/-- A nonzero derivative makes a local level set nowhere dense. -/
theorem local_zero_nowhereDense
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (b : E) (hf : ContDiffAt ℝ 1 f b)
    (hb : fderiv ℝ f b ≠ 0) :
    ∃ V : Set E, IsOpen V ∧ b ∈ V ∧ IsNowhereDense {x | x ∈ V ∧ f x = 0} := by
  have hsmooth : ∀ᶠ x in 𝓝 b, ContDiffAt ℝ 1 f x := hf.eventually (by simp)
  have hderiv : ∀ᶠ x in 𝓝 b, fderiv ℝ f x ≠ 0 :=
    (hf.continuousAt_fderiv (by simp)).eventually_ne hb
  obtain ⟨V, hVsub, hVopen, hbV⟩ := mem_nhds_iff.mp (hsmooth.and hderiv)
  refine ⟨V, hVopen, hbV, ?_⟩
  rw [isNowhereDense_iff_forall_notMem_nhds]
  intro x hx hclosure
  have hVx : V ∈ 𝓝 x := hVopen.mem_nhds hx.1
  have hzero : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hclosure, hVx] with y hy hyV
    have hyC : ContinuousAt f y := (hVsub hyV).1.continuousAt
    have himage : f '' {z | z ∈ V ∧ f z = 0} ⊆ ({0} : Set ℝ) := by
      rintro _ ⟨z, hz, rfl⟩
      simpa using hz.2
    have hmem : f y ∈ ({0} : Set ℝ) :=
      (closure_minimal himage isClosed_singleton) (mem_closure_image hyC hy)
    simpa using hmem
  have heq := hzero.fderiv_eq (𝕜 := ℝ)
  have hfx : fderiv ℝ f x = 0 := by simpa using heq
  exact (hVsub hx.1).2 hfx

/-- Local root branches with nowhere-dense coincidence sets imply generic
separation of all distinct points in every fiber. -/
theorem bad_pair_values_meagre
    {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [SecondCountableTopology P] [SecondCountableTopology X]
    (roots : P → X → Prop) (value : P → X → Y)
    (hlocal : ∀ p x y, roots p x → roots p y → x ≠ y → value p x = value p y →
      ∃ U : Set (P × X × X), IsOpen U ∧ (p, x, y) ∈ U ∧
        ∃ V : Set P, IsOpen V ∧ p ∈ V ∧ (∀ z ∈ U, z.1 ∈ V) ∧
        ∃ f g : P → X,
          (∀ p' x' y', (p', x', y') ∈ U → roots p' x' → roots p' y' →
            x' = f p' ∧ y' = g p') ∧
          IsNowhereDense {p' | p' ∈ V ∧ value p' (f p') = value p' (g p')}) :
    IsMeagre {p | ∃ x y, roots p x ∧ roots p y ∧ x ≠ y ∧ value p x = value p y} := by
  classical
  let I : Set (P × X × X) := {z | roots z.1 z.2.1 ∧ roots z.1 z.2.2 ∧
    z.2.1 ≠ z.2.2 ∧ value z.1 z.2.1 = value z.1 z.2.2}
  have hl : ∀ z ∈ I, ∃ U : Set (P × X × X), IsOpen U ∧ z ∈ U ∧
      IsNowhereDense (Prod.fst '' (I ∩ U)) := by
    intro ⟨p, x, y⟩ hz
    obtain ⟨U, hUopen, hUin, V, hVopen, hpV, hUV, f, g, hbranch, hbad⟩ :=
      hlocal p x y hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
    refine ⟨U, hUopen, hUin, hbad.mono ?_⟩
    rintro p' ⟨⟨p'', x', y'⟩, ⟨hI, hU⟩, rfl⟩
    have hpV' : p'' ∈ V := hUV (p'', x', y') hU
    obtain ⟨rfl, rfl⟩ := hbranch p'' x' y' hU hI.1 hI.2.1
    exact ⟨hpV', hI.2.2.2⟩
  have hm := projected_incidence_meagre (Prod.fst : P × X × X → P) I hl
  convert hm using 1
  ext p
  simp [I]


end MaxwellCriticalValueSeparation

namespace OMA.MaxwellValueCharts

open Arxiv.«2607.27197» Filter Set
open scoped Topology

theorem separated_pairs {n : ℕ} (r : ℝ) (hr : r ≠ 0) (q : Fin n → ℝ) (a : Fin n → E) :
    IsMeagre {b | ∃ x y : E,
      x ∈ nondegenerateEquilibria (Fin.cons r q) (Fin.cons b a) ∧
      y ∈ nondegenerateEquilibria (Fin.cons r q) (Fin.cons b a) ∧
      x ≠ y ∧ V r q a b x = V r q a b y} := by
  apply MaxwellCriticalValueSeparation.bad_pair_values_meagre
    (fun b x => x ∈ nondegenerateEquilibria (Fin.cons r q) (Fin.cons b a)) (V r q a)
  intro b x y hx hy hxy _
  obtain ⟨f, hf, hsf, hgraphf⟩ := branch r q a hx
  obtain ⟨g, hg, hsg, hgraphg⟩ := branch r q a hy
  let D := fun c => V r q a c (f c) - V r q a c (g c)
  have hval {z : E} {w : E → E} (hz : z ∈ equilibria (Fin.cons r q) (Fin.cons b a))
      (hw : w b = z) (hsw : ContDiffAt ℝ 1 w b) :
      ContDiffAt ℝ 1 (fun c => V r q a c (w c)) b := by
    have hsm : ContDiffAt ℝ 1 (Function.uncurry (V r q a)) (b,z) :=
      (smoothV r q a hz.1).of_le (by norm_num)
    rw [← hw] at hsm
    change ContDiffAt ℝ 1 ((Function.uncurry (V r q a)) ∘ (fun c => (c,w c))) b
    exact hsm.comp b (contDiffAt_id.prodMk hsw)
  have hD : ContDiffAt ℝ 1 D b := (hval hx.1 hf hsf).sub (hval hy.1 hg hsg)
  have hne : fderiv ℝ D b ≠ 0 := by
    rw [show fderiv ℝ D b = dCharge r x b - dCharge r y b from
      ((envelope r q a hx.1 hsf hf).sub (envelope r q a hy.1 hsg hg)).fderiv]
    exact sub_ne_zero.mpr (sep hr hxy)
  obtain ⟨W, hW, hbW, hbad⟩ := MaxwellCriticalValueSeparation.local_zero_nowhereDense D b hD hne
  let z : E × E × E := (b,x,y)
  have hfx : Tendsto (fun p : E × E × E => (p.1,p.2.1)) (𝓝 z) (𝓝 (b,x)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
  have hgy : Tendsto (fun p : E × E × E => (p.1,p.2.2)) (𝓝 z) (𝓝 (b,y)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
  have hWz : ∀ᶠ p : E × E × E in 𝓝 z, p.1 ∈ W := continuous_fst.continuousAt (hW.mem_nhds hbW)
  have hF : ∀ᶠ p : E × E × E in 𝓝 z, p.2.1 ∈ equilibria (Fin.cons r q) (Fin.cons p.1 a) →
      f p.1 = p.2.1 := hfx hgraphf
  have hG : ∀ᶠ p : E × E × E in 𝓝 z, p.2.2 ∈ equilibria (Fin.cons r q) (Fin.cons p.1 a) →
      g p.1 = p.2.2 := hgy hgraphg
  obtain ⟨U, hU, hUopen, hzU⟩ := mem_nhds_iff.mp (hWz.and (hF.and hG))
  refine ⟨U, hUopen, hzU, W, hW, hbW, fun p hp => (hU hp).1, f, g, ?_, ?_⟩
  · intro p x' y' hmem h1 h2
    have hgraph := (hU hmem).2
    exact ⟨(hgraph.1 h1.1).symm, (hgraph.2 h2.1).symm⟩
  · apply hbad.mono
    intro c hc
    exact ⟨hc.1, sub_eq_zero.mpr hc.2⟩

end OMA.MaxwellValueCharts

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H1_R1_H1_R1.H2 := by
  intro n r q a hr _ _ _
  apply (OMA.MaxwellValueCharts.separated_pairs r hr q a).mono
  rintro b ⟨_, x, hx, y, hy, hne, he⟩
  exact ⟨x, y, hx, hy, hne, he⟩
