import OMAStatements.S_mo_343856
import Mathlib

open scoped Manifold ContDiff
open TopologicalSpace Set Metric

namespace OMA.P_mo_343856

section Topo

variable {M N : Type} [MetricSpace M] [MetricSpace N]

/-- radii (at most one) of balls around `x` on which `f` is injective -/
def SS (f : M → N) (x : M) : Set ℝ := {r : ℝ | 0 < r ∧ r ≤ 1 ∧ InjOn f (ball x r)}

/-- the injectivity radius of `f` at `x`, capped by one -/
noncomputable def rad (f : M → N) (x : M) : ℝ := sSup (SS f x)

lemma SS_bdd (f : M → N) (x : M) : BddAbove (SS f x) := ⟨1, fun _ h => h.2.1⟩

lemma SS_nonempty {f : M → N} (hloc : ∀ x, ∃ r > 0, InjOn f (ball x r)) (x : M) :
    (SS f x).Nonempty := by
  obtain ⟨r, hr, hi⟩ := hloc x
  exact ⟨min r 1, lt_min hr one_pos, min_le_right _ _,
    hi.mono (ball_subset_ball (min_le_left _ _))⟩

lemma rad_pos {f : M → N} (hloc : ∀ x, ∃ r > 0, InjOn f (ball x r)) (x : M) :
    0 < rad f x := by
  obtain ⟨s, hs⟩ := SS_nonempty hloc x
  exact lt_of_lt_of_le hs.1 (le_csSup (SS_bdd f x) hs)

lemma rad_inj {f : M → N} (hloc : ∀ x, ∃ r > 0, InjOn f (ball x r)) (x : M) {t : ℝ}
    (ht : t < rad f x) : InjOn f (ball x t) := by
  obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup (SS_nonempty hloc x) ht
  exact hs.2.2.mono (ball_subset_ball hts.le)

lemma rad_le {f : M → N} (hloc : ∀ x, ∃ r > 0, InjOn f (ball x r)) (x y : M) :
    rad f y ≤ rad f x + dist x y := by
  apply csSup_le (SS_nonempty hloc y)
  intro s hs
  by_cases h : s ≤ dist x y
  · have := rad_pos hloc x
    linarith
  · push_neg at h
    have hmem : s - dist x y ∈ SS f x := by
      refine ⟨by linarith, ?_, hs.2.2.mono (ball_subset_ball' (by linarith))⟩
      have := dist_nonneg (x := x) (y := y)
      linarith [hs.2.1]
    have : s - dist x y ≤ rad f x := le_csSup (SS_bdd f x) hmem
    linarith

lemma key {f : M → N} (hloc : ∀ x, ∃ r > 0, InjOn f (ball x r)) (A : Set M)
    (hA : ∀ x ∈ A, ∀ x', f x' = f x → x' ∈ A) (hinj : InjOn f A) (b : M → ℝ)
    (hbsub : ∀ x, ball (f x) (2 * b x) ⊆ f '' ball x (rad f x / 2))
    {x y u v : M} (hx : x ∈ A) (hy : y ∈ A)
    (hu : dist u x < rad f x / 4) (hfu : dist (f u) (f x) < b x)
    (hv : dist v y < rad f y / 4) (hfv : dist (f v) (f y) < b y)
    (huv : f u = f v) (hb : b y ≤ b x) : u = v := by
  have h1 : f y ∈ ball (f x) (2 * b x) := by
    rw [mem_ball]
    have := dist_triangle (f y) (f v) (f x)
    rw [dist_comm (f y) (f v)] at this
    rw [huv] at hfu
    linarith
  obtain ⟨x', hx', hfx'⟩ := hbsub x h1
  have hx'A : x' ∈ A := hA y hy x' hfx'
  have hxy : x' = y := hinj hx'A hy hfx'
  subst hxy
  rw [mem_ball] at hx'
  have h2 := rad_le hloc x x'
  have hp := rad_pos hloc x
  rw [dist_comm] at h2
  have h3 := dist_triangle v x' x
  have hi := rad_inj hloc x (t := rad f x * (7 / 8)) (by linarith)
  exact hi (by rw [mem_ball]; linarith) (by rw [mem_ball]; linarith) huv

lemma topo (f : M → N) (ho : IsOpenMap f) (hc : Continuous f)
    (hloc : ∀ x, ∃ r > 0, InjOn f (ball x r)) (A : Set M)
    (hA : ∀ x ∈ A, ∀ x', f x' = f x → x' ∈ A) (hinj : InjOn f A) :
    ∃ U : Set M, IsOpen U ∧ A ⊆ U ∧ InjOn f U := by
  have hb : ∀ x, ∃ b > 0, ball (f x) (2 * b) ⊆ f '' ball x (rad f x / 2) := by
    intro x
    have hop := ho _ (isOpen_ball (x := x) (ε := rad f x / 2))
    have hmem : f x ∈ f '' ball x (rad f x / 2) :=
      ⟨x, mem_ball_self (by have := rad_pos hloc x; linarith), rfl⟩
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hop _ hmem
    exact ⟨ε / 2, by linarith, by rwa [mul_div_cancel₀ ε two_ne_zero]⟩
  choose b hbpos hbsub using hb
  refine ⟨⋃ x ∈ A, ball x (rad f x / 4) ∩ f ⁻¹' ball (f x) (b x), ?_, ?_, ?_⟩
  · exact isOpen_biUnion fun x _ => isOpen_ball.inter (isOpen_ball.preimage hc)
  · intro x hx
    refine mem_biUnion hx ⟨mem_ball_self ?_, ?_⟩
    · have := rad_pos hloc x
      linarith
    · exact mem_ball_self (hbpos x)
  · intro u hu v hv huv
    simp only [mem_iUnion, mem_inter_iff, mem_ball, mem_preimage, exists_prop] at hu hv
    obtain ⟨x, hx, hu1, hu2⟩ := hu
    obtain ⟨y, hy, hv1, hv2⟩ := hv
    rcases le_total (b y) (b x) with h | h
    · exact key hloc A hA hinj b hbsub hx hy hu1 hu2 hv1 hv2 huv h
    · exact (key hloc A hA hinj b hbsub hy hx hv1 hv2 hu1 hu2 huv.symm h).symm

end Topo

end OMA.P_mo_343856

theorem OMA.solution : type_of% @OMA.S_mo_343856.main := by
  intro m n M _ _ _ _ _ N _ _ _ _ _ f Z hf hZ hbij
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin m)) M
  haveI : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) N
  haveI : MetrizableSpace M := Manifold.metrizableSpace (𝓡 m) M
  haveI : MetrizableSpace N := Manifold.metrizableSpace (𝓡 n) N
  letI : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  letI : MetricSpace N := TopologicalSpace.metrizableSpaceMetric N
  have hloc : ∀ x : M, ∃ r > 0, InjOn f (ball x r) := by
    intro x
    obtain ⟨Φ, hx, he⟩ := hf x
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 Φ.open_source x hx
    refine ⟨r, hr, ?_⟩
    intro a ha c hc hac
    rw [he (hsub ha), he (hsub hc)] at hac
    exact Φ.toPartialEquiv.injOn (hsub ha) (hsub hc) hac
  obtain ⟨U, hUo, hAU, hUinj⟩ := OMA.P_mo_343856.topo f hf.isOpenMap hf.contMDiff.continuous hloc
    (f ⁻¹' Z) (fun x hx x' h => by rw [mem_preimage, h]; exact hx) hbij.injOn
  let UU : Opens M := ⟨U, hUo⟩
  let VV : Opens N := ⟨f '' U, hf.isOpenMap U hUo⟩
  refine ⟨UU, hAU, VV, ?_⟩
  let F : UU → VV := fun x => ⟨f x.1, mem_image_of_mem f x.2⟩
  have hFbij : Function.Bijective F := by
    constructor
    · intro a c hac
      exact Subtype.ext (hUinj a.2 c.2 (congrArg Subtype.val hac))
    · rintro ⟨y, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  let e : UU ≃ VV := Equiv.ofBijective F hFbij
  have hfe : ∀ y : VV, f (e.symm y).1 = y.1 := by
    intro y
    have := congrArg Subtype.val (e.apply_symm_apply y)
    exact this
  have h1 : ContMDiff (𝓡 m) (𝓡 n) ∞ e := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact hf.contMDiff.comp contMDiff_subtype_val
  have h2 : ContMDiff (𝓡 n) (𝓡 m) ∞ e.symm := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    intro y
    obtain ⟨Φ, hx, he⟩ := hf (e.symm y).1
    have hyt : y.1 ∈ Φ.target := by
      rw [← hfe y, he hx]
      exact Φ.toPartialEquiv.map_source hx
    have hsm : ContMDiffAt (𝓡 n) (𝓡 m) ∞ Φ.invFun y.1 :=
      Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hyt)
    have hinvy : Φ.invFun y.1 = (e.symm y).1 := by
      rw [← hfe y, he hx]
      exact Φ.toPartialEquiv.left_inv hx
    have hev : ∀ᶠ z in nhds y.1, z ∈ Φ.target ∧ Φ.invFun z ∈ U := by
      have ha : ∀ᶠ z in nhds y.1, z ∈ Φ.target := Φ.open_target.mem_nhds hyt
      have hb : ∀ᶠ z in nhds y.1, Φ.invFun z ∈ U :=
        hsm.continuousAt.eventually_mem (by rw [hinvy]; exact hUo.mem_nhds (e.symm y).2)
      exact ha.and hb
    have hev' : ∀ᶠ z : VV in nhds y, z.1 ∈ Φ.target ∧ Φ.invFun z.1 ∈ U :=
      continuous_subtype_val.continuousAt.eventually hev
    have hcm : ContMDiffAt (𝓡 n) (𝓡 m) ∞ (fun z : VV => Φ.invFun z.1) y :=
      contMDiffAt_subtype_iff.mpr hsm
    refine hcm.congr_of_eventuallyEq ?_
    filter_upwards [hev'] with z hz
    have hs : Φ.invFun z.1 ∈ Φ.source := Φ.toPartialEquiv.map_target hz.1
    have hfz : f (Φ.invFun z.1) = z.1 := by
      rw [he hs]
      exact Φ.toPartialEquiv.right_inv hz.1
    exact hUinj (e.symm z).2 hz.2 ((hfe z).trans hfz.symm)
  exact ⟨⟨e, h1, h2⟩, fun x => rfl⟩
