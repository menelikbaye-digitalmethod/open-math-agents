import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2
import Mathlib

open scoped Classical

/-- Evaluation of a linear functional at a fixed vector. -/
noncomputable def evalAt (v : Fin 3 → ℝ) : Module.Dual ℝ (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun g => g v
  map_add' := fun a b => by simp
  map_smul' := fun a b => by simp

lemma evalAt_apply (v : Fin 3 → ℝ) (g : Module.Dual ℝ (Fin 3 → ℝ)) : evalAt v g = g v := rfl

/-- Points of the real projective plane, given by a finite set of distinct representative
vectors, are separated by the ratio of two linear functionals.

The denominator `g` is chosen outside the finite union of the hyperplanes `{g | g v = 0}`
(`v ∈ V`), which is proper because `V` consists of nonzero vectors. For each ordered pair
`u ≠ v` of points of `V` the functional `f ↦ g v * f u - g u * f v` is nonzero, since
`g v • u = g u • v` would exhibit `u` as a multiple of `v`; so its kernel is a proper
hyperplane of the dual, and finitely many such hyperplanes do not cover the dual either.
A numerator `f` outside all of them gives `f u / g u ≠ f v / g v` for distinct `u, v`. -/
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2.H1 := by
  intro V hne0 hindep
  classical
  -- Step 1: some functional is nonzero on every point of `V`.
  have htop : (⊤ : Subspace ℝ (Module.Dual ℝ (Fin 3 → ℝ)))
      ∉ V.attach.image (fun v => LinearMap.ker (evalAt v.1)) := by
    intro hmem
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hmem
    have hzero : evalAt v.1 = 0 := LinearMap.ker_eq_top.mp hv
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, v.1 i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne0 v.1 v.2 (funext hcon)
    have h1 : evalAt v.1 (LinearMap.proj i) = 0 := by rw [hzero]; rfl
    rw [evalAt_apply, LinearMap.proj_apply] at h1
    exact hi h1
  obtain ⟨g, hgmem⟩ : ∃ g : Module.Dual ℝ (Fin 3 → ℝ),
      g ∉ ⋃ p ∈ V.attach.image (fun v => LinearMap.ker (evalAt v.1)),
        (p : Set (Module.Dual ℝ (Fin 3 → ℝ))) := by
    by_contra hcon
    push Not at hcon
    exact Subspace.biUnion_ne_univ_of_top_notMem htop (Set.eq_univ_of_forall hcon)
  have hg : ∀ v ∈ V, g v ≠ 0 := by
    intro v hv hg0
    apply hgmem
    refine Set.mem_biUnion (x := LinearMap.ker (evalAt v)) ?_ ?_
    · exact Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩
    · show (evalAt v) g = 0
      exact hg0
  -- Step 2: for `u ≠ v` the functional `f ↦ g v * f u - g u * f v` is nonzero.
  let Lfun (u v : Fin 3 → ℝ) : Module.Dual ℝ (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    g v • evalAt u - g u • evalAt v
  have hLfun_apply : ∀ (u v : Fin 3 → ℝ) (f : Module.Dual ℝ (Fin 3 → ℝ)),
      Lfun u v f = g v * f u - g u * f v := by
    intro u v f
    simp [Lfun, evalAt]
  have hLne : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Lfun u v ≠ 0 := by
    intro u hu v hv huv hzero
    have hcoord : ∀ i : Fin 3, g v * u i = g u * v i := by
      intro i
      have h0 : Lfun u v (LinearMap.proj i) = 0 := by rw [hzero]; rfl
      rw [hLfun_apply, LinearMap.proj_apply, LinearMap.proj_apply] at h0
      linarith [h0]
    have hvec : g v • u = g u • v := by
      funext i
      simpa [Pi.smul_apply, smul_eq_mul] using hcoord i
    have h2 : ((g v)⁻¹ * g u) • v = u := by
      rw [← smul_smul, ← hvec, inv_smul_smul₀ (hg v hv)]
    exact hindep u hu v hv huv _ h2.symm
  -- Step 3: finitely many proper hyperplanes do not cover the dual.
  have htop2 : (⊤ : Subspace ℝ (Module.Dual ℝ (Fin 3 → ℝ)))
      ∉ V.offDiag.image (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => LinearMap.ker (Lfun p.1 p.2)) := by
    intro hmem
    obtain ⟨p, hp, hpk⟩ := Finset.mem_image.mp hmem
    obtain ⟨hp1, hp2, hpne⟩ := Finset.mem_offDiag.mp hp
    exact hLne p.1 hp1 p.2 hp2 hpne (LinearMap.ker_eq_top.mp hpk)
  obtain ⟨f, hfmem⟩ : ∃ f : Module.Dual ℝ (Fin 3 → ℝ),
      f ∉ ⋃ p ∈ V.offDiag.image
        (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => LinearMap.ker (Lfun p.1 p.2)),
        (p : Set (Module.Dual ℝ (Fin 3 → ℝ))) := by
    by_contra hcon
    push Not at hcon
    exact Subspace.biUnion_ne_univ_of_top_notMem htop2 (Set.eq_univ_of_forall hcon)
  refine ⟨f, g, hg, ?_⟩
  intro u hu v hv heq
  have huV : u ∈ V := by simpa using hu
  have hvV : v ∈ V := by simpa using hv
  by_contra hne
  have hmem : LinearMap.ker (Lfun u v) ∈
      V.offDiag.image (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => LinearMap.ker (Lfun p.1 p.2)) :=
    Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨huV, hvV, hne⟩, rfl⟩
  have hnotmem : f ∉ LinearMap.ker (Lfun u v) := by
    intro hmem'
    exact hfmem (Set.mem_biUnion (x := LinearMap.ker (Lfun u v)) hmem hmem')
  have hden : f u * g v = f v * g u := (div_eq_div_iff (hg u huV) (hg v hvV)).mp heq
  have hzero : Lfun u v f = 0 := by
    rw [hLfun_apply, mul_comm (g v) (f u), mul_comm (g u) (f v), hden, sub_self]
  exact hnotmem (LinearMap.mem_ker.mpr hzero)
