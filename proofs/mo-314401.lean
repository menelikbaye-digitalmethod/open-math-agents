import OMAStatements.S_mo_314401

-- Problem: mo-314401 (statement written in this run, statements/mo-314401.lean)
-- Credit: @julianibarz

open IsLocalRing

universe u

namespace OMA.Matlis

section
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
  {E : Type u} [AddCommGroup E] [Module A E]
  (ι : ResidueField A →ₗ[A] E)

theorem exists_pow_smul_eq_zero_of_essential
    (hι : Function.Injective ι)
    (hess : ∀ N : Submodule A E, N ≠ ⊥ → N ⊓ LinearMap.range ι ≠ ⊥)
    {r : A} (hr : r ∈ maximalIdeal A) (x : E) :
    ∃ n : ℕ, r ^ n • x = 0 := by
  by_contra! hn
  have hsimple : IsSimpleModule A (ResidueField A) :=
    (isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective
      (M := ResidueField A) residue_surjective).2 inferInstance
  have : IsSimpleModule A (LinearMap.range ι) :=
    (LinearEquiv.ofInjective ι hι).isSimpleModule_iff.mp hsimple
  have hatom : IsAtom (LinearMap.range ι) := IsSimpleModule.isAtom
  let N := LinearMap.range (LinearMap.toSpanSingleton A E x)
  let y : N := ⟨x, ⟨1, LinearMap.toSpanSingleton_apply_one A E x⟩⟩
  let P (n : ℕ) : Submodule A N := (maximalIdeal A) ^ n • ⊤
  have hle (n : ℕ) : LinearMap.range ι ≤ (P n).map N.subtype := by
    have hmem : r ^ n • x ∈ (P n).map N.subtype :=
      ⟨r ^ n • y, Submodule.smul_mem_smul (Ideal.pow_mem_pow hr n) Submodule.mem_top, rfl⟩
    have hne : (P n).map N.subtype ≠ ⊥ := fun he => by
      rw [he] at hmem
      exact hn n (by simpa using hmem)
    have he : (P n).map N.subtype ⊓ LinearMap.range ι = LinearMap.range ι :=
      (hatom.ne_bot_iff_eq inf_le_right).mp (hess _ hne)
    rw [← he]
    exact inf_le_left
  have hinter : (⨅ n, P n) = ⊥ :=
    (maximalIdeal A).iInf_pow_smul_eq_bot_of_isLocalRing (M := N)
      (Ideal.IsMaximal.ne_top inferInstance)
  have hbot : LinearMap.range ι ≤ (⨅ n, P n).map N.subtype := by
    rw [Submodule.map_iInf _ N.subtype_injective]
    exact le_iInf hle
  rw [hinter, Submodule.map_bot] at hbot
  exact hatom.ne_bot (le_bot_iff.mp hbot)

end

section
variable {A : Type u} [CommRing A] [IsLocalRing A]
  {E : Type u} [AddCommGroup E] [Module A E]
  (ι : ResidueField A →ₗ[A] E)
  {M : Type u} [AddCommGroup M] [Module A M]

theorem nontrivial_dual_of_nontrivial
    (hinj : Module.Injective A E) (hι : Function.Injective ι) [Nontrivial M] :
    Nontrivial (M →ₗ[A] E) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  let f := LinearMap.toSpanSingleton A M x
  let ρ := Algebra.linearMap A (ResidueField A)
  have hker : LinearMap.ker f ≤ LinearMap.ker ρ := by
    intro a ha
    change residue A a = 0
    apply (residue_eq_zero_iff a).2
    by_contra h
    have hu : IsUnit a := (residue_ne_zero_iff_isUnit a).mp fun hz =>
      h ((residue_eq_zero_iff a).mp hz)
    apply hx
    apply hu.smul_left_cancel.mp
    simpa only [smul_zero] using (show a • x = 0 from ha)
  let g := ι.comp ((LinearMap.ker f).liftQ ρ hker |>.comp
    f.quotKerEquivRange.symm.toLinearMap)
  obtain ⟨F, hF⟩ := hinj.out f.range.subtype f.range.subtype_injective g
  have hEval : F (f 1) = ι 1 := by
    have hmem : f 1 ∈ f.range := LinearMap.mem_range.mpr ⟨1, rfl⟩
    have he := hF ⟨f 1, hmem⟩
    change F (f 1) = ι ((LinearMap.ker f).liftQ ρ hker
      (f.quotKerEquivRange.symm ⟨f 1, hmem⟩)) at he
    rw [f.quotKerEquivRange_symm_apply_image] at he
    exact he
  refine ⟨⟨F, 0, fun he => ?_⟩⟩
  have hOne : (1 : ResidueField A) = 0 := hι (by
    rw [map_zero, ← hEval, he, LinearMap.zero_apply])
  exact one_ne_zero hOne

end

section
variable {A : Type u} [CommRing A] [IsLocalRing A]
  {E : Type u} [AddCommGroup E] [Module A E]
  {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]

theorem support_dual_subset_of_torsion
    (ht : ∀ r ∈ maximalIdeal A, ∀ x : E, ∃ n : ℕ, r ^ n • x = 0) :
    Module.support A (M →ₗ[A] E) ⊆ {closedPoint A} := by
  classical
  intro p
  contrapose
  intro hp
  have hlt : p < closedPoint A := lt_of_le_of_ne le_top (by simpa using hp)
  obtain ⟨r, hrm, hrp⟩ := SetLike.exists_of_lt ((p.asIdeal_lt_asIdeal _).2 hlt)
  apply Module.notMem_support_iff'.2
  intro f
  obtain ⟨s, hs⟩ := ‹Module.Finite A M›
  choose n hn using fun x : s => ht r hrm (f x)
  let a := s.attach.prod fun x => r ^ n x
  have ha : a ∉ p.asIdeal :=
    p.asIdeal.primeCompl.prod_mem fun x _ => p.asIdeal.primeCompl.pow_mem hrp (n x)
  refine ⟨a, ha, ?_⟩
  apply LinearMap.ker_eq_top.mp
  rw [← top_le_iff, ← hs, Submodule.span_le]
  intro x hx
  obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem (fun y : s => r ^ n y)
    (Finset.mem_attach s ⟨x, hx⟩)
  change a • f x = 0
  rw [show a = r ^ n ⟨x, hx⟩ * b from hb, mul_comm, mul_smul, hn ⟨x, hx⟩, smul_zero]

end

end OMA.Matlis

open OMA.Matlis

theorem OMA.solution : type_of% @OMA.S_mo_314401.main := by
  intro A _ _ _ E _ _ ι h M _ _ _
  obtain ⟨hinj, hι, hess⟩ := h
  rcases subsingleton_or_nontrivial M with hM | hM
  · have : Subsingleton (M →ₗ[A] E) := ⟨fun f g => LinearMap.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    have hdual := Module.support_eq_empty (R := A) (M := M →ₗ[A] E)
    have hzero := Module.support_eq_empty (R := A) (M := M)
    refine ⟨fun hn => ((not_nontrivial_iff_subsingleton.mpr hM) hn).elim,
      fun _ => hdual, ?_, ?_⟩
    · rw [hdual, hzero]
      simp
    · rw [Module.supportDim_eq_bot_of_subsingleton A M,
        Module.supportDim_eq_bot_of_subsingleton A (M →ₗ[A] E)]
      simp
  · have : Nontrivial (M →ₗ[A] E) := nontrivial_dual_of_nontrivial ι hinj hι
    have hm := closedPoint_mem_support A M
    have hdual : Module.support A (M →ₗ[A] E) = {closedPoint A} :=
      (support_dual_subset_of_torsion fun _ hr =>
        exists_pow_smul_eq_zero_of_essential ι hι hess hr).antisymm
        (Set.singleton_subset_iff.mpr (closedPoint_mem_support A (M →ₗ[A] E)))
    refine ⟨fun _ => hdual, fun hz => ((not_subsingleton_iff_nontrivial.mpr hM) hz).elim,
      ?_, ?_⟩
    · rw [hdual]
      exact ⟨fun he => he ▸ Set.Subset.rfl,
        fun hs => (Set.singleton_subset_iff.mpr hm).antisymm hs⟩
    · have hd : Module.supportDim A (M →ₗ[A] E) = 0 := by
        rw [Module.supportDim, hdual]
        exact Order.krullDim_eq_zero
      rw [hd, eq_comm]
      have : Nonempty (Module.support A M) := ⟨⟨closedPoint A, hm⟩⟩
      exact ⟨le_of_eq, fun hs => le_antisymm hs Order.krullDim_nonneg⟩
