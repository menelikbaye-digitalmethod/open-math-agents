import OMAStatements.S_mo_275005

open OMA.S_mo_275005

namespace InjectiveHullLocalization

universe u

lemma hullEquiv {R M E H : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    [AddCommGroup H] [Module R H]
    {i : M →ₗ[R] E} {j : M →ₗ[R] H}
    (hi : IsInjectiveHull i) (hj : IsInjectiveHull j) :
    ∃ e : E ≃ₗ[R] H, ∀ m, e (i m) = j m := by
  obtain ⟨f, hf⟩ := hj.1.out i hi.2.1 j
  have essential_inj {A B : Type u} [AddCommGroup A] [Module R A]
      [AddCommGroup B] [Module R B] (l : M →ₗ[R] A) (g : A →ₗ[R] B)
      (hl : ∀ x : A, x ≠ 0 → ∃ (r : R) (m : M), r • x = l m ∧ r • x ≠ 0)
      (hinj : Function.Injective (g ∘ l)) : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    by_contra hne
    obtain ⟨r, m, hr, hn⟩ := hl x hne
    have hm : g (l m) = 0 := by rw [← hr, map_smul, hx, smul_zero]
    have : m = 0 := hinj (by simpa using hm)
    exact hn (by simp [hr, this])
  have hfi : Function.Injective f :=
    essential_inj i f hi.2.2 (by simpa [Function.comp_def, hf] using hj.2.1)
  obtain ⟨g, hg⟩ := hi.1.out f hfi (LinearMap.id : E →ₗ[R] E)
  have hg' (m : M) : g (j m) = i m := by rw [← hf, hg]; rfl
  have hgi : Function.Injective g :=
    essential_inj j g hj.2.2 (by simpa [Function.comp_def, hg'] using hi.2.1)
  refine ⟨LinearEquiv.ofBijective f ⟨hfi, fun x ↦ ⟨g x, hgi (hg (g x))⟩⟩, hf⟩

end InjectiveHullLocalization

theorem OMA.solution : type_of% @OMA.S_mo_275005.main := by
  intro R M E _ _ _ _ _ _ i hi p _
  let S := p.primeCompl
  have ess : IsInjectiveHull (LocalizedModule.map S i) := by
    let : Module.Injective R E := hi.1
    refine ⟨Module.injective_of_isLocalizedModule S (LocalizedModule.mkLinearMap S E),
      LocalizedModule.map_injective S i hi.2.1, ?_⟩
    intro y
    induction y using LocalizedModule.induction_on with
    | _ x d =>
      intro hy
      have zero_iff (z : E) :
          LocalizedModule.mk z d = 0 ↔ ∃ t : S, (t : R) • z = 0 := by
        rw [← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq]
        simp [Submonoid.smul_def]
      let I (s : S) : Ideal R := (Submodule.span R {(s : R) • x}).annihilator
      obtain ⟨_, ⟨s, rfl⟩, hmax⟩ :=
        (wellFounded_gt (α := Ideal R)).has_min (Set.range I) (Set.range_nonempty I)
      have hann (t : S) : I (t * s) = I s := by
        have hle : I s ≤ I (t * s) := by
          intro r hr
          simp only [I, Submodule.mem_annihilator_span_singleton] at hr ⊢
          change r • (((t : R) * (s : R)) • x) = 0
          rw [mul_smul, smul_comm r (t : R), hr, smul_zero]
        by_contra hne
        exact hmax _ ⟨t * s, rfl⟩ (lt_of_le_of_ne hle (Ne.symm hne))
      have hs : (s : R) • x ≠ 0 := fun h ↦ hy ((zero_iff x).mpr ⟨s, h⟩)
      obtain ⟨r, m, hr, hn⟩ := hi.2.2 _ hs
      refine ⟨Localization.mk (r * (s : R)) (1 : S), LocalizedModule.mk m d, ?_, ?_⟩
      · rw [LocalizedModule.mk_smul_mk, LocalizedModule.map_mk, one_mul, mul_smul, hr]
      · rw [LocalizedModule.mk_smul_mk, one_mul, mul_smul]
        simp only [Ne, zero_iff]
        rintro ⟨t, ht⟩
        apply hn
        have hm : r ∈ I s := by
          rw [← hann t]
          exact (Submodule.mem_annihilator_span_singleton _ _).mpr (by
            simpa only [Submonoid.coe_mul, mul_smul, smul_comm r (t : R)] using ht)
        exact (Submodule.mem_annihilator_span_singleton _ _).mp hm
  refine ⟨ess, ?_⟩
  intro H _ _ j hj
  exact InjectiveHullLocalization.hullEquiv ess hj
