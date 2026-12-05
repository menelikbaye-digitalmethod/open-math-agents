import OMAStatements.S_wp_artin_conjecture_l_functions
import Mathlib

-- Credit: @samuelkahessay

namespace OMA.R_wp_artin_conjecture_l_functions_R1

open NumberField IsDedekindDomain OMA.S_wp_artin_conjecture_l_functions

def H1 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 1 → ℂ)),
    Function.Injective ρ → (∀ g h : M ≃ₐ[K] M, g * h = h * g) → (∃ g, ρ g ≠ 1) →
    ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
      (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
        q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
        IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s

def H2 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 2 → ℂ)),
    Function.Injective ρ → IsIrreducibleRep ρ → (∃ g, ρ g ≠ 1) →
    ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
      (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
        q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
        IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s

def H3 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M], ∀ d : ℕ, 3 ≤ d → ∀
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin d → ℂ)),
    Function.Injective ρ → IsIrreducibleRep ρ → (∃ g, ρ g ≠ 1) →
    ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
      (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
        q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
        IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s

open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable [FiniteDimensional K L] [IsGalois K L]
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

omit [NumberField K] [NumberField L] [IsGalois K L] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
lemma irreducible_conjugate (ρ : Representation ℂ Gal(L/K) V) (e : V ≃ₗ[ℂ] W)
    (hir : IsIrreducibleRep ρ) :
    IsIrreducibleRep ((e.conjAlgEquiv ℂ).toMonoidHom.comp ρ) := by
  let _ := hir.1
  refine ⟨e.symm.toEquiv.nontrivial, fun U hU ↦ ?_⟩
  have stable : ∀ g, ∀ v ∈ U.comap e.toLinearMap, ρ g v ∈ U.comap e.toLinearMap := by
    intro g v hv
    simpa using hU g (e v) hv
  rcases hir.2 _ stable with hb | ht
  · left
    apply eq_bot_iff.mpr
    intro w hw
    have hm : e.symm w ∈ U.comap e.toLinearMap := by simpa using hw
    rw [hb, Submodule.mem_bot] at hm
    simpa using congrArg e hm
  · right
    apply eq_top_iff.mpr
    intro w _
    have hm : e.symm w ∈ U.comap e.toLinearMap := ht ▸ Submodule.mem_top
    simpa using hm

omit [NumberField L] [IsGalois K L] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
lemma localFactor_conjugate (ρ : Representation ℂ Gal(L/K) V) (e : V ≃ₗ[ℂ] W)
    (p : HeightOneSpectrum (𝓞 K)) (P : Ideal (𝓞 L)) (σ : Gal(L/K)) (s : ℂ) :
    localFactor ((e.conjAlgEquiv ℂ).toMonoidHom.comp ρ) p P σ s = localFactor ρ p P σ s := by
  classical
  let c := e.conjAlgEquiv ℂ
  have he : inertiaProjection (c.toMonoidHom.comp ρ) P = c (inertiaProjection ρ P) := by
    simp [inertiaProjection, c, map_smul, map_sum]
  unfold localFactor
  change (LinearMap.det (1 - _ • (c (ρ σ) * inertiaProjection (c.toMonoidHom.comp ρ) P)))⁻¹ = _
  rw [he, ← map_mul, ← map_smul, ← map_one c, ← map_sub]
  rw [show c = e.conjAlgEquiv ℂ from rfl, LinearEquiv.conjAlgEquiv_apply, LinearMap.det_conj]
  rfl

omit [NumberField K] [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
lemma inertia_iff_mem (σ : Gal(L/K)) (P : Ideal (𝓞 L)) :
    IsInInertia σ P ↔ σ ∈ P.inertia Gal(L/K) := by
  constructor
  · intro h x
    obtain ⟨y, hy, he⟩ := h x
    exact (show y = σ • x - x from Subtype.ext he) ▸ hy
  · intro h x
    exact ⟨σ • x - x, h x, rfl⟩

omit [FiniteDimensional K L] in
lemma frobenius_iff (σ : Gal(L/K)) (P : Ideal (𝓞 L)) (p : Ideal (𝓞 K)) [P.LiesOver p] :
    IsFrobeniusAt σ P (Ideal.absNorm p) ↔ IsArithFrobAt (𝓞 K) σ P := by
  have hn : Ideal.absNorm p = Nat.card ((𝓞 K) ⧸ P.under (𝓞 K)) := by
    rw [← Ideal.over_def P p]
    rfl
  constructor
  · intro h x
    obtain ⟨y, hy, he⟩ := h x
    rw [← hn]
    exact (show y = σ • x - x ^ Ideal.absNorm p from Subtype.ext he) ▸ hy
  · intro h x
    exact ⟨σ • x - x ^ Ideal.absNorm p, hn ▸ h x, rfl⟩

lemma inertia_card (p : Ideal (𝓞 K)) (P : Ideal (𝓞 L)) [p.IsMaximal] [P.IsPrime]
    [P.LiesOver p] (hp : p ≠ ⊥) :
    Nat.card (P.inertia Gal(L/K)) = P.ramificationIdx (𝓞 K) := by
  have : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) := .of_isFractionRing _ _ _ K L
  have : Finite ((𝓞 K) ⧸ p) := Ring.HasFiniteQuotients.finiteQuotient hp
  rw [Ideal.card_inertia_eq_ramificationIdxIn p, Ideal.ramificationIdxIn_eq_ramificationIdx p P Gal(L/K)]

omit [NumberField K] [NumberField L] [IsGalois K L] [FiniteDimensional ℂ V] in
lemma projection_subgroup (ρ : Representation ℂ Gal(L/K) V) (P : Ideal (𝓞 L)) :
    inertiaProjection ρ P =
      (Nat.card (P.inertia Gal(L/K)) : ℂ)⁻¹ • ∑ g : P.inertia Gal(L/K), ρ g := by
  classical
  unfold inertiaProjection
  have hm (g : Gal(L/K)) : g ∈ Finset.univ.filter (fun a => IsInInertia a P) ↔
      g ∈ P.inertia Gal(L/K) := by simp [inertia_iff_mem]
  rw [Finset.sum_subtype _ hm]
  have hc : (Finset.univ.filter (fun g : Gal(L/K) => IsInInertia g P)).card =
      Nat.card (P.inertia Gal(L/K)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext g
    simp [inertia_iff_mem]
  rw [hc]

section Tower

variable (M : IntermediateField K L) [IsGalois K M]
variable (q : Ideal (𝓞 M)) (P : Ideal (𝓞 L)) [P.LiesOver q]

omit [NumberField K] [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
lemma restrict_smul_integer (g : Gal(L/K)) (x : 𝓞 M) :
    algebraMap (𝓞 M) (𝓞 L) (AlgEquiv.restrictNormalHom M g • x) =
      g • algebraMap (𝓞 M) (𝓞 L) x := by
  exact Subtype.ext (AlgEquiv.restrictNormal_commutes g M x)

omit [NumberField K] [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
lemma restrict_inertia (g : Gal(L/K)) (hg : g ∈ P.inertia Gal(L/K)) :
    AlgEquiv.restrictNormalHom M g ∈ q.inertia Gal(M/K) := by
  intro x
  rw [Ideal.over_def P q]
  change algebraMap (𝓞 M) (𝓞 L) (_ - _) ∈ P
  rw [map_sub, restrict_smul_integer]
  exact hg _

/-- Restriction on inertia is onto: its kernel embeds into relative inertia,
and multiplicativity of the ramification index gives the reverse size bound. -/
lemma inertia_lift (p : Ideal (𝓞 K)) [q.LiesOver p] [p.IsMaximal] [q.IsMaximal] [P.IsPrime]
    (hp : p ≠ ⊥) (g : Gal(M/K)) (hg : g ∈ q.inertia Gal(M/K)) :
    ∃ t ∈ P.inertia Gal(L/K), AlgEquiv.restrictNormalHom M t = g := by
  classical
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := L) M
  let u : P.inertia Gal(L/K) →* q.inertia Gal(M/K) :=
    ((r.comp (P.inertia Gal(L/K)).subtype).codRestrict _ fun a => restrict_inertia M q P a a.2)
  have embed (a : u.ker) : (a.1 : Gal(L/K)) ∈ M.fixingSubgroup := by
    rw [← M.restrictNormalHom_ker]
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp a.2)
  let j : u.ker → P.inertia Gal(L/M) := fun a =>
    ⟨M.fixingSubgroupEquiv ⟨a.1, embed a⟩, a.1.2⟩
  have hj : Function.Injective j := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : M.fixingSubgroup => (z : Gal(L/K)))
      (M.fixingSubgroupEquiv.injective (congrArg Subtype.val hab))
  have hcard := Nat.card_le_card_of_injective j hj
  have : P.LiesOver p := Ideal.LiesOver.trans P q p
  have hq := Ideal.ne_bot_of_liesOver_of_ne_bot hp q
  have hmul : Nat.card (P.inertia Gal(L/K)) =
      Nat.card (q.inertia Gal(M/K)) * Nat.card (P.inertia Gal(L/M)) := by
    rw [inertia_card p P hp, inertia_card p q hp, inertia_card q P hq, Ideal.ramificationIdx_tower q P]
  have hu : Function.Surjective u := by
    apply u.surjective_of_card_ker_le_div
    rw [hmul, Nat.mul_div_cancel_left _ Nat.card_pos]
    exact hcard
  obtain ⟨t, ht⟩ := hu ⟨g, hg⟩
  exact ⟨t, t.2, congrArg Subtype.val ht⟩

lemma frobenius_lift (p : Ideal (𝓞 K)) [q.LiesOver p] [p.IsMaximal] [q.IsMaximal] [P.IsPrime]
    (hp : p ≠ ⊥) (g : Gal(M/K)) (hg : IsFrobeniusAt g q (Ideal.absNorm p)) :
    ∃ t : Gal(L/K), AlgEquiv.restrictNormalHom M t = g ∧ IsFrobeniusAt t P (Ideal.absNorm p) := by
  have : P.LiesOver p := Ideal.LiesOver.trans P q p
  have : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) := .of_isFractionRing _ _ _ K L
  have : Finite ((𝓞 L) ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.ne_bot_of_liesOver_of_ne_bot hp P)
  obtain ⟨a, ha⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) P
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := L) M
  have har : IsArithFrobAt (𝓞 K) (r a) q := by
    intro x
    change r a • x - x ^ Nat.card ((𝓞 K) ⧸ q.under (𝓞 K)) ∈ q
    rw [← Ideal.over_def q p, Ideal.over_def P q]
    change algebraMap (𝓞 M) (𝓞 L) (_ - _) ∈ P
    rw [map_sub, map_pow, restrict_smul_integer]
    simpa only [← Ideal.over_def P p, MulSemiringAction.toAlgHom_apply] using ha (algebraMap (𝓞 M) (𝓞 L) x)
  have hd := ((frobenius_iff g q p).mp hg).mul_inv_mem_inertia har
  obtain ⟨b, hb, he⟩ := inertia_lift M q P p hp _ hd
  refine ⟨b * a, by rw [map_mul, he]; exact inv_mul_cancel_right _ _, (frobenius_iff _ P p).mpr ?_⟩
  intro x
  have h := P.add_mem (hb (a • x)) (ha x)
  change (b * a) • x - _ ∈ P
  simpa only [mul_smul, MulSemiringAction.toAlgHom_apply, sub_add_sub_cancel] using h

end Tower

lemma average_comp_surjective {A B E : Type} [Group A] [Group B] [Fintype A] [Fintype B]
    [AddCommGroup E] [Module ℂ E] (u : A →* B) (hu : Function.Surjective u) (v : B → E) :
    (Nat.card A : ℂ)⁻¹ • (∑ a, v (u a)) = (Nat.card B : ℂ)⁻¹ • ∑ b, v b := by
  classical
  have hf (b : B) : Fintype.card {a : A // u a = b} = Nat.card u.ker := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hu b)
  have hsum : (∑ a, v (u a)) = (Nat.card u.ker : ℂ) • ∑ b, v b := by
    rw [← Fintype.sum_fiberwise u, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hval (i : {a : A // u a = b}) : u i.val = b := i.property
    simp only [hval, Finset.sum_const, Finset.card_univ, hf, Nat.cast_smul_eq_nsmul]
  have hc : Nat.card A = Nat.card u.ker * Nat.card B := by
    rw [← u.ker.card_mul_index, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hu,
      Nat.card_congr (Subgroup.topEquiv.toEquiv : (⊤ : Subgroup B) ≃ B)]
  rw [hc, Nat.cast_mul, hsum, smul_smul]
  congr 1
  have : (Nat.card u.ker : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp

omit [FiniteDimensional ℂ V] in
lemma localFactor_descends (M : IntermediateField K L) [IsGalois K M]
    (ρ : Representation ℂ Gal(L/K) V) (π : Representation ℂ Gal(M/K) V)
    (hπ : ∀ a, π (AlgEquiv.restrictNormalHom M a) = ρ a)
    (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (g : Gal(M/K))
    (hq : q.IsPrime) (hqp : q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal)
    (hg : IsFrobeniusAt g q (Ideal.absNorm p.asIdeal)) :
    ∃ (P : Ideal (𝓞 L)) (t : Gal(L/K)), P.IsPrime ∧
      P.comap (algebraMap (𝓞 K) (𝓞 L)) = p.asIdeal ∧
      IsFrobeniusAt t P (Ideal.absNorm p.asIdeal) ∧ ∀ s,
        localFactor ρ p P t s = localFactor π p q g s := by
  classical
  have : q.LiesOver p.asIdeal := ⟨hqp.symm⟩
  have : q.IsMaximal := hq.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot q)
  obtain ⟨⟨P, hP, hPq⟩⟩ := (inferInstance : Nonempty (q.primesOver (𝓞 L)))
  have : P.LiesOver p.asIdeal := Ideal.LiesOver.trans P q p.asIdeal
  obtain ⟨t, ht, hF⟩ := frobenius_lift M q P p.asIdeal p.ne_bot g hg
  refine ⟨P, t, hP, (Ideal.over_def P p.asIdeal).symm, hF, fun s => ?_⟩
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := L) M
  let u : P.inertia Gal(L/K) →* q.inertia Gal(M/K) :=
    (r.comp (P.inertia Gal(L/K)).subtype).codRestrict _ fun a => restrict_inertia M q P a a.2
  have hu : Function.Surjective u := by
    intro b
    obtain ⟨a, ha, he⟩ := inertia_lift M q P p.asIdeal p.ne_bot b b.2
    exact ⟨⟨a, ha⟩, Subtype.ext he⟩
  have havg := average_comp_surjective u hu (fun b => π b)
  have he : inertiaProjection ρ P = inertiaProjection π q := by
    rw [projection_subgroup, projection_subgroup]
    rw [show (∑ a : P.inertia Gal(L/K), ρ a) = ∑ a, π (u a) from
      Finset.sum_congr rfl (fun a _ => (hπ a).symm)]
    exact havg
  simp only [localFactor, he, ← hπ t, ht]

lemma faithful_cases (h₁ : H1) (h₂ : H2) (h₃ : H3) (d : ℕ) (hd : 0 < d)
    (π : Representation ℂ Gal(L/K) (Fin d → ℂ)) (hi : Function.Injective π)
    (hir : IsIrreducibleRep π) (hnt : ∃ g, π g ≠ 1) :
    ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
      (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 L)) (g : Gal(L/K)),
        q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 L)) = p.asIdeal →
        IsFrobeniusAt g q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor π p q g s) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s := by
  rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | h
  · apply h₁ K L π hi _ hnt
    intro g h
    apply hi
    rw [map_mul, map_mul]
    have hr : Module.finrank ℂ (Fin 1 → ℂ) = 1 := by simp
    obtain ⟨a, ha, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hr (π g)
    obtain ⟨b, hb, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hr (π h)
    rw [ha, hb, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm a b]
  · exact h₂ K L π hi hir hnt
  · exact h₃ K L d h π hi hir hnt

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_artin_conjecture_l_functions.main := by
  classical
  intro h₁ h₂ h₃ K L _ _ _ _ _ _ _ V _ _ _ ρ hir hnt f hf
  let _ := hir.1
  let d := Module.finrank ℂ V
  let e : V ≃ₗ[ℂ] (Fin d → ℂ) := (Module.finBasis ℂ V).equivFun
  let π : Representation ℂ Gal(L/K) (Fin d → ℂ) := (e.conjAlgEquiv ℂ).toMonoidHom.comp ρ
  let α := π.toHomUnits
  let M := IntermediateField.fixedField α.ker
  let a := IsGalois.normalAutEquivQuotient α.ker
  let σ : Representation ℂ Gal(M/K) (Fin d → ℂ) :=
    (Units.coeHom _).comp ((QuotientGroup.kerLift α).comp a.symm.toMonoidHom)
  have hi : Function.Injective σ :=
    Units.val_injective.comp ((QuotientGroup.kerLift_injective α).comp a.symm.injective)
  have hs (g : Gal(L/K)) : σ (AlgEquiv.restrictNormalHom M g) = π g := by
    change Units.val ((QuotientGroup.kerLift α) (a.symm (a (QuotientGroup.mk g)))) = π g
    rw [a.symm_apply_apply]
    rfl
  have hir' := irreducible_conjugate ρ e hir
  have hirs : IsIrreducibleRep σ := by
    refine ⟨hir'.1, fun U hU => hir'.2 U ?_⟩
    intro g
    change ∀ v ∈ U, π g v ∈ U
    rw [← hs]
    exact hU _
  obtain ⟨g, hg⟩ := hnt
  have hnts : ∃ t, σ t ≠ 1 := by
    refine ⟨AlgEquiv.restrictNormalHom M g, ?_⟩
    rw [hs]
    exact fun he => hg ((e.conjAlgEquiv ℂ).injective (he.trans (map_one _).symm))
  apply faithful_cases h₁ h₂ h₃ d Module.finrank_pos σ hi hirs hnts f
  intro p q t hq hqp ht s
  obtain ⟨P, b, hP, hPp, hb, he⟩ := localFactor_descends M π σ hs p q t hq hqp ht
  exact (hf p P b hP hPp hb s).trans ((localFactor_conjugate ρ e p P b s).symm.trans (he s))

end OMA.R_wp_artin_conjecture_l_functions_R1
