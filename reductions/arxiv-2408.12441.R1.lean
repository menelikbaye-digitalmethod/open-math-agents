import OMAStatements.S_arxiv_2408_12441

-- Credit: @perturbedmuffin

/-!
Entin and Tsang show that every finite group occurs as a normalizer quotient
in all sufficiently large symmetric groups (arXiv:2408.07133; see Proposition
2.2 in Entin, arXiv:2408.12441). Thus it suffices to realize symmetric Galois
groups of unbounded degree over each number field with at most one ramified
place. Entin obtains such realizations under Schinzel's Hypothesis H.

The fixed-field argument identifies the automorphism group by restriction
from the normalizer. The finite-prime ramification index is multiplicative
in a tower; at infinity, an unramified place restricts to an unramified place.
Both give the required inclusion of ramification sets for the fixed field.
-/

namespace OMA.R_arxiv_2408_12441_R1

open NumberField Subgroup OMA.S_arxiv_2408_12441

/-- The large-degree normalizer quotient theorem of Entin and Tsang. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ∃ N : ℕ, ∀ n ≥ N,
    ∃ H : Subgroup (Equiv.Perm (Fin n)),
      Nonempty ((normalizer (H : Set (Equiv.Perm (Fin n))) ⧸
        H.subgroupOf (normalizer (H : Set (Equiv.Perm (Fin n))))) ≃* G)

/-- Arbitrarily large symmetric Galois groups with at most one ramified place. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), ∃ n ≥ N,
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L),
      FiniteDimensional F L ∧ IsGalois F L ∧
      Nonempty ((L ≃ₐ[F] L) ≃* Equiv.Perm (Fin n)) ∧
      (ramifiedPlaces F L).Subsingleton

open IntermediateField

lemma fixed_aut_normalizer {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (H : Subgroup (L ≃ₐ[F] L)) :
    Nonempty (((fixedField H) ≃ₐ[F] (fixedField H)) ≃*
      ((Subgroup.normalizer H) ⧸ H.subgroupOf (Subgroup.normalizer H))) := by
  let K := fixedField H
  have fixing : K.fixingSubgroup = H := fixingSubgroup_fixedField H
  have stable (σ : L ≃ₐ[F] L) : σ ∈ (Subgroup.normalizer H) ↔ K.map σ.toAlgHom = K := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    have eq : (K.map σ.toAlgHom).fixingSubgroup = H.map (MulAut.conj σ) := by
      rw [IsGalois.map_fixingSubgroup, fixing]
      rfl
    rw [← eq, ← fixing]
    constructor
    · intro h
      simpa only [IsGalois.fixedField_fixingSubgroup] using congrArg fixedField h
    · exact congrArg fixingSubgroup
  let restrictHom : (Subgroup.normalizer H) →* (K ≃ₐ[F] K) :=
    { toFun := fun σ => (K.equivMap σ.val.toAlgHom).trans (equivOfEq ((stable σ.val).mp σ.prop))
      map_one' := by ext x; rfl
      map_mul' := by intros; ext x; rfl }
  have surj : Function.Surjective restrictHom := by
    intro e
    let σ := e.liftNormal L
    have h (x : K) : σ x = (e x : L) := AlgEquiv.liftNormal_commutes e L x
    have image : K.map σ.toAlgHom = K := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact h ⟨y, hy⟩ ▸ (e ⟨y, hy⟩).property
      · intro hx
        obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
        exact ⟨y, y.property, (h y).trans (congrArg Subtype.val hy)⟩
    refine ⟨⟨σ, (stable σ).mpr image⟩, AlgEquiv.ext fun x => Subtype.ext (h x)⟩
  have kernel : H.subgroupOf (Subgroup.normalizer H) = restrictHom.ker := by
    ext σ
    change σ.val ∈ H ↔ restrictHom σ = 1
    have hm : σ.val ∈ H ↔ σ.val ∈ K.fixingSubgroup := by simp only [fixing]
    refine hm.trans ?_
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h
      exact AlgEquiv.ext fun x => Subtype.ext (h x x.property)
    · intro h x hx
      exact congrArg Subtype.val (AlgEquiv.congr_fun h ⟨x, hx⟩)
  exact ⟨(QuotientGroup.liftEquiv _ surj kernel).symm⟩

lemma normalizer_quotient_transport {U V : Type*} [Group U] [Group V]
    (e : U ≃* V) (H : Subgroup V) :
    let S := H.comap e.toMonoidHom
    Nonempty (((Subgroup.normalizer S) ⧸ S.subgroupOf (Subgroup.normalizer S)) ≃*
      ((Subgroup.normalizer H) ⧸ H.subgroupOf (Subgroup.normalizer H))) := by
  let S := H.comap e.toMonoidHom
  have hS : S.map e.toMonoidHom = H := Subgroup.map_comap_eq_self_of_surjective e.surjective H
  have hN : (Subgroup.normalizer S).map e.toMonoidHom = Subgroup.normalizer H := by
    rw [Subgroup.map_equiv_normalizer_eq, hS]
  let q := (e.subgroupMap (Subgroup.normalizer S)).trans (MulEquiv.subgroupCongr hN)
  refine ⟨QuotientGroup.congr _ _ q ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := q.surjective y
  constructor
  · rintro ⟨z, hz, he⟩
    obtain rfl : z = x := q.injective he
    exact hz
  · exact fun hx => ⟨x, hx, rfl⟩

open NumberField
open scoped NumberField

lemma unramified_prime_descends (F K L : Type) [Field F] [Field K] [Field L]
    [NumberField F] [NumberField K] [NumberField L] [Algebra F K] [Algebra K L]
    [Algebra F L] [IsScalarTower F K L] (p : Ideal (𝓞 F))
    (h : Algebra.IsUnramifiedIn (𝓞 L) p) : Algebra.IsUnramifiedIn (𝓞 K) p := by
  apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
  intro q hq hqp
  obtain ⟨r⟩ := (inferInstance : Nonempty (q.primesOver (𝓞 L)))
  let : r.val.IsPrime := r.property.1
  let : r.val.LiesOver q := r.property.2
  let : q.LiesOver p := hqp
  have hone := h.ramificationIdx_eq_one (Ideal.LiesOver.trans r.val q p)
  rw [Ideal.ramificationIdx_tower (R := 𝓞 F) (q := q) (r := r.val)] at hone
  exact Nat.eq_one_of_dvd_one ⟨_, hone.symm⟩

lemma unramified_infinity_descends (F K L : Type) [Field F] [Field K] [Field L]
    [NumberField F] [NumberField K] [NumberField L] [Algebra F K] [Algebra K L]
    [Algebra F L] [IsScalarTower F K L] (p : InfinitePlace F)
    (h : InfinitePlace.IsUnramifiedIn L p) : InfinitePlace.IsUnramifiedIn K p := by
  intro w hw
  obtain ⟨u, rfl⟩ := InfinitePlace.comap_surjective (K := L) w
  apply InfinitePlace.IsUnramified.comap K
  apply h
  rwa [IsScalarTower.algebraMap_eq F K L, InfinitePlace.comap_comp]

open OMA.S_arxiv_2408_12441

lemma ramifiedPlaces_subset (F K L : Type) [Field F] [Field K] [Field L]
    [NumberField F] [NumberField K] [NumberField L] [Algebra F K] [Algebra K L]
    [Algebra F L] [IsScalarTower F K L] : ramifiedPlaces F K ⊆ ramifiedPlaces F L := by
  rintro (p | w) h
  · exact fun hu => h (unramified_prime_descends F K L p.asIdeal hu)
  · exact fun hu => h (unramified_infinity_descends F K L w hu)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2408_12441.main := by
  intro groups extensions F _ _ G _ _
  obtain ⟨N, quotient⟩ := groups G
  obtain ⟨n, hn, L, fL, nL, aL, hfin, hgal, ⟨e⟩, hram⟩ := extensions F N
  obtain ⟨H, ⟨iso⟩⟩ := quotient n hn
  let K := IntermediateField.fixedField (H.comap e.toMonoidHom)
  obtain ⟨aut⟩ := fixed_aut_normalizer (H.comap e.toMonoidHom)
  obtain ⟨transport⟩ := normalizer_quotient_transport e H
  have sub := ramifiedPlaces_subset F K L
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(aut.trans transport).trans iso⟩, fun _ hu _ hv => hram (sub hu) (sub hv)⟩

end OMA.R_arxiv_2408_12441_R1
