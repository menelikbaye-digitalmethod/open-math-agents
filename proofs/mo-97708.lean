import OMAStatements.S_mo_97708

open scoped NumberField
open NumberField Polynomial

namespace OMA.Mo97708Proof

private lemma pow_le_of_le {R : Type*} [CommRing R] (P : Ideal R) {m n : ℕ}
    (h : m ≤ n) : P ^ n ≤ P ^ m := by
  exact Ideal.pow_le_pow_right h

private lemma aeval_sub_mem {R : Type*} [CommRing R] (I : Ideal R) {x y : R}
    (h : x - y ∈ I) (f : ℤ[X]) : aeval x f - aeval y f ∈ I := by
  rw [← eval_map_algebraMap, ← eval_map_algebraMap]
  exact I.mem_of_dvd (Polynomial.sub_dvd_eval_sub x y _) h

private lemma prime_power_sup_span {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) [P.IsPrime] (hP : P ≠ ⊥) {t : R} (ht : t ∈ P)
    (ht2 : t ∉ P ^ 2) : ∀ n : ℕ, P ≤ Ideal.span {t} ⊔ P ^ n := by
  have htP : Ideal.span ({t} : Set R) ≤ P := Ideal.span_singleton_le_iff_mem _ |>.mpr ht
  have h₂ : Ideal.span ({t} : Set R) ⊔ P ^ 2 = P := by
    refine (Ideal.eq_prime_pow_of_succ_lt_of_le (i := 1) hP ?_ ?_).trans (pow_one P)
    · exact lt_of_le_of_ne le_sup_right fun he =>
        ht2 (he.symm ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self t))
    · rw [pow_one]
      exact sup_le htP (by rw [pow_two]; exact Ideal.mul_le_left)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      P = Ideal.span {t} ⊔ P ^ 2 := h₂.symm
      _ ≤ Ideal.span {t} ⊔ P * (Ideal.span {t} ⊔ P ^ n) :=
        sup_le_sup_left (by rw [pow_two]; exact Ideal.mul_mono le_rfl ih) _
      _ ≤ Ideal.span {t} ⊔ P ^ (n+1) := by
        rw [Ideal.mul_sup, pow_succ']
        exact sup_le le_sup_left (sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right)

private lemma approximate_by_polynomial {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) [P.IsPrime] (hP : P ≠ ⊥) (x : R) (f : ℤ[X])
    (hf : aeval x f ∈ P) (hf2 : aeval x f ∉ P ^ 2)
    (hres : ∀ y : R, ∃ g : ℤ[X], y - aeval x g ∈ P) :
    ∀ n : ℕ, ∀ y : R, ∃ g : ℤ[X], y - aeval x g ∈ P ^ n := by
  intro n
  induction n with
  | zero => intro y; exact ⟨0, by simp⟩
  | succ n ih =>
    intro y
    obtain ⟨g, hg⟩ := hres y
    obtain ⟨w, hw, r, hr, he⟩ := Submodule.mem_sup.mp
      (prime_power_sup_span P hP hf hf2 (n+1) hg)
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hw
    obtain ⟨k, hk⟩ := ih z
    refine ⟨g + f * k, ?_⟩
    have hmul : aeval x f * (z - aeval x k) ∈ P ^ (n+1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hf hk
    rw [map_add, map_mul]
    convert (P ^ (n+1)).add_mem hmul hr using 1
    linear_combination -he + hz

/-- Choose one element with a prescribed zero component and a generator in the
chosen prime-power quotients. -/
private lemma local_generator {L : Type*} [Field L] [NumberField L]
    (P : Ideal (𝓞 L)) [P.IsMaximal] (Q : Ideal (𝓞 L)) (hPQ : P ⊔ Q = ⊤) :
    ∃ x : 𝓞 L, x ∈ Q ∧ x ∉ P ∧
      ∀ n : ℕ, ∀ y : 𝓞 L, ∃ g : ℤ[X], y - aeval x g ∈ P ^ n := by
  classical
  let B := 𝓞 L
  have hP : P ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int P
  have := Ideal.finiteIndex hP
  have : Finite (B ⧸ P) := P.toAddSubgroup.finite_quotient_of_finiteIndex
  let _ := Fintype.ofFinite (B ⧸ P)
  let _ := Ideal.Quotient.field P
  let m := Ideal.Quotient.mk P
  let q := Fintype.card (B ⧸ P)
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (B ⧸ P)ˣ)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u : B ⧸ P)
  -- This polynomial vanishes on the residue field and has derivative -1 there.
  let f : ℤ[X] := X ^ q - X
  have hfa : aeval a f ∈ P := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change m (aeval a f) = 0
    rw [aeval_def, hom_eval₂, ha]
    simp only [f, eval₂_sub, eval₂_pow, eval₂_X]
    exact sub_eq_zero.mpr (FiniteField.pow_card (u : B ⧸ P))
  have hdfa : aeval a f.derivative ∉ P := by
    intro h
    have hh := Ideal.Quotient.eq_zero_iff_mem.mpr h
    change m (aeval a f.derivative) = 0 at hh
    rw [aeval_def, hom_eval₂, ha] at hh
    have hqc : (q : B ⧸ P) = 0 := FiniteField.cast_card_eq_zero (B ⧸ P)
    simp [f, derivative_X_pow, hqc] at hh
  obtain ⟨t, ht, ht2⟩ := P.exists_mem_pow_notMem_pow_succ hP
    (Ideal.IsMaximal.ne_top inferInstance) 1
  rw [pow_one] at ht
  -- Preserve the residue generator while making its polynomial value generate P locally.
  have h₁ : ∃ b : B, b - a ∈ P ∧ aeval b f ∉ P ^ 2 := by
    by_cases h : aeval a f ∈ P ^ 2
    · refine ⟨a + t, by simpa using ht, ?_⟩
      intro hh
      let m₂ := Ideal.Quotient.mk (P ^ 2)
      have htz : (m₂ t) ^ 2 = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.pow_mem_pow ht 2
      have he := f.aeval_add_of_sq_eq_zero (m₂ a) (m₂ t) htz
      rw [← map_add] at he
      simp only [show ∀ (v : B) (g : ℤ[X]), aeval (m₂ v) g = m₂ (aeval v g)
        from aeval_algHom_apply m₂.toIntAlgHom] at he
      rw [show m₂ (aeval (a + t) f) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hh,
        show m₂ (aeval a f) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h,
        zero_add, ← map_mul] at he
      have hmul : aeval a f.derivative * t ∈ P ^ 2 :=
        Ideal.Quotient.eq_zero_iff_mem.mp he.symm
      have hs : Ideal.span ({aeval a f.derivative} : Set B) ⊔ P ^ 2 = ⊤ :=
        Ideal.sup_pow_eq_top (sup_comm P _ ▸ (by
          by_contra hne
          have he := (show P.IsMaximal from inferInstance).eq_of_le hne le_sup_left
          exact hdfa (he ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) :
            P ⊔ Ideal.span {aeval a f.derivative} = ⊤))
      have hm : Ideal.span ({t} : Set B) * (Ideal.span {aeval a f.derivative} ⊔ P ^ 2) ≤ P ^ 2 := by
        rw [Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton]
        exact sup_le (Ideal.span_singleton_le_iff_mem _ |>.mpr (by simpa [mul_comm] using hmul))
          Ideal.mul_le_right
      rw [hs, ← Ideal.one_eq_top, mul_one] at hm
      exact ht2 (hm (Ideal.mem_span_singleton_self _))
    · exact ⟨a, by simp, h⟩
  obtain ⟨b, hba, hfb₂⟩ := h₁
  have hfb : aeval b f ∈ P := by
    simpa using P.add_mem (aeval_sub_mem P hba f) hfa
  obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp
    ((Ideal.eq_top_iff_one _).mp (Ideal.pow_sup_eq_top' (n := 2) hPQ))
  let x := s * b
  have hxQ : x ∈ Q := Q.mul_mem_right _ hs
  have hxb₂ : x - b ∈ P ^ 2 := by
    have he : x - b = -(r*b) := by unfold x; linear_combination congrArg (· * b) hrs
    rw [he]
    exact (P ^ 2).neg_mem ((P ^ 2).mul_mem_right _ hr)
  have hxb := pow_le_of_le P (by omega : 1 ≤ 2) hxb₂
  rw [pow_one] at hxb
  have hxa : x - a ∈ P := by
    simpa using P.add_mem hxb hba
  have hxres : m x = (u : B ⧸ P) :=
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hxa).trans ha
  have hxP : x ∉ P := fun h => Units.ne_zero u (hxres.symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr h))
  have hfx : aeval x f ∈ P := by
    simpa using P.add_mem (aeval_sub_mem P hxb f) hfb
  have hfx₂ : aeval x f ∉ P ^ 2 := by
    intro h
    exact hfb₂ (by simpa using (P ^ 2).sub_mem h (aeval_sub_mem (P ^ 2) hxb₂ f))
  refine ⟨x, hxQ, hxP, approximate_by_polynomial P hP x f hfx hfx₂ ?_⟩
  intro y
  by_cases hy : m y = 0
  · exact ⟨0, by simpa using Ideal.Quotient.eq_zero_iff_mem.mp hy⟩
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hu (Units.mk0 (m y) hy))
  refine ⟨X ^ k, (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp ?_⟩
  have hv := congrArg (fun v : (B ⧸ P)ˣ => (v : B ⧸ P)) hk
  change m y = m (aeval x (X ^ k : ℤ[X]))
  rw [map_pow, aeval_X, map_pow, hxres]
  exact hv.symm

/-- A finite module quotient detects when the conductor avoids the chosen prime. -/
private lemma conductor_avoids {L : Type*} [Field L] [NumberField L]
    (P : Ideal (𝓞 L)) [P.IsMaximal] :
    ∃ x c : 𝓞 L, c ∈ conductor ℤ x ∧ c ∉ P := by
  classical
  let B := 𝓞 L
  obtain ⟨p, _, _, hpP, hp, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  let I : Ideal B := Ideal.span {(p : B)}
  have hI : I ≠ ⊥ := by
    exact Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  obtain ⟨Q, hPQ, hIQ⟩ := Ideal.eq_prime_pow_mul_coprime hI P
  let e := (UniqueFactorizationMonoid.normalizedFactors I).count P
  change I = P ^ e * Q at hIQ
  have hIe : I = P ^ e ⊓ Q :=
    hIQ.trans (Ideal.mul_eq_inf_of_coprime (Ideal.pow_sup_eq_top' hPQ))
  obtain ⟨x, hxQ, hxP, hx⟩ := local_generator P Q hPQ
  let T := Algebra.adjoin ℤ ({x} : Set B)
  have eval_mem (f : ℤ[X]) : aeval x f ∈ T := Polynomial.aeval_mem_adjoin_singleton ℤ x
  let m := Ideal.Quotient.mk P
  let _ := Ideal.Quotient.field P
  have hmx : m x ≠ 0 := fun h => hxP (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (m x)⁻¹
  obtain ⟨g, hg⟩ := hx 1 z
  rw [pow_one] at hg
  have hg' : m (aeval x g) = (m x)⁻¹ :=
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hg).symm.trans hz
  let u : B := 1 - x * aeval x g
  have hu : u ∈ P := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change m u = 0
    simp [u, hg', hmx]
  -- This polynomial value is 1 modulo P^e and 0 modulo the complementary factor Q.
  let b : B := 1 - u ^ (e+1)
  have hbu : 1 - b = u ^ (e+1) := by unfold b; ring
  have hbP : 1 - b ∈ P := by
    rw [hbu, pow_succ]
    exact P.mul_mem_left _ hu
  have hbQ : b ∈ Q := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hxQ
    simp [b, u, hzero]
  have hbT : b ∈ T := by
    have hxT : x ∈ T := Algebra.self_mem_adjoin_singleton ℤ x
    exact T.sub_mem T.one_mem (T.pow_mem
      (T.sub_mem T.one_mem (T.mul_mem hxT (eval_mem g))) _)
  have hb (y : B) : ∃ w ∈ T, b * y - w ∈ I := by
    obtain ⟨f, hf⟩ := hx e y
    refine ⟨b * aeval x f, T.mul_mem hbT (eval_mem f), ?_⟩
    rw [← mul_sub, hIe]
    exact ⟨(P ^ e).mul_mem_left _ hf, Q.mul_mem_right _ hbQ⟩
  -- Modulo the chosen prime of T, the finite T-module B/T vanishes.
  let N : Submodule T B := LinearMap.range (Algebra.linearMap T B)
  let π : B →ₗ[T] B ⧸ N := N.mkQ
  have hπ (v : B) (hv : v ∈ T) : π v = 0 :=
    (Submodule.Quotient.mk_eq_zero N).mpr ⟨⟨v, hv⟩, rfl⟩
  let M : Submodule T (B ⧸ N) := ⊤
  let J : Ideal T := P.comap (algebraMap T B)
  have : Module.Finite T B := Module.Finite.of_restrictScalars_finite ℤ T B
  have : Module.Finite T (B ⧸ N) := Module.Finite.of_surjective π N.mkQ_surjective
  have hMN : M ≤ J • M := by
    intro v _
    obtain ⟨y, rfl⟩ := N.mkQ_surjective v
    obtain ⟨w, hw, hy⟩ := hb y
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hy
    let b₁ : T := ⟨1 - b, T.sub_mem T.one_mem hbT⟩
    let p₁ : T := p
    have hb₁ : b₁ ∈ J := hbP
    have hp₁ : p₁ ∈ J := by change (p : B) ∈ P; exact hpP
    have he : y = b₁ • y + p₁ • a + w := by
      change y = (1-b)*y + (p : B)*a + w
      linear_combination ha
    change π y ∈ J • M
    rw [he, map_add, map_add, π.map_smul, π.map_smul, hπ w hw, add_zero]
    exact (J • M).add_mem (Submodule.smul_mem_smul hb₁ (Submodule.mem_top : π y ∈ M))
      (Submodule.smul_mem_smul hp₁ (Submodule.mem_top : π a ∈ M))
  obtain ⟨c, hc, hcM⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    J M Module.Finite.fg_top hMN
  refine ⟨x, c, mem_conductor_iff.mpr (fun y => ?_), ?_⟩
  · have hh : π (c • y) = 0 := by
      rw [π.map_smul]
      exact hcM _ Submodule.mem_top
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero N).mp hh
    change (z : B) = (c : B) * y at hz
    rw [← hz]
    exact z.property
  · intro h
    have h' : (c : B) - 1 ∈ P := hc
    exact (show P.IsMaximal from inferInstance).ne_top
      ((Ideal.eq_top_iff_one _).mpr (by simpa using P.sub_mem h h'))


open OMA.S_mo_97708

private lemma adjoin_inclusion {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
    [Algebra A R] [Algebra B R] [Algebra A B] [IsScalarTower A B R] (x : R) :
    Algebra.adjoin A ({x} : Set R) ≤ (Algebra.adjoin B ({x} : Set R)).restrictScalars A := by
  apply Algebra.adjoin_le
  intro y hy
  change y ∈ Algebra.adjoin B ({x} : Set R)
  exact Algebra.subset_adjoin (R := B) hy

private lemma primitive_of_conductor {K L : Type*} [Field K] [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] {x c : 𝓞 L}
    (hc : c ∈ conductor ℤ x) (hcn : c ≠ 0) :
    Algebra.adjoin K {algebraMap (𝓞 L) L x} = ⊤ := by
  let F := IntermediateField.adjoin K {algebraMap (𝓞 L) L x}
  have hmap : (Algebra.adjoin ℤ ({x} : Set (𝓞 L))).map
      (Algebra.ofId (𝓞 L) L).toRingHom.toIntAlgHom ≤ F.toSubalgebra.restrictScalars ℤ := by
    rw [AlgHom.map_adjoin, Set.image_singleton]
    exact Algebra.adjoin_le fun y hy => IntermediateField.subset_adjoin _ _ hy
  have hInt (y : 𝓞 L) (hy : y ∈ Algebra.adjoin ℤ ({x} : Set (𝓞 L))) :
      algebraMap (𝓞 L) L y ∈ F :=
    hmap (Subalgebra.mem_map.mpr ⟨y, hy, rfl⟩)
  have hcF := hInt c (conductor_subset_adjoin hc)
  have hlift (y : 𝓞 L) : algebraMap (𝓞 L) L y ∈ F := by
    have h := F.div_mem (hInt (c*y) (mem_conductor_iff.mp hc y)) hcF
    rw [map_mul, mul_comm, mul_div_cancel_right₀ _ (map_ne_zero_iff _ (IsFractionRing.injective _ _)
      |>.mpr hcn)] at h
    exact h
  have hF : F = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 L)) y
    change y * algebraMap (𝓞 L) L (b : 𝓞 L) = algebraMap (𝓞 L) L a at h
    rw [← eq_div_iff (map_ne_zero_iff _ (IsFractionRing.injective _ _) |>.mpr
      (nonZeroDivisors.ne_zero b.property))] at h
    exact h.symm ▸ F.div_mem (hlift a) (hlift b)
  rw [← IntermediateField.adjoin_toSubalgebra]
  exact congrArg IntermediateField.toSubalgebra hF

/-- The primitive element identifies the nonidentity embeddings with the other roots. -/
private lemma derivative_product {K L E : Type*} [Field K] [Field L] [Field E]
    [NumberField K] [NumberField L] [Algebra K L] [Algebra L E] [Algebra K E]
    [IsScalarTower K L E] [IsGalois K E] [FiniteDimensional K L]
    (T : Finset (L →ₐ[K] E)) (hT : ∀ φ, φ ∈ T ↔ φ ≠ IsScalarTower.toAlgHom K L E)
    (x : 𝓞 L) (hx : Algebra.adjoin K {algebraMap (𝓞 L) L x} = ⊤) :
    algebraMap (𝓞 L) (𝓞 E) (aeval x (minpoly (𝓞 K) x).derivative) =
      ∏ φ ∈ T, (algebraMap (𝓞 L) (𝓞 E) x - RingOfIntegers.mapAlgHom φ x) := by
  classical
  let x₀ := algebraMap (𝓞 L) L x
  let j := IsScalarTower.toAlgHom K L E
  let p := (minpoly K x₀).map (algebraMap K E)
  have hInt : IsIntegral (𝓞 K) x := Algebra.IsIntegral.isIntegral x
  have hp : (minpoly (𝓞 K) x).map (algebraMap (𝓞 K) E) = p := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) K E, ← Polynomial.map_map,
      ← minpoly.isIntegrallyClosed_eq_field_fractions K L hInt]
  have hsplit : p.Splits := by
    have h := (inferInstance : Normal K E).splits (j x₀)
    rwa [minpoly.algHom_eq j j.injective] at h
  have hmonic : p.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral x₀)).map _
  have hnodup : p.roots.Nodup :=
    Polynomial.nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K x₀)
      (f := algebraMap K E))
  let pb := (Algebra.adjoin.powerBasis' (Algebra.IsIntegral.isIntegral (R := K) x₀)).map
    ((Subalgebra.equivOfEq _ _ hx).trans Subalgebra.topEquiv)
  have hgen : pb.gen = x₀ := by simp [pb]
  have hroot (φ : L →ₐ[K] E) : φ x₀ ∈ p.roots := by
    refine (Polynomial.mem_roots hmonic.ne_zero).mpr ?_
    change p.eval (φ x₀) = 0
    rw [show p.eval (φ x₀) = aeval (φ x₀) (minpoly K x₀) from eval_map_algebraMap ..,
      aeval_algHom_apply, minpoly.aeval, map_zero]
  have hinj : Function.Injective (fun φ : L →ₐ[K] E => φ x₀) := by
    intro φ ψ hh
    exact pb.algHom_ext (hgen.symm ▸ hh)
  have hRest : T.image (fun φ => φ x₀) = (p.roots.erase (j x₀)).toFinset := by
    ext z
    rw [Finset.mem_image, Multiset.mem_toFinset, hnodup.mem_erase_iff]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨fun he => (hT φ).mp hφ (hinj he), hroot φ⟩
    · rintro ⟨hn, hz⟩
      have hz' : aeval z (minpoly K pb.gen) = 0 := by
        rw [hgen, ← eval_map_algebraMap]
        exact (Polynomial.mem_roots hmonic.ne_zero).mp hz
      let φ := pb.lift z hz'
      have hφ : φ x₀ = z := by rw [← hgen]; exact pb.lift_gen z hz'
      exact ⟨φ, (hT φ).mpr (fun he => hn (hφ.symm.trans (congrArg (· x₀) he))), hφ⟩
  apply RingOfIntegers.ext
  push_cast
  change algebraMap (𝓞 L) E (aeval x (minpoly (𝓞 K) x).derivative) =
    ∏ φ ∈ T, (j x₀ - φ x₀)
  have : IsScalarTower (𝓞 K) (𝓞 L) E := IsScalarTower.of_algebraMap_eq fun y =>
    IsScalarTower.algebraMap_apply K L E (y : K)
  rw [← aeval_algebraMap_apply, ← eval_map_algebraMap, ← derivative_map, hp]
  change p.derivative.eval (j x₀) = _
  rw [hsplit.eval_root_derivative hmonic (hroot j)]
  change (Multiset.map (j x₀ - ·) (p.roots.erase (j x₀))).prod = _
  rw [← Multiset.dedup_eq_self.mpr (hnodup.erase (j x₀)), ← Multiset.toFinset_val, ← hRest]
  exact Finset.prod_image (fun _ _ _ _ e => hinj e)

private lemma le_of_maximal {R : Type*} [CommRing R] {I J : Ideal R}
    (h : ∀ (P : Ideal R) [P.IsMaximal], ∃ c : R, c ∉ P ∧ Ideal.span {c} * I ≤ J) :
    I ≤ J := by
  intro y hy
  by_contra hny
  let A := J.colon ({y} : Set R)
  have hA : A ≠ ⊤ := fun e => hny <| by
    have h₁ : (1 : R) ∈ A := e.symm ▸ Submodule.mem_top
    simpa using Submodule.mem_colon_singleton.mp h₁
  obtain ⟨P, hP, hAP⟩ := Ideal.exists_le_maximal A hA
  obtain ⟨c, hc, hcI⟩ := h P
  exact hc (hAP (Submodule.mem_colon_singleton.mpr (Ideal.span_singleton_mul_le_iff.mp hcI y hy)))

/-- Multiplying by a conductor element reduces each difference to a polynomial difference. -/
private lemma conductor_mul_difference {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] (f g : L →ₐ[K] E) {x c : 𝓞 L} (hc : c ∈ conductor ℤ x) :
    Ideal.span {RingOfIntegers.mapAlgHom f c} * differenceIdeal f g ≤
      Ideal.span {RingOfIntegers.mapAlgHom f x - RingOfIntegers.mapAlgHom g x} := by
  let f' := (RingOfIntegers.mapAlgHom f).toRingHom
  let g' := (RingOfIntegers.mapAlgHom g).toRingHom
  let I := Ideal.span ({f' x - g' x} : Set (𝓞 E))
  have hd (y : 𝓞 L) (hy : y ∈ Algebra.adjoin ℤ ({x} : Set (𝓞 L))) : f' y - g' y ∈ I := by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨p, rfl⟩ := hy
    change f' (aeval x p) - g' (aeval x p) ∈ I
    rw [← show aeval (f' x) p = f' (aeval x p) from aeval_algHom_apply f'.toIntAlgHom x p,
      ← show aeval (g' x) p = g' (aeval x p) from aeval_algHom_apply g'.toIntAlgHom x p]
    exact aeval_sub_mem I (Ideal.mem_span_singleton_self _) p
  change Ideal.span {f' c} * differenceIdeal f g ≤ I
  rw [Ideal.span_singleton_mul_le_iff]
  intro y hy
  have hle : differenceIdeal f g ≤ I.colon ({f' c} : Set (𝓞 E)) := by
    rw [differenceIdeal, Ideal.span_le]
    rintro _ ⟨z, rfl⟩
    apply Submodule.mem_colon_singleton.mpr
    change (f' z - g' z) * f' c ∈ I
    have he : (f' z - g' z) * f' c =
        (f' (c * z) - g' (c * z)) - g' z * (f' c - g' c) := by
      simp only [map_mul]
      ring
    rw [he]
    exact I.sub_mem (hd _ (mem_conductor_iff.mp hc z))
      (I.mul_mem_left _ (hd _ (conductor_subset_adjoin hc)))
  simpa [mul_comm] using Submodule.mem_colon_singleton.mp (hle hy)

private lemma tower_by_embeddings {K L E : Type*} [Field K] [Field L] [Field E]
    [NumberField K] [NumberField L] [NumberField E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E] [IsGalois K E]
    (T : Finset (L →ₐ[K] E)) (hT : ∀ φ, φ ∈ T ↔ φ ≠ IsScalarTower.toAlgHom K L E) :
    Ideal.map (algebraMap (𝓞 L) (𝓞 E)) (differentIdeal (𝓞 K) (𝓞 L)) =
      ∏ φ ∈ T, differenceIdeal (IsScalarTower.toAlgHom K L E) φ := by
  classical
  let A := 𝓞 K
  let B := 𝓞 L
  let C := 𝓞 E
  let j := IsScalarTower.toAlgHom K L E
  let i := algebraMap B C
  let D := Ideal.map i (differentIdeal A B)
  let J := ∏ φ ∈ T, differenceIdeal j φ
  change D = J
  -- At each prime the conductor element clears both inclusions of ideals.
  have step (P : Ideal C) [P.IsMaximal] :
      ∃ c : C, c ∉ P ∧ Ideal.span {c} * D ≤ J ∧ Ideal.span {c ^ T.card} * J ≤ D := by
    let Q := P.comap i
    have : Q.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
    obtain ⟨x, c, hc, hcn⟩ := conductor_avoids Q
    have hx := primitive_of_conductor (K := K) hc (fun e => hcn (e.symm ▸ Q.zero_mem))
    let d (φ : L →ₐ[K] E) := i x - RingOfIntegers.mapAlgHom φ x
    have hproduct : Ideal.map i (conductor A x) * D = ∏ φ ∈ T, Ideal.span {d φ} := by
      rw [← Ideal.map_mul, conductor_mul_differentIdeal A K L x hx,
        Ideal.map_span, Set.image_singleton, derivative_product T hT x hx]
      exact (Ideal.prod_span_singleton T d).symm
    have hcA : c ∈ conductor A x := mem_conductor_iff.mpr fun y =>
      adjoin_inclusion (A := ℤ) (B := A) x (mem_conductor_iff.mp hc y)
    refine ⟨i c, hcn, ?_, ?_⟩
    · calc
        Ideal.span {i c} * D ≤ Ideal.map i (conductor A x) * D :=
          Ideal.mul_mono ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem i hcA)) le_rfl
        _ = ∏ φ ∈ T, Ideal.span {d φ} := hproduct
        _ ≤ J := Finset.prod_le_prod' fun φ _ =>
          (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨x, rfl⟩)
    · calc
        Ideal.span {i c ^ T.card} * J =
            ∏ φ ∈ T, (Ideal.span {i c} * differenceIdeal j φ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Ideal.span_singleton_pow]
        _ ≤ ∏ φ ∈ T, Ideal.span {d φ} :=
          Finset.prod_le_prod' fun φ _ => conductor_mul_difference j φ hc
        _ = Ideal.map i (conductor A x) * D := hproduct.symm
        _ ≤ D := Ideal.mul_le_right
  apply le_antisymm
  · apply le_of_maximal
    intro P hP
    obtain ⟨c, hc, hcD, _⟩ := step P
    exact ⟨c, hc, hcD⟩
  · apply le_of_maximal
    intro P hP
    obtain ⟨c, hc, _, hcJ⟩ := step P
    exact ⟨c ^ T.card, fun h => hc ((inferInstance : P.IsPrime).mem_of_pow_mem _ h), hcJ⟩

private lemma coset_eq_iff_restriction {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    (σ τ : E ≃ₐ[K] E) :
    leftCoset K L E σ = leftCoset K L E τ ↔
      restrictEmbedding K L E σ = restrictEmbedding K L E τ := by
  rw [show leftCoset K L E σ = leftCoset K L E τ ↔ σ⁻¹ * τ ∈ fixingGroup K L E
    from QuotientGroup.eq, fixingGroup, IntermediateField.mem_fixingSubgroup_iff]
  let j := IsScalarTower.toAlgHom K L E
  constructor
  · intro h
    apply AlgHom.ext
    intro x
    have he := h (j x) (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)
    change σ.symm (τ (j x)) = j x at he
    exact (σ.symm_apply_eq.mp he).symm
  · intro h y hy
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.mp hy
    change σ.symm (τ (j x)) = j x
    apply σ.symm_apply_eq.mpr
    exact (congrArg (fun φ : L →ₐ[K] E => φ x) h).symm

private lemma restrictEmbedding_surj {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E] [Normal K E] :
    Function.Surjective (restrictEmbedding K L E) := by
  intro φ
  let ψ := φ.liftNormal E
  let σ := AlgEquiv.ofBijective ψ (AlgHom.normal_bijective K E E ψ)
  refine ⟨σ, AlgHom.ext fun x => ?_⟩
  change ψ (algebraMap L E x) = φ x
  simp [ψ]

private lemma tower_by_cosets {K L E : Type*} [Field K] [Field L] [Field E]
    [NumberField K] [NumberField L] [NumberField E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E] [IsGalois K E]
    (S : Finset (E ≃ₐ[K] E))
    (hS : Set.BijOn (leftCoset K L E) (↑S : Set (E ≃ₐ[K] E))
      {c | c ≠ leftCoset K L E 1}) :
    Ideal.map (algebraMap (𝓞 L) (𝓞 E)) (differentIdeal (𝓞 K) (𝓞 L)) =
      ∏ σ ∈ S, differenceIdeal (IsScalarTower.toAlgHom K L E)
        (restrictEmbedding K L E σ) := by
  classical
  let j := IsScalarTower.toAlgHom K L E
  let r := restrictEmbedding K L E
  let T := S.image r
  have hr₁ : r 1 = j := by rfl
  have hT (φ : L →ₐ[K] E) : φ ∈ T ↔ φ ≠ j := by
    change φ ∈ S.image r ↔ φ ≠ j
    rw [Finset.mem_image]
    constructor
    · rintro ⟨σ, hσ, rfl⟩ h
      exact hS.mapsTo hσ ((coset_eq_iff_restriction σ 1).mpr (h.trans hr₁.symm))
    · intro hφ
      obtain ⟨τ, rfl⟩ := restrictEmbedding_surj (K := K) (L := L) (E := E) φ
      have ht : leftCoset K L E τ ≠ leftCoset K L E 1 := fun he =>
        hφ (((coset_eq_iff_restriction τ 1).mp he).trans hr₁)
      obtain ⟨σ, hσ, he⟩ := hS.surjOn ht
      exact ⟨σ, hσ, (coset_eq_iff_restriction σ τ).mp he⟩
  rw [tower_by_embeddings T hT]
  exact Finset.prod_image fun σ hσ τ hτ h =>
    hS.injOn hσ hτ ((coset_eq_iff_restriction σ τ).mpr h)

private lemma galois_specialization {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L] :
    differentIdeal (𝓞 K) (𝓞 L) = galoisProduct K L := by
  classical
  let _ := Fintype.ofFinite (L ≃ₐ[K] L)
  let S : Finset (L ≃ₐ[K] L) := Finset.univ.erase 1
  let T := S.image (fun σ => σ.toAlgHom)
  have hT (φ : L →ₐ[K] L) : φ ∈ T ↔ φ ≠ IsScalarTower.toAlgHom K L L := by
    change φ ∈ S.image (fun σ => σ.toAlgHom) ↔ φ ≠ AlgHom.id K L
    rw [Finset.mem_image]
    constructor
    · rintro ⟨σ, hσ, rfl⟩ h
      exact (Finset.mem_erase.mp hσ).1
        (AlgEquiv.ext (fun x => congrArg (fun f : L →ₐ[K] L => f x) h))
    · intro h
      let σ := AlgEquiv.ofBijective φ (AlgHom.normal_bijective K L L φ)
      refine ⟨σ, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
      intro he
      exact h (congrArg AlgEquiv.toAlgHom he)
  have ht := tower_by_embeddings T hT
  change Ideal.map (RingHom.id (𝓞 L)) (differentIdeal (𝓞 K) (𝓞 L)) =
    ∏ φ ∈ T, differenceIdeal (AlgHom.id K L) φ at ht
  rw [Ideal.map_id] at ht
  rw [ht]
  exact Finset.prod_image fun σ _ τ _ h =>
    AlgEquiv.ext fun x => congrArg (fun f : L →ₐ[K] L => f x) h

end OMA.Mo97708Proof

open OMA.Mo97708Proof in
theorem OMA.solution : type_of% @OMA.S_mo_97708.main := by
  constructor
  · intro K L E _ _ _ _ _ _ _ _ _ _ _ S hS
    exact tower_by_cosets S hS
  · intro K L _ _ _ _ _ _
    exact galois_specialization
