import OMAReductions.R_arxiv_2107_02037_R1

namespace OMA.P_arxiv_2107_02037_R1_H1

open OMA.S_arxiv_2107_02037 OMA.R_arxiv_2107_02037_R1 Polynomial

open scoped Classical

section CharTheory

variable {K : Type} [Field K]

lemma isUnit_mk_iff {F A : K[X]} : IsUnit (AdjoinRoot.mk F A) ↔ IsCoprime A F := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨B, hB⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot F)
    have h1 : AdjoinRoot.mk F (A * B) = AdjoinRoot.mk F 1 := by
      rw [map_mul, ← hu, hB, Units.mul_inv, map_one]
    obtain ⟨C, hC⟩ := AdjoinRoot.mk_eq_mk.1 h1
    exact ⟨B, -C, by linear_combination hC⟩
  · rintro ⟨u, v, h⟩
    have h1 : AdjoinRoot.mk F (A * u) = AdjoinRoot.mk F 1 :=
      AdjoinRoot.mk_eq_mk.2 ⟨-v, by linear_combination h⟩
    exact isUnit_iff_exists_inv.2 ⟨AdjoinRoot.mk F u, by rw [← map_mul, h1, map_one]⟩

noncomputable def red {F R : K[X]} (h : F ∣ R) : AdjoinRoot R →+* AdjoinRoot F :=
  AdjoinRoot.lift (AdjoinRoot.of F) (AdjoinRoot.root F) (by
    rw [← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact h)

lemma red_mk {F R : K[X]} (h : F ∣ R) (A : K[X]) :
    red h (AdjoinRoot.mk R A) = AdjoinRoot.mk F A := by
  rw [red, AdjoinRoot.lift_mk, ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq]

noncomputable def pull {F R : K[X]} (h : F ∣ R) (ψ : MulChar (AdjoinRoot F) ℂ) :
    MulChar (AdjoinRoot R) ℂ :=
  MulChar.ofUnitHom (ψ.toUnitHom.comp (Units.map (red h).toMonoidHom))

lemma pull_mk {F R : K[X]} (h : F ∣ R) (ψ : MulChar (AdjoinRoot F) ℂ) (A : K[X]) :
    pull h ψ (AdjoinRoot.mk R A) = if IsCoprime A R then ψ (AdjoinRoot.mk F A) else 0 := by
  split_ifs with hA
  · have hu := isUnit_mk_iff.2 hA
    rw [← hu.unit_spec, pull, MulChar.ofUnitHom_coe]
    simp [Units.coe_map, red_mk]
  · exact MulChar.map_nonunit _ (mt isUnit_mk_iff.1 hA)

lemma mem_primeDivisors {R P : K[X]} (h : P ∈ primeDivisors R) :
    P ∈ UniqueFactorizationMonoid.normalizedFactors R := Multiset.mem_toFinset.1 h

lemma monic_of_mem_primeDivisors {R P : K[X]} (h : P ∈ primeDivisors R) : P.Monic :=
  monic_of_mem_normalizedFactors (mem_primeDivisors h)

lemma dvd_of_mem_primeDivisors {R P : K[X]} (h : P ∈ primeDivisors R) : P ∣ R :=
  UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (mem_primeDivisors h)

lemma isCoprime_of_forall {R X : K[X]} (hR : R ≠ 0)
    (H : ∀ P ∈ primeDivisors R, ¬ P ∣ X) : IsCoprime X R := by
  apply isCoprime_of_irreducible_dvd (fun h0 => hR h0.2)
  intro Q hQ hQX hQR
  obtain ⟨P, hP, hQP⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hR hQ hQR
  exact H P (Multiset.mem_toFinset.2 hP) (hQP.symm.dvd.trans hQX)

lemma not_dvd_of_isCoprime {R X P : K[X]} (hX : IsCoprime X R) (hP : P ∈ primeDivisors R) :
    ¬ P ∣ X := fun h =>
  (irreducible_of_mem_primeDivisors hP).not_isUnit (hX.isUnit_of_dvd' h (dvd_of_mem_primeDivisors hP))

lemma exists_coprime_lift {F R : K[X]} (hR : R ≠ 0) {A : K[X]} (hA : IsCoprime A F) :
    ∃ t : K[X], IsCoprime (A + F * t) R := by
  refine ⟨∏ P ∈ (primeDivisors R).filter (fun P => ¬ P ∣ A), P, isCoprime_of_forall hR ?_⟩
  intro P hP hPX
  have hPirr := irreducible_of_mem_primeDivisors hP
  by_cases hPF : P ∣ F
  · have : P ∣ A := (dvd_add_left (dvd_mul_of_dvd_left hPF _)).1 hPX
    exact hPirr.not_isUnit (hA.isUnit_of_dvd' this hPF)
  · by_cases hPA : P ∣ A
    · have hFt := (dvd_add_right hPA).1 hPX
      rcases hPirr.prime.dvd_or_dvd hFt with h1 | h1
      · exact hPF h1
      · obtain ⟨P', hP', hPP'⟩ := (Prime.dvd_finsetProd_iff hPirr.prime _).1 h1
        rw [Finset.mem_filter] at hP'
        have hass := hPirr.associated_of_dvd (irreducible_of_mem_primeDivisors hP'.1) hPP'
        exact hP'.2 (hass.symm.dvd.trans hPA)
    · have hPt : P ∣ ∏ P ∈ (primeDivisors R).filter (fun P => ¬ P ∣ A), P :=
        Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hP, hPA⟩)
      exact hPA ((dvd_add_left (dvd_mul_of_dvd_right hPt F)).1 hPX)

lemma units_map_red_surjective {F R : K[X]} (hR : R ≠ 0) (h : F ∣ R) :
    Function.Surjective (Units.map (red h).toMonoidHom) := by
  intro v
  obtain ⟨A, hA⟩ := AdjoinRoot.mk_surjective (v : AdjoinRoot F)
  have hAc : IsCoprime A F := isUnit_mk_iff.1 (hA ▸ v.isUnit)
  obtain ⟨t, ht⟩ := exists_coprime_lift hR hAc
  refine ⟨(isUnit_mk_iff.2 ht).unit, Units.ext ?_⟩
  simp [Units.coe_map, red_mk, AdjoinRoot.mk_self, hA]

lemma pull_injective {F R : K[X]} (hR : R ≠ 0) (h : F ∣ R) : Function.Injective (pull h) := by
  intro ψ ψ' hψ
  refine MulChar.ext fun v => ?_
  obtain ⟨u, rfl⟩ := units_map_red_surjective hR h v
  have := congrArg (fun χ : MulChar (AdjoinRoot R) ℂ => χ (u : AdjoinRoot R)) hψ
  simpa [pull, MulChar.ofUnitHom_coe, MulChar.coe_toUnitHom] using this

def Triv {R : K[X]} (χ : MulChar (AdjoinRoot R) ℂ) (G : K[X]) : Prop :=
  ∀ A : K[X], IsCoprime A R → G ∣ A - 1 → χ (AdjoinRoot.mk R A) = 1

lemma triv_pull {F R : K[X]} (h : F ∣ R) (ψ : MulChar (AdjoinRoot F) ℂ) : Triv (pull h ψ) F := by
  intro A hA hFA
  rw [pull_mk, if_pos hA]
  have : AdjoinRoot.mk F A = 1 := by
    rw [← map_one (AdjoinRoot.mk F)]
    exact AdjoinRoot.mk_eq_mk.2 hFA
  rw [this, map_one]

lemma triv_mono {R G G' : K[X]} {χ : MulChar (AdjoinRoot R) ℂ} (hG : G ∣ G') (h : Triv χ G) :
    Triv χ G' := fun A hA hGA => h A hA (hG.trans hGA)

lemma exists_pull_of_triv {F R : K[X]} (hR : R ≠ 0) (h : F ∣ R) {χ : MulChar (AdjoinRoot R) ℂ}
    (ht : Triv χ F) : ∃ ψ, pull h ψ = χ := by
  set f := Units.map (red h).toMonoidHom with hf
  have hsurj := units_map_red_surjective hR h
  have hker : f.ker ≤ χ.toUnitHom.ker := by
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    obtain ⟨A, hA⟩ := AdjoinRoot.mk_surjective (u : AdjoinRoot R)
    have hAc : IsCoprime A R := isUnit_mk_iff.1 (hA ▸ u.isUnit)
    have h1 : AdjoinRoot.mk F A = 1 := by
      have := congrArg Units.val hu
      simpa [hf, Units.coe_map, ← hA, red_mk] using this
    have hFA : F ∣ A - 1 := by
      rw [← map_one (AdjoinRoot.mk F)] at h1
      exact AdjoinRoot.mk_eq_mk.1 h1
    apply Units.ext
    rw [MulChar.coe_toUnitHom, ← hA, ht A hAc hFA, Units.val_one]
  refine ⟨MulChar.ofUnitHom (f.liftOfSurjective hsurj ⟨χ.toUnitHom, hker⟩), MulChar.ext fun u => ?_⟩
  have : f u = Units.map (red h).toMonoidHom u := rfl
  rw [pull, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulChar.coe_toUnitHom,
    MulChar.ofUnitHom_coe, ← this, MonoidHom.liftOfRightInverse_comp_apply, MulChar.coe_toUnitHom]

lemma isCoprime_of_mem_primeDivisors {R P Q : K[X]} (hP : P ∈ primeDivisors R)
    (hQ : Q ∈ primeDivisors R) (hPQ : P ≠ Q) : IsCoprime P Q := by
  rw [Irreducible.coprime_iff_not_dvd (irreducible_of_mem_primeDivisors hP)]
  intro hdvd
  apply hPQ
  have hass := (irreducible_of_mem_primeDivisors hP).associated_of_dvd
    (irreducible_of_mem_primeDivisors hQ) hdvd
  exact eq_of_monic_of_associated (monic_of_mem_primeDivisors hP) (monic_of_mem_primeDivisors hQ) hass

lemma isCoprime_prod_of_not_mem {R P : K[X]} {s : Finset K[X]} (hs : s ⊆ primeDivisors R)
    (hP : P ∈ primeDivisors R) (hPs : P ∉ s) : IsCoprime (∏ Q ∈ s, Q) P := by
  refine IsCoprime.prod_left fun Q hQ => (isCoprime_of_mem_primeDivisors (hs hQ) hP ?_)
  rintro rfl
  exact hPs hQ

lemma triv_decomp {R : K[X]} (hR : R ≠ 0) (χ : MulChar (AdjoinRoot R) ℂ) (s : Finset K[X])
    (hs : s ⊆ primeDivisors R) :
    ∀ M : K[X], M * ∏ P ∈ s, P = R → (∀ P ∈ s, ∀ G : K[X], G * P = R → Triv χ G) → Triv χ M := by
  induction s using Finset.induction_on with
  | empty =>
    intro M hM _ A _ hMA
    rw [Finset.prod_empty, mul_one] at hM
    subst hM
    have : AdjoinRoot.mk M A = 1 := by
      rw [← map_one (AdjoinRoot.mk M)]
      exact AdjoinRoot.mk_eq_mk.2 hMA
    rw [this, map_one]
  | insert P s₀ hPs ih =>
    intro M hM hT A hA hMA
    have hs₀ : s₀ ⊆ primeDivisors R := fun Q hQ => hs (Finset.mem_insert_of_mem hQ)
    have hP : P ∈ primeDivisors R := hs (Finset.mem_insert_self P s₀)
    rw [Finset.prod_insert hPs] at hM
    obtain ⟨t, ht⟩ := hMA
    obtain ⟨α, β, hαβ⟩ := isCoprime_prod_of_not_mem hs₀ hP hPs
    set E₀ := ∏ Q ∈ s₀, Q
    have hvw : R ∣ (1 + M * E₀ * (α * t)) * (1 + M * P * (β * t)) - A := ⟨M * α * β * t ^ 2, by
      rw [← hM]
      linear_combination (M * t) * hαβ - ht⟩
    have hcop : IsCoprime ((1 + M * E₀ * (α * t)) * (1 + M * P * (β * t))) R := by
      obtain ⟨c, hc⟩ := hvw
      have : (1 + M * E₀ * (α * t)) * (1 + M * P * (β * t)) = A + R * c := by
        linear_combination hc
      rw [this]
      exact hA.add_mul_left_left c
    have hv : χ (AdjoinRoot.mk R (1 + M * E₀ * (α * t))) = 1 :=
      hT P (Finset.mem_insert_self P s₀) (M * E₀) (by rw [← hM]; ring) _ hcop.of_mul_left_left
        ⟨α * t, by ring⟩
    have hw : χ (AdjoinRoot.mk R (1 + M * P * (β * t))) = 1 :=
      ih hs₀ (M * P) (by rw [← hM]; ring)
        (fun Q hQ G hG => hT Q (Finset.mem_insert_of_mem hQ) G hG) _ hcop.of_mul_left_right
        ⟨β * t, by ring⟩
    have heq : AdjoinRoot.mk R A =
        AdjoinRoot.mk R ((1 + M * E₀ * (α * t)) * (1 + M * P * (β * t))) := AdjoinRoot.mk_eq_mk.2 (by
      obtain ⟨c, hc⟩ := hvw
      exact ⟨-c, by linear_combination -hc⟩)
    rw [heq, map_mul, map_mul, hv, hw, mul_one]

end CharTheory

section Prim

variable {K : Type} [Field K]

lemma divByMonic_mul_eq {R P : K[X]} (hP : P.Monic) (h : P ∣ R) : (R /ₘ P) * P = R := by
  have := modByMonic_add_div R P
  rw [(modByMonic_eq_zero_iff_dvd hP).2 h, zero_add] at this
  rw [mul_comm]
  exact this

lemma monic_divByMonic_of_dvd {R P : K[X]} (hR : R.Monic) (hP : P.Monic) (h : P ∣ R) :
    (R /ₘ P).Monic := by
  have h1 : (R /ₘ P * P).Monic := by rw [divByMonic_mul_eq hP h]; exact hR
  exact hP.of_mul_monic_right h1

lemma divByMonic_eq_of_mul_eq {R P G : K[X]} (hP : P.Monic) (h : G * P = R) : R /ₘ P = G := by
  rw [← h, mul_comm]
  exact mul_divByMonic_cancel_left G hP

lemma prod_dvd_of_subset {R : K[X]} {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    ∏ P ∈ s, P ∣ R := by
  refine Finset.prod_dvd_of_coprime ?_ fun P hP => dvd_of_mem_primeDivisors (hs hP)
  intro P hP Q hQ hPQ
  exact isCoprime_of_mem_primeDivisors (hs hP) (hs hQ) hPQ

lemma monic_prod_primes {R : K[X]} (s : Finset K[X]) (hs : s ⊆ primeDivisors R) :
    (∏ P ∈ s, P).Monic :=
  monic_prod_of_monic _ _ fun _ hP => monic_of_mem_primeDivisors (hs hP)

lemma isPrimitive_iff {R : K[X]} (hR : R.Monic) (χ : MulChar (AdjoinRoot R) ℂ) :
    S_arxiv_2107_02037.IsPrimitive χ ↔ ∀ P ∈ primeDivisors R, ¬ Triv χ (R /ₘ P) := by
  constructor
  · intro hprim P hP htriv
    have hPm := monic_of_mem_primeDivisors hP
    have hPR := dvd_of_mem_primeDivisors hP
    have hdvd : R /ₘ P ∣ R := ⟨P, (divByMonic_mul_eq hPm hPR).symm⟩
    obtain ⟨ψ, hψ⟩ := exists_pull_of_triv hR.ne_zero hdvd htriv
    apply hprim
    refine ⟨R /ₘ P, monic_divByMonic_of_dvd hR hPm hPR, ?_, hdvd, ψ, fun A hA => ?_⟩
    · rw [natDegree_divByMonic R hPm]
      have := (irreducible_of_mem_primeDivisors hP).natDegree_pos
      have := natDegree_le_of_dvd hPR hR.ne_zero
      omega
    · rw [← hψ, pull_mk, if_pos hA]
  · rintro h ⟨S, hSm, hSdeg, ⟨Q, hQ⟩, χ₁, hχ₁⟩
    have hQ0 : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ
      exact hR.ne_zero hQ
    have hQu : ¬ IsUnit Q := by
      intro hu
      have := natDegree_eq_zero_of_isUnit hu
      rw [hQ, natDegree_mul hSm.ne_zero hQ0, this, add_zero] at hSdeg
      exact lt_irrefl _ hSdeg
    obtain ⟨P₀, hP₀, hP₀Q⟩ := WfDvdMonoid.exists_irreducible_factor hQu hQ0
    obtain ⟨P, hP, hass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hR.ne_zero hP₀
      (hP₀Q.trans ⟨S, by rw [hQ]; ring⟩)
    obtain ⟨Q', hQ'⟩ := hass.symm.dvd.trans hP₀Q
    have hPmem : P ∈ primeDivisors R := Multiset.mem_toFinset.2 hP
    apply h P hPmem
    intro A hA hdiv
    have hRP : R /ₘ P = S * Q' :=
      divByMonic_eq_of_mul_eq (monic_of_mem_primeDivisors hPmem) (by rw [hQ, hQ']; ring)
    rw [hRP] at hdiv
    have hSA : S ∣ A - 1 := (dvd_mul_right S Q').trans hdiv
    rw [hχ₁ A hA]
    have : AdjoinRoot.mk S A = 1 := by
      rw [← map_one (AdjoinRoot.mk S)]
      exact AdjoinRoot.mk_eq_mk.2 hSA
    rw [this, map_one]

lemma triv_prod_iff {R : K[X]} (hR : R.Monic) (χ : MulChar (AdjoinRoot R) ℂ) {s : Finset K[X]}
    (hs : s ⊆ primeDivisors R) :
    Triv χ (R /ₘ ∏ P ∈ s, P) ↔ ∀ P ∈ s, Triv χ (R /ₘ P) := by
  have hE := monic_prod_primes s hs
  have hER := divByMonic_mul_eq hE (prod_dvd_of_subset hs)
  constructor
  · intro ht P hP
    refine triv_mono ⟨∏ Q ∈ s.erase P, Q, ?_⟩ ht
    refine divByMonic_eq_of_mul_eq (monic_of_mem_primeDivisors (hs hP)) ?_
    rw [mul_assoc, Finset.prod_erase_mul _ _ hP]
    exact hER
  · intro ht
    refine triv_decomp hR.ne_zero χ s hs _ hER fun P hP G hG => ?_
    have := divByMonic_eq_of_mul_eq (monic_of_mem_primeDivisors (hs hP)) hG
    rw [← this]
    exact ht P hP

lemma indicator_prim {R : K[X]} (hR : R.Monic) (χ : MulChar (AdjoinRoot R) ℂ) :
    (if S_arxiv_2107_02037.IsPrimitive χ then (1 : ℝ) else 0) =
      ∑ s ∈ (primeDivisors R).powerset, (-1 : ℝ) ^ s.card *
        (if Triv χ (R /ₘ ∏ P ∈ s, P) then 1 else 0) := by
  have h1 : (if S_arxiv_2107_02037.IsPrimitive χ then (1 : ℝ) else 0) =
      ∏ P ∈ primeDivisors R, (-(if Triv χ (R /ₘ P) then (1 : ℝ) else 0) + 1) := by
    have : ∀ P ∈ primeDivisors R, (-(if Triv χ (R /ₘ P) then (1 : ℝ) else 0) + 1) =
        if ¬ Triv χ (R /ₘ P) then 1 else 0 := by
      intro _ _
      split_ifs <;> simp_all
    rw [Finset.prod_congr rfl this, Finset.prod_boole]
    exact if_congr (isPrimitive_iff hR χ) rfl rfl
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_boole]
  congr 1
  exact if_congr (triv_prod_iff hR χ (Finset.mem_powerset.1 hs)).symm rfl rfl

lemma sum_prim_eq {R : K[X]} (hR : R.Monic) [Fintype (MulChar (AdjoinRoot R) ℂ)]
    (g : MulChar (AdjoinRoot R) ℂ → ℝ) :
    ∑ χ ∈ Finset.univ.filter (fun χ => S_arxiv_2107_02037.IsPrimitive χ), g χ =
      ∑ s ∈ (primeDivisors R).powerset, (-1 : ℝ) ^ s.card *
        ∑ χ ∈ Finset.univ.filter (fun χ => Triv χ (R /ₘ ∏ P ∈ s, P)), g χ := by
  rw [Finset.sum_filter]
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ _ => ?_
  have := congrArg (· * g χ) (indicator_prim hR χ)
  simp only [Finset.sum_mul] at this
  rw [ite_mul, one_mul, zero_mul] at this
  rw [this]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

lemma sum_triv_eq {R F : K[X]} (hR : R ≠ 0) (h : F ∣ R) [Fintype (MulChar (AdjoinRoot R) ℂ)]
    [Fintype (MulChar (AdjoinRoot F) ℂ)] (g : MulChar (AdjoinRoot R) ℂ → ℝ) :
    ∑ χ ∈ Finset.univ.filter (fun χ => Triv χ F), g χ = ∑ ψ, g (pull h ψ) := by
  have himg : Finset.univ.filter (fun χ => Triv χ F) = Finset.univ.image (pull h) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ht
      exact exists_pull_of_triv hR h ht
    · rintro ⟨ψ, rfl⟩
      exact triv_pull h ψ
  rw [himg, Finset.sum_image fun ψ _ ψ' _ hψ => pull_injective hR h hψ]

end Prim

section Orth

variable {K : Type} [Field K]

lemma sum_mulChar_eq {M : Type*} [CommRing M] [Finite M] [Fintype (MulChar M ℂ)] (a : M) :
    ∑ ψ : MulChar M ℂ, ψ a = if a = 1 then (Nat.card Mˣ : ℂ) else 0 := by
  have : NeZero ((Monoid.exponent Mˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  split_ifs with ha
  · rw [ha]
    simp only [MulChar.map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity]
  · obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity M ℂ ha
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun χ' => rfl

lemma sum_mulChar_mul_star {M : Type*} [CommRing M] [Finite M] [Fintype (MulChar M ℂ)] {a b : M}
    (hb : IsUnit b) :
    ∑ ψ : MulChar M ℂ, ψ a * star (ψ b) = if a = b then (Nat.card Mˣ : ℂ) else 0 := by
  have : ∀ ψ : MulChar M ℂ, ψ a * star (ψ b) = ψ (a * Ring.inverse b) := by
    intro ψ
    rw [MulChar.star_apply', MulChar.inv_apply, map_mul]
  simp_rw [this]
  rw [sum_mulChar_eq]
  congr 1
  apply propext
  constructor
  · intro h
    have := congrArg (· * b) h
    simp only [one_mul, mul_assoc, Ring.inverse_mul_cancel _ hb, mul_one] at this
    exact this
  · rintro rfl
    exact Ring.mul_inverse_cancel _ hb

lemma sum_norm_sq {M : Type*} [CommRing M] [Finite M] [Fintype (MulChar M ℂ)] {ι : Type*}
    (S : Finset ι) (c : ι → ℝ) (a : ι → M) (ha : ∀ i ∈ S, IsUnit (a i)) :
    ∑ ψ : MulChar M ℂ, ‖∑ i ∈ S, (c i : ℂ) * ψ (a i)‖ ^ 2 =
      (Nat.card Mˣ : ℝ) * ∑ i ∈ S, ∑ j ∈ S, if a i = a j then c i * c j else 0 := by
  have key : ∀ ψ : MulChar M ℂ, ((‖∑ i ∈ S, (c i : ℂ) * ψ (a i)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, ((c i * c j : ℝ) : ℂ) * (ψ (a i) * star (ψ (a j))) := by
    intro ψ
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal, starRingEnd_apply]
    push_cast
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [key]
  rw [Finset.sum_comm]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.mul_sum, sum_mulChar_mul_star (ha j hj)]
  split_ifs <;> push_cast <;> ring

end Orth

section Moment

variable {K : Type} [Field K] [Fintype K]

noncomputable def wt (K : Type) [Field K] [Fintype K] (A : K[X]) : ℝ :=
  ((Real.sqrt (Fintype.card K)) ^ A.natDegree)⁻¹

noncomputable def Mon (K : Type) [Field K] [Fintype K] (m : ℕ) : Finset K[X] :=
  (Finset.range m).biUnion (monicOfDegree K)

noncomputable def Cop (R : K[X]) : Finset K[X] :=
  (Mon K R.natDegree).filter (fun A => IsCoprime A R)

noncomputable def T (R F : K[X]) : ℝ :=
  ∑ A ∈ Cop R, ∑ B ∈ Cop R,
    if AdjoinRoot.mk F A = AdjoinRoot.mk F B then wt K A * wt K B else 0

lemma mem_Mon {m : ℕ} {A : K[X]} : A ∈ Mon K m ↔ A.Monic ∧ A.natDegree < m := by
  rw [Mon, Finset.mem_biUnion]
  constructor
  · rintro ⟨n, hn, hA⟩
    obtain ⟨h1, h2⟩ := mem_monicOfDegree.1 hA
    exact ⟨h1, h2 ▸ Finset.mem_range.1 hn⟩
  · rintro ⟨h1, h2⟩
    exact ⟨A.natDegree, Finset.mem_range.2 h2, mem_monicOfDegree.2 ⟨h1, rfl⟩⟩

lemma sum_Mon {M : Type*} [AddCommMonoid M] (m : ℕ) (f : K[X] → M) :
    ∑ A ∈ Mon K m, f A = ∑ n ∈ Finset.range m, ∑ A ∈ monicOfDegree K n, f A := by
  rw [Mon, Finset.sum_biUnion]
  intro a _ b _ hab
  refine Finset.disjoint_left.2 fun A ha hb => hab ?_
  rw [← (mem_monicOfDegree.1 ha).2, (mem_monicOfDegree.1 hb).2]

lemma finite_adjoinRoot {F : K[X]} (hF : F.Monic) : Finite (AdjoinRoot F) := by
  have := (AdjoinRoot.powerBasis' hF).finite
  exact Module.finite_of_finite K

lemma Lhalf_pull {F R : K[X]} (h : F ∣ R) (ψ : MulChar (AdjoinRoot F) ℂ) :
    Lhalf (pull h ψ) = ∑ A ∈ Cop R, (wt K A : ℂ) * ψ (AdjoinRoot.mk F A) := by
  rw [Lhalf, Cop, Finset.sum_filter, sum_Mon]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun A hA => ?_
  rw [pull_mk]
  split_ifs
  · rw [wt, (mem_monicOfDegree.1 hA).2]
    push_cast
    ring
  · simp

omit [Fintype K] in
lemma finsum_prim {R : K[X]} [Fintype (MulChar (AdjoinRoot R) ℂ)] (g : DirichletChar R → ℝ) :
    ∑ᶠ (χ : DirichletChar R) (_ : S_arxiv_2107_02037.IsPrimitive χ), g χ =
      ∑ χ ∈ Finset.univ.filter (fun χ => S_arxiv_2107_02037.IsPrimitive χ), g χ := by
  rw [Finset.sum_filter, ← finsum_eq_sum_of_fintype]
  exact finsum_congr fun χ => finsum_eq_if

omit [Fintype K] in
lemma quo_dvd {R : K[X]} {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    R /ₘ ∏ P ∈ s, P ∣ R :=
  ⟨∏ P ∈ s, P, (divByMonic_mul_eq (monic_prod_primes s hs) (prod_dvd_of_subset hs)).symm⟩

omit [Fintype K] in
lemma quo_monic {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    (R /ₘ ∏ P ∈ s, P).Monic :=
  monic_divByMonic_of_dvd hR (monic_prod_primes s hs) (prod_dvd_of_subset hs)

theorem sum_prim_norm_sq {R : K[X]} (hR : R.Monic) :
    ∑ᶠ (χ : DirichletChar R) (_ : S_arxiv_2107_02037.IsPrimitive χ), ‖Lhalf χ‖ ^ 2 =
      ∑ s ∈ (primeDivisors R).powerset, (-1 : ℝ) ^ s.card *
        ((Nat.card (AdjoinRoot (R /ₘ ∏ P ∈ s, P))ˣ : ℝ) * T R (R /ₘ ∏ P ∈ s, P)) := by
  have := finite_adjoinRoot hR
  let _ : Fintype (MulChar (AdjoinRoot R) ℂ) := Fintype.ofFinite _
  rw [finsum_prim, sum_prim_eq hR]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := Finset.mem_powerset.1 hs
  congr 1
  have hF := quo_monic hR hs'
  have := finite_adjoinRoot hF
  let _ : Fintype (MulChar (AdjoinRoot (R /ₘ ∏ P ∈ s, P)) ℂ) := Fintype.ofFinite _
  rw [sum_triv_eq hR.ne_zero (quo_dvd hs')]
  simp_rw [Lhalf_pull]
  rw [sum_norm_sq (Cop R) (wt K) (fun A => AdjoinRoot.mk (R /ₘ ∏ P ∈ s, P) A)]
  · rfl
  · intro A hA
    rw [Cop, Finset.mem_filter] at hA
    exact isUnit_mk_iff.2 (hA.2.of_isCoprime_of_dvd_right (quo_dvd hs'))

theorem phiStar_eq {R : K[X]} (hR : R.Monic) :
    (phiStar R : ℝ) = ∑ s ∈ (primeDivisors R).powerset, (-1 : ℝ) ^ s.card *
      (Nat.card (AdjoinRoot (R /ₘ ∏ P ∈ s, P))ˣ : ℝ) := by
  have := finite_adjoinRoot hR
  let _ : Fintype (MulChar (AdjoinRoot R) ℂ) := Fintype.ofFinite _
  have h1 : (phiStar R : ℝ) =
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletChar R => S_arxiv_2107_02037.IsPrimitive χ),
        (1 : ℝ) := by
    unfold phiStar
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_const, nsmul_one]
  rw [h1, sum_prim_eq hR]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := Finset.mem_powerset.1 hs
  congr 1
  have hF := quo_monic hR hs'
  have := finite_adjoinRoot hF
  let _ : Fintype (MulChar (AdjoinRoot (R /ₘ ∏ P ∈ s, P)) ℂ) := Fintype.ofFinite _
  rw [sum_triv_eq hR.ne_zero (quo_dvd hs')]
  have : NeZero ((Monoid.exponent (AdjoinRoot (R /ₘ ∏ P ∈ s, P))ˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card,
    MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity]

end Moment

lemma incl_excl {ι : Type*} (t : Finset ι) (p : ι → Prop) :
    (if ∀ i ∈ t, ¬ p i then (1 : ℝ) else 0) =
      ∑ u ∈ t.powerset, (-1 : ℝ) ^ u.card * (if ∀ i ∈ u, p i then 1 else 0) := by
  have h1 : (if ∀ i ∈ t, ¬ p i then (1 : ℝ) else 0) =
      ∏ i ∈ t, (-(if p i then (1 : ℝ) else 0) + 1) := by
    have : ∀ i ∈ t, (-(if p i then (1 : ℝ) else 0) + 1) = if ¬ p i then 1 else 0 := by
      intro _ _
      split_ifs <;> simp_all
    rw [Finset.prod_congr rfl this, Finset.prod_boole]
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_boole]

section Sieve

variable {K : Type} [Field K]

lemma prod_dvd_iff {R A : K[X]} {u : Finset K[X]} (hu : u ⊆ primeDivisors R) :
    (∏ P ∈ u, P) ∣ A ↔ ∀ P ∈ u, P ∣ A := by
  constructor
  · intro h P hP
    exact (Finset.dvd_prod_of_mem _ hP).trans h
  · intro h
    refine Finset.prod_dvd_of_coprime ?_ h
    intro P hP Q hQ hPQ
    exact isCoprime_of_mem_primeDivisors (hu hP) (hu hQ) hPQ

lemma sieve_indicator {R : K[X]} {t : Finset K[X]} (ht : t ⊆ primeDivisors R) (A : K[X]) :
    (if ∀ P ∈ t, ¬ P ∣ A then (1 : ℝ) else 0) =
      ∑ u ∈ t.powerset, (-1 : ℝ) ^ u.card * (if (∏ P ∈ u, P) ∣ A then 1 else 0) := by
  rw [incl_excl]
  refine Finset.sum_congr rfl fun u hu => ?_
  congr 1
  exact if_congr (prod_dvd_iff ((Finset.mem_powerset.1 hu).trans ht)).symm rfl rfl

end Sieve

section Van

variable {K : Type} [Field K] [Fintype K]

lemma wt_mul {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) : wt K (A * B) = wt K A * wt K B := by
  rw [wt, wt, wt, natDegree_mul hA hB, pow_add, mul_inv]

lemma sum_Mon_dvd {M : Type*} [AddCommMonoid M] {G : K[X]} (hG : G.Monic) (m : ℕ) (f : K[X] → M) :
    ∑ A ∈ Mon K m, (if G ∣ A then f A else 0) = ∑ A ∈ Mon K (m - G.natDegree), f (G * A) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun A => G * A) (fun A => A /ₘ G) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_Mon] at hA
    rw [Finset.mem_filter, mem_Mon]
    refine ⟨⟨hG.mul hA.1, ?_⟩, dvd_mul_right G A⟩
    rw [hG.natDegree_mul hA.1]
    omega
  · intro A hA
    rw [Finset.mem_filter, mem_Mon] at hA
    rw [mem_Mon]
    refine ⟨monic_divByMonic_of_dvd hA.1.1 hG hA.2, ?_⟩
    rw [natDegree_divByMonic A hG]
    have := natDegree_le_of_dvd hA.2 hA.1.1.ne_zero
    omega
  · intro A _
    exact mul_divByMonic_cancel_left A hG
  · intro A hA
    rw [Finset.mem_filter] at hA
    rw [mul_comm]
    exact divByMonic_mul_eq hG hA.2
  · intro A _
    rfl

lemma card_fiber_le {F : K[X]} (hF : F.Monic) {n : ℕ} (hn : F.natDegree ≤ n) (x y : AdjoinRoot F) :
    ((monicOfDegree K n).filter (fun A => AdjoinRoot.mk F A = x)).card ≤
      ((monicOfDegree K n).filter (fun A => AdjoinRoot.mk F A = y)).card := by
  by_cases hF1 : F = 1
  · subst hF1
    have : x = y := by
      obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective x
      obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective y
      exact AdjoinRoot.mk_eq_mk.2 (one_dvd _)
    rw [this]
  obtain ⟨D₀, hD₀⟩ := AdjoinRoot.mk_surjective (y - x)
  have hD : AdjoinRoot.mk F (D₀ %ₘ F) = y - x := by
    rw [← hD₀]
    refine AdjoinRoot.mk_eq_mk.2 ⟨-(D₀ /ₘ F), ?_⟩
    rw [modByMonic_eq_sub_mul_div D₀ F]
    ring
  have hDdeg : (D₀ %ₘ F).degree < F.degree := degree_modByMonic_lt D₀ hF
  refine Finset.card_le_card_of_injOn (fun A => A + D₀ %ₘ F) ?_ ?_
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_filter, mem_monicOfDegree] at hA
    rw [Finset.mem_coe, Finset.mem_filter, mem_monicOfDegree]
    have hlt : (D₀ %ₘ F).degree < A.degree := by
      refine hDdeg.trans_le ?_
      rw [degree_eq_natDegree hF.ne_zero, degree_eq_natDegree hA.1.1.ne_zero, hA.1.2]
      exact_mod_cast hn
    refine ⟨⟨hA.1.1.add_of_left hlt, ?_⟩, ?_⟩
    · rw [natDegree_add_eq_left_of_degree_lt hlt]
      exact hA.1.2
    · rw [map_add, hA.2, hD]
      ring
  · intro A _ B _ h
    exact add_right_cancel h

end Van

section Ident

variable {K : Type} [Field K] [Fintype K]

lemma card_fiber_eq {F : K[X]} (hF : F.Monic) {n : ℕ} (hn : F.natDegree ≤ n) (x y : AdjoinRoot F) :
    ((monicOfDegree K n).filter (fun A => AdjoinRoot.mk F A = x)).card =
      ((monicOfDegree K n).filter (fun A => AdjoinRoot.mk F A = y)).card :=
  le_antisymm (card_fiber_le hF hn x y) (card_fiber_le hF hn y x)

lemma sum_monicOfDegree_eq_zero {F : K[X]} (hF : F.Monic) [Fintype (AdjoinRoot F)]
    {ψ : MulChar (AdjoinRoot F) ℂ} (hψ : ψ ≠ 1) {n : ℕ} (hn : F.natDegree ≤ n) :
    ∑ A ∈ monicOfDegree K n, ψ (AdjoinRoot.mk F A) = 0 := by
  rw [← Finset.sum_fiberwise (monicOfDegree K n) (AdjoinRoot.mk F)
    (fun A => ψ (AdjoinRoot.mk F A))]
  have : ∀ x : AdjoinRoot F, ∑ A ∈ (monicOfDegree K n).filter (fun A => AdjoinRoot.mk F A = x),
      ψ (AdjoinRoot.mk F A) =
        (((monicOfDegree K n).filter (fun A => AdjoinRoot.mk F A = 0)).card : ℂ) * ψ x := by
    intro x
    rw [Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.1 hA).2], Finset.sum_const,
      nsmul_eq_mul, card_fiber_eq hF hn x 0]
  simp_rw [this, ← Finset.mul_sum, MulChar.sum_eq_zero_of_ne_one hψ, mul_zero]

lemma sum_Mon_twist {F : K[X]} (hF : F.Monic) [Fintype (AdjoinRoot F)]
    {ψ : MulChar (AdjoinRoot F) ℂ} (hψ : ψ ≠ 1) {M : ℕ} (hM : F.natDegree ≤ M) :
    ∑ A ∈ Mon K M, (wt K A : ℂ) * ψ (AdjoinRoot.mk F A) =
      ∑ A ∈ Mon K F.natDegree, (wt K A : ℂ) * ψ (AdjoinRoot.mk F A) := by
  rw [sum_Mon, sum_Mon, ← Finset.sum_range_add_sum_Ico _ hM, add_eq_left]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [Finset.sum_congr rfl fun A hA => by rw [wt, (mem_monicOfDegree.1 hA).2], ← Finset.mul_sum,
    sum_monicOfDegree_eq_zero hF hψ (Finset.mem_Ico.1 hn).1, mul_zero]

noncomputable def Gp (t : Finset K[X]) : K[X] := ∏ P ∈ t, P

noncomputable def CopF (F : K[X]) (m : ℕ) : Finset K[X] :=
  (Mon K m).filter (fun A => IsCoprime A F)

noncomputable def idx (s' : Finset K[X]) (F : K[X]) : Finset (Finset K[X] × K[X]) :=
  s'.powerset ×ˢ CopF F F.natDegree

noncomputable def cf (i : Finset K[X] × K[X]) : ℝ :=
  (-1 : ℝ) ^ i.1.card * wt K (Gp i.1) * wt K i.2

noncomputable def B1 (s' : Finset K[X]) (F : K[X]) : ℝ := ∑ i ∈ idx s' F, cf (K := K) i

noncomputable def B2 (s' : Finset K[X]) (F : K[X]) : ℝ :=
  ∑ i ∈ idx s' F, ∑ j ∈ idx s' F,
    if AdjoinRoot.mk F (Gp i.1 * i.2) = AdjoinRoot.mk F (Gp j.1 * j.2) then
      cf (K := K) i * cf (K := K) j else 0

noncomputable def WR (R : K[X]) : ℝ := ∑ A ∈ Cop R, wt K A

omit [Fintype K] in
lemma monic_Gp {R : K[X]} {t : Finset K[X]} (ht : t ⊆ primeDivisors R) : (Gp t).Monic :=
  monic_prod_primes t ht

omit [Fintype K] in
lemma natDegree_Gp_le {R : K[X]} {t u : Finset K[X]} (hu : u ⊆ primeDivisors R) (htu : t ⊆ u) :
    (Gp t).natDegree ≤ (Gp u).natDegree := by
  rw [Gp, Gp, natDegree_prod_of_monic _ _ fun P hP => monic_of_mem_primeDivisors (hu (htu hP)),
    natDegree_prod_of_monic _ _ fun P hP => monic_of_mem_primeDivisors (hu hP)]
  exact Finset.sum_le_sum_of_subset htu

omit [Fintype K] in
lemma isCoprime_Gp {R F : K[X]} {t : Finset K[X]} (ht : t ⊆ primeDivisors R)
    (htF : ∀ P ∈ t, ¬ P ∣ F) : IsCoprime (Gp t) F := by
  refine IsCoprime.prod_left fun P hP => ?_
  exact (Irreducible.coprime_iff_not_dvd (irreducible_of_mem_primeDivisors (ht hP))).2 (htF P hP)

theorem twisted_sieve {R F : K[X]} (hF : F.Monic)
    {s' : Finset K[X]} (hs' : s' ⊆ primeDivisors R)
    (hcop : ∀ A, IsCoprime A R ↔ IsCoprime A F ∧ ∀ P ∈ s', ¬ P ∣ A)
    (hdeg : F.natDegree + (Gp s').natDegree ≤ R.natDegree)
    [Fintype (AdjoinRoot F)] {ψ : MulChar (AdjoinRoot F) ℂ} (hψ : ψ ≠ 1) :
    ∑ A ∈ Cop R, (wt K A : ℂ) * ψ (AdjoinRoot.mk F A) =
      ∑ i ∈ idx s' F, (cf (K := K) i : ℂ) * ψ (AdjoinRoot.mk F (Gp i.1 * i.2)) := by
  have step1 : ∑ A ∈ Cop R, (wt K A : ℂ) * ψ (AdjoinRoot.mk F A) =
      ∑ A ∈ Mon K R.natDegree, Complex.ofReal (if ∀ P ∈ s', ¬ P ∣ A then (1 : ℝ) else 0) *
        ((wt K A : ℂ) * ψ (AdjoinRoot.mk F A)) := by
    rw [Cop, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h1 : IsCoprime A R
    · rw [if_pos h1, if_pos ((hcop A).1 h1).2]
      simp
    · rw [if_neg h1]
      by_cases h2 : ∀ P ∈ s', ¬ P ∣ A
      · have h3 : ¬ IsCoprime A F := fun h => h1 ((hcop A).2 ⟨h, h2⟩)
        rw [MulChar.map_nonunit _ (mt isUnit_mk_iff.1 h3)]
        simp
      · rw [if_neg h2]
        simp
  rw [step1]
  rw [Finset.sum_congr rfl fun A _ => by rw [sieve_indicator hs' A, Complex.ofReal_sum, Finset.sum_mul]]
  rw [Finset.sum_comm]
  rw [idx, Finset.sum_product]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Finset.mem_powerset.1 ht
  have hG := monic_Gp (ht'.trans hs')
  have step2 : ∑ A ∈ Mon K R.natDegree, (Complex.ofReal ((-1 : ℝ) ^ t.card *
      (if Gp t ∣ A then (1 : ℝ) else 0)) * ((wt K A : ℂ) * ψ (AdjoinRoot.mk F A))) =
      ((-1 : ℝ) ^ t.card : ℂ) * ∑ A ∈ Mon K R.natDegree,
        (if Gp t ∣ A then (wt K A : ℂ) * ψ (AdjoinRoot.mk F A) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs <;> push_cast <;> ring
  rw [show (∏ P ∈ t, P) = Gp t from rfl]
  rw [step2, sum_Mon_dvd hG]
  have hle : F.natDegree ≤ R.natDegree - (Gp t).natDegree := by
    have := natDegree_Gp_le hs' ht'
    omega
  have step3 : ∑ A ∈ Mon K (R.natDegree - (Gp t).natDegree),
      (wt K (Gp t * A) : ℂ) * ψ (AdjoinRoot.mk F (Gp t * A)) =
      ((wt K (Gp t) : ℝ) : ℂ) * ψ (AdjoinRoot.mk F (Gp t)) *
        ∑ A ∈ Mon K F.natDegree, (wt K A : ℂ) * ψ (AdjoinRoot.mk F A) := by
    rw [← sum_Mon_twist hF hψ hle, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [wt_mul hG.ne_zero (mem_Mon.1 hA).1.ne_zero, map_mul, map_mul]
    push_cast
    ring
  rw [step3]
  have step4 : ∑ A ∈ Mon K F.natDegree, (wt K A : ℂ) * ψ (AdjoinRoot.mk F A) =
      ∑ A ∈ CopF F F.natDegree, (wt K A : ℂ) * ψ (AdjoinRoot.mk F A) := by
    rw [CopF, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs with h
    · rfl
    · rw [MulChar.map_nonunit _ (mt isUnit_mk_iff.1 h), mul_zero]
  rw [step4, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [cf, map_mul, map_mul]
  push_cast
  ring

theorem key_identity {R F : K[X]} (hF : F.Monic)
    {s' : Finset K[X]} (hs' : s' ⊆ primeDivisors R) (hs'F : ∀ P ∈ s', ¬ P ∣ F)
    (hcop : ∀ A, IsCoprime A R ↔ IsCoprime A F ∧ ∀ P ∈ s', ¬ P ∣ A)
    (hdeg : F.natDegree + (Gp s').natDegree ≤ R.natDegree) :
    (Nat.card (AdjoinRoot F)ˣ : ℝ) * T R F =
      (Nat.card (AdjoinRoot F)ˣ : ℝ) * B2 (K := K) s' F - (B1 (K := K) s' F) ^ 2 + (WR R) ^ 2 := by
  have := finite_adjoinRoot hF
  let _ : Fintype (AdjoinRoot F) := Fintype.ofFinite _
  let _ : Fintype (MulChar (AdjoinRoot F) ℂ) := Fintype.ofFinite _
  have hunitR : ∀ A ∈ Cop R, IsUnit (AdjoinRoot.mk F A) := by
    intro A hA
    rw [Cop, Finset.mem_filter] at hA
    exact isUnit_mk_iff.2 ((hcop A).1 hA.2).1
  have hunitI : ∀ i ∈ idx s' F, IsUnit (AdjoinRoot.mk F (Gp i.1 * i.2)) := by
    intro i hi
    rw [idx, Finset.mem_product, Finset.mem_powerset, CopF, Finset.mem_filter] at hi
    exact isUnit_mk_iff.2 ((isCoprime_Gp (hi.1.trans hs') fun P hP => hs'F P (hi.1 hP)).mul_left hi.2.2)
  have e1 := sum_norm_sq (Cop R) (wt K) (fun A => AdjoinRoot.mk F A) hunitR
  have e2 := sum_norm_sq (idx s' F) (cf (K := K)) (fun i => AdjoinRoot.mk F (Gp i.1 * i.2)) hunitI
  rw [T, ← e1, B2, ← e2]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : MulChar (AdjoinRoot F) ℂ)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : MulChar (AdjoinRoot F) ℂ))]
  have hrest : ∑ ψ ∈ Finset.univ.erase (1 : MulChar (AdjoinRoot F) ℂ),
      ‖∑ A ∈ Cop R, (wt K A : ℂ) * ψ (AdjoinRoot.mk F A)‖ ^ 2 =
      ∑ ψ ∈ Finset.univ.erase (1 : MulChar (AdjoinRoot F) ℂ),
      ‖∑ i ∈ idx s' F, (cf (K := K) i : ℂ) * ψ (AdjoinRoot.mk F (Gp i.1 * i.2))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun ψ hψ => ?_
    rw [twisted_sieve hF hs' hcop hdeg (Finset.ne_of_mem_erase hψ)]
  rw [hrest]
  have hL1 : ‖∑ A ∈ Cop R, (wt K A : ℂ) * (1 : MulChar (AdjoinRoot F) ℂ) (AdjoinRoot.mk F A)‖ ^ 2 =
      (WR R) ^ 2 := by
    rw [Finset.sum_congr rfl fun A hA => by rw [MulChar.one_apply (hunitR A hA), mul_one],
      ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs, WR]
  have hΛ1 : ‖∑ i ∈ idx s' F, (cf (K := K) i : ℂ) *
      (1 : MulChar (AdjoinRoot F) ℂ) (AdjoinRoot.mk F (Gp i.1 * i.2))‖ ^ 2 = (B1 (K := K) s' F) ^ 2 := by
    rw [Finset.sum_congr rfl fun i hi => by rw [MulChar.one_apply (hunitI i hi), mul_one],
      ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs, B1]
  rw [hL1, hΛ1]
  ring

end Ident

lemma pair_identity {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) :
    ∑ t1 ∈ s.powerset, ∑ t2 ∈ s.powerset,
      (-1 : ℝ) ^ t1.card * (-1 : ℝ) ^ t2.card * ∏ P ∈ t1 ∪ t2, x P = ∏ P ∈ s, (1 - x P) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.prod_insert ha, ← ih]
    have hA : ∀ t ∈ s.powerset, a ∉ t := fun t ht h => ha (Finset.mem_powerset.1 ht h)
    have key : ∀ t1 ∈ s.powerset, ∑ t2 ∈ (insert a s).powerset,
        (-1 : ℝ) ^ t1.card * (-1 : ℝ) ^ t2.card * ∏ P ∈ t1 ∪ t2, x P =
          (1 - x a) * ∑ t2 ∈ s.powerset,
            (-1 : ℝ) ^ t1.card * (-1 : ℝ) ^ t2.card * ∏ P ∈ t1 ∪ t2, x P := by
      intro t1 ht1
      rw [Finset.sum_powerset_insert ha, sub_mul, one_mul, sub_eq_add_neg, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun t2 ht2 => ?_
      have h1 : a ∉ t1 ∪ t2 := by
        rw [Finset.mem_union]
        rintro (h | h)
        · exact hA t1 ht1 h
        · exact hA t2 ht2 h
      rw [Finset.card_insert_of_notMem (hA t2 ht2), Finset.union_insert,
        Finset.prod_insert h1, pow_succ]
      ring
    have key2 : ∀ t1 ∈ s.powerset, ∑ t2 ∈ (insert a s).powerset,
        (-1 : ℝ) ^ (insert a t1).card * (-1 : ℝ) ^ t2.card * ∏ P ∈ insert a t1 ∪ t2, x P = 0 := by
      intro t1 ht1
      rw [Finset.sum_powerset_insert ha]
      have e1 : ∀ t2 ∈ s.powerset,
          (-1 : ℝ) ^ (insert a t1).card * (-1 : ℝ) ^ t2.card * ∏ P ∈ insert a t1 ∪ t2, x P =
            -x a * ((-1 : ℝ) ^ t1.card * (-1 : ℝ) ^ t2.card * ∏ P ∈ t1 ∪ t2, x P) := by
        intro t2 ht2
        have h1 : a ∉ t1 ∪ t2 := by
          rw [Finset.mem_union]
          rintro (h | h)
          · exact hA t1 ht1 h
          · exact hA t2 ht2 h
        rw [Finset.card_insert_of_notMem (hA t1 ht1), Finset.insert_union, Finset.prod_insert h1,
          pow_succ]
        ring
      have e2 : ∀ t2 ∈ s.powerset,
          (-1 : ℝ) ^ (insert a t1).card * (-1 : ℝ) ^ (insert a t2).card *
            ∏ P ∈ insert a t1 ∪ insert a t2, x P =
            -(-x a * ((-1 : ℝ) ^ t1.card * (-1 : ℝ) ^ t2.card * ∏ P ∈ t1 ∪ t2, x P)) := by
        intro t2 ht2
        have h1 : a ∉ t1 ∪ t2 := by
          rw [Finset.mem_union]
          rintro (h | h)
          · exact hA t1 ht1 h
          · exact hA t2 ht2 h
        rw [Finset.card_insert_of_notMem (hA t1 ht1), Finset.card_insert_of_notMem (hA t2 ht2),
          Finset.insert_union, Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_insert_self _ _),
          Finset.prod_insert h1, pow_succ, pow_succ]
        ring
      rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_neg_distrib]
      ring
    rw [Finset.sum_congr rfl key, Finset.sum_congr rfl key2, Finset.sum_const_zero, add_zero,
      ← Finset.mul_sum]

lemma prod_one_sub_eq {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * ∏ P ∈ t, x P = ∏ P ∈ s, (1 - x P) := by
  have : ∏ P ∈ s, (1 - x P) = ∏ P ∈ s, (-x P + 1) := by
    refine Finset.prod_congr rfl fun P _ => ?_
    ring
  rw [this, Finset.prod_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg]

lemma prod_one_add_eq {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    ∑ t ∈ s.powerset, ∏ P ∈ t, x P = ∏ P ∈ s, (1 + x P) := by
  have : ∏ P ∈ s, (1 + x P) = ∏ P ∈ s, (x P + 1) := by
    refine Finset.prod_congr rfl fun P _ => ?_
    ring
  rw [this, Finset.prod_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_const_one, mul_one]

lemma der_bound {ι : Type*} (s : Finset ι) (a x : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hx : ∀ i, 0 ≤ x i) :
    ∑ t ∈ s.powerset, (∑ i ∈ t, a i) * ∏ i ∈ t, x i ≤ (∑ i ∈ s, a i * x i) * ∏ i ∈ s, (1 + x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_powerset_insert hb, Finset.sum_insert hb, Finset.prod_insert hb]
    have hA : ∀ t ∈ s.powerset, b ∉ t := fun t ht h => hb (Finset.mem_powerset.1 ht h)
    have e : ∑ t ∈ s.powerset, (∑ i ∈ insert b t, a i) * ∏ i ∈ insert b t, x i =
        x b * ∑ t ∈ s.powerset, (∑ i ∈ t, a i) * ∏ i ∈ t, x i +
          a b * x b * ∑ t ∈ s.powerset, ∏ i ∈ t, x i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.sum_insert (hA t ht), Finset.prod_insert (hA t ht)]
      ring
    rw [e, prod_one_add_eq]
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i _ => by linarith [hx i]
    have hS : 0 ≤ ∑ i ∈ s, a i * x i := Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hx i)
    nlinarith [hx b, ha b, mul_nonneg (ha b) (hx b), mul_nonneg (hx b) hP, mul_nonneg hS hP,
      mul_nonneg (mul_nonneg (ha b) (hx b)) hP]

section Bounds

variable {K : Type} [Field K] [Fintype K]

lemma two_le_card : (2 : ℝ) ≤ Fintype.card K := by
  exact_mod_cast Fintype.one_lt_card

lemma sqrt_card_pos : 0 < Real.sqrt (Fintype.card K) :=
  Real.sqrt_pos.2 (by linarith [two_le_card (K := K)])

omit [Field K] in
lemma sqrt_card_sq : Real.sqrt (Fintype.card K) ^ 2 = Fintype.card K :=
  Real.sq_sqrt (Nat.cast_nonneg _)

lemma sqrt_two_le_sqrt_card : Real.sqrt 2 ≤ Real.sqrt (Fintype.card K) :=
  Real.sqrt_le_sqrt two_le_card

lemma wt_nonneg (A : K[X]) : 0 ≤ wt K A :=
  inv_nonneg.2 (pow_nonneg sqrt_card_pos.le _)

lemma wt_pos (A : K[X]) : 0 < wt K A :=
  inv_pos.2 (pow_pos sqrt_card_pos _)

lemma wt_sq (A : K[X]) : wt K A ^ 2 = ((Fintype.card K : ℝ) ^ A.natDegree)⁻¹ := by
  rw [wt, inv_pow, ← pow_mul, mul_comm, pow_mul, sqrt_card_sq]

lemma wt_le_one (A : K[X]) : wt K A ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [two_le_card (K := K)])))

lemma wt_lt_one {A : K[X]} (hA : 0 < A.natDegree) : wt K A < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [two_le_card (K := K)])) hA.ne')

lemma wt_Gp {R : K[X]} {t : Finset K[X]} (ht : t ⊆ primeDivisors R) :
    wt K (Gp t) = ∏ P ∈ t, wt K P := by
  rw [wt, Gp, natDegree_prod_of_monic _ _ fun P hP => monic_of_mem_primeDivisors (ht hP),
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib]
  rfl

lemma wt_eq_of_natDegree {A : K[X]} {n : ℕ} (h : A.natDegree = n) :
    wt K A = (Real.sqrt (Fintype.card K) ^ n)⁻¹ := by rw [wt, h]

lemma sum_wt_Mon (m : ℕ) : ∑ A ∈ Mon K m, wt K A = ∑ n ∈ Finset.range m, Real.sqrt (Fintype.card K) ^ n := by
  rw [sum_Mon]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_congr rfl fun A hA => wt_eq_of_natDegree (mem_monicOfDegree.1 hA).2,
    Finset.sum_const, card_monicOfDegree, nsmul_eq_mul]
  push_cast
  have h : (Fintype.card K : ℝ) ^ n = (Real.sqrt (Fintype.card K) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, sqrt_card_sq]
  have := pow_pos (sqrt_card_pos (K := K)) n
  rw [h, sq, mul_assoc, mul_inv_cancel₀ this.ne', mul_one]

lemma sum_wt_sq_Mon (m : ℕ) : ∑ A ∈ Mon K m, wt K A ^ 2 = m := by
  rw [sum_Mon]
  have h : ∀ n ∈ Finset.range m, ∑ A ∈ monicOfDegree K n, wt K A ^ 2 = 1 := by
    intro n _
    rw [Finset.sum_congr rfl fun A hA => by rw [wt_sq, (mem_monicOfDegree.1 hA).2],
      Finset.sum_const, card_monicOfDegree, nsmul_eq_mul]
    push_cast
    have : (0 : ℝ) < (Fintype.card K : ℝ) ^ n := pow_pos (by linarith [two_le_card (K := K)]) n
    field_simp
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_one]

lemma geom_sqrt_sq_le (m : ℕ) :
    (∑ n ∈ Finset.range m, Real.sqrt (Fintype.card K) ^ n) ^ 2 ≤ 6 * (Fintype.card K : ℝ) ^ m := by
  set r := Real.sqrt (Fintype.card K) with hr
  have hr2 : Real.sqrt 2 ≤ r := sqrt_two_le_sqrt_card
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2' : Real.sqrt 2 ≤ 17 / 12 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hs2'' : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr1 : 1 < r := lt_of_lt_of_le hs2'' hr2
  have hgeom : ∑ n ∈ Finset.range m, r ^ n = (r ^ m - 1) / (r - 1) := geom_sum_eq hr1.ne' m
  have hpos : 0 < r - 1 := by linarith
  have hrm : 1 ≤ r ^ m := one_le_pow₀ hr1.le
  have hle : ∑ n ∈ Finset.range m, r ^ n ≤ r ^ m / (r - 1) := by
    rw [hgeom]
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  have h0 : 0 ≤ ∑ n ∈ Finset.range m, r ^ n := Finset.sum_nonneg fun n _ => pow_nonneg (by linarith) n
  have hq : (Fintype.card K : ℝ) ^ m = (r ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, hr, sqrt_card_sq]
  rw [hq]
  have hd : 1 / 6 ≤ (r - 1) ^ 2 := by nlinarith
  calc (∑ n ∈ Finset.range m, r ^ n) ^ 2 ≤ (r ^ m / (r - 1)) ^ 2 := pow_le_pow_left₀ h0 hle 2
    _ = (r ^ m) ^ 2 / (r - 1) ^ 2 := by rw [div_pow]
    _ ≤ 6 * (r ^ m) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (r ^ m)]

end Bounds


lemma prod_le_prod_of_subset_one_le {ι : Type*} {s t : Finset ι} (h : s ⊆ t) (f : ι → ℝ)
    (hf : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff h]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i := by
    have := Finset.prod_le_prod (s := t \ s) (f := fun _ => (1 : ℝ)) (g := f)
      (fun _ _ => zero_le_one) (fun i hi => hf i (Finset.mem_sdiff.1 hi).1)
    rwa [Finset.prod_const_one] at this
  have h2 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => by linarith [hf i (h hi)]
  nlinarith

section B1

variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
lemma natDegree_Gp {R : K[X]} {t : Finset K[X]} (ht : t ⊆ primeDivisors R) :
    (Gp t).natDegree = ∑ P ∈ t, P.natDegree := by
  rw [Gp, natDegree_prod_of_monic _ _ fun P hP => monic_of_mem_primeDivisors (ht hP)]

lemma sum_wt_Gp {R : K[X]} {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    ∑ t ∈ s.powerset, wt K (Gp t) = ∏ P ∈ s, (1 + wt K P) := by
  rw [← prod_one_add_eq]
  exact Finset.sum_congr rfl fun t ht => wt_Gp ((Finset.mem_powerset.1 ht).trans hs)

lemma sum_sign_wt_Gp {R : K[X]} {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * wt K (Gp t) = ∏ P ∈ s, (1 - wt K P) := by
  rw [← prod_one_sub_eq]
  exact Finset.sum_congr rfl fun t ht => by rw [wt_Gp ((Finset.mem_powerset.1 ht).trans hs)]

lemma sum_wt_Gp_deg {R : K[X]} {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    ∑ t ∈ s.powerset, wt K (Gp t) * ((Gp t).natDegree : ℝ) ≤
      (∑ P ∈ s, (P.natDegree : ℝ) * wt K P) * ∏ P ∈ s, (1 + wt K P) := by
  have := der_bound s (fun P => (P.natDegree : ℝ)) (wt K) (fun _ => Nat.cast_nonneg _) wt_nonneg
  refine le_trans (le_of_eq ?_) this
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := (Finset.mem_powerset.1 ht).trans hs
  rw [wt_Gp ht', natDegree_Gp ht']
  push_cast
  ring

lemma B1_eq (s' : Finset K[X]) (F : K[X]) :
    B1 (K := K) s' F = (∑ t ∈ s'.powerset, (-1 : ℝ) ^ t.card * wt K (Gp t)) *
      ∑ A ∈ CopF F F.natDegree, wt K A := by
  rw [B1, idx, Finset.sum_product, Finset.sum_mul_sum]
  rfl

lemma sum_CopF_wt_le (F : K[X]) (m : ℕ) :
    ∑ A ∈ CopF F m, wt K A ≤ ∑ n ∈ Finset.range m, Real.sqrt (Fintype.card K) ^ n := by
  rw [← sum_wt_Mon, CopF]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A _ _ => wt_nonneg A

lemma B1_sq_le {R F : K[X]} {s' : Finset K[X]} (hs' : s' ⊆ primeDivisors R) :
    (B1 (K := K) s' F) ^ 2 ≤ 6 * (Fintype.card K : ℝ) ^ F.natDegree := by
  rw [B1_eq, sum_sign_wt_Gp hs', mul_pow]
  have h1 : 0 ≤ ∏ P ∈ s', (1 - wt K P) :=
    Finset.prod_nonneg fun P _ => by linarith [wt_le_one (K := K) P]
  have h2 : ∏ P ∈ s', (1 - wt K P) ≤ 1 :=
    Finset.prod_le_one (fun P _ => by linarith [wt_le_one (K := K) P])
      fun P _ => by linarith [wt_nonneg (K := K) P]
  have h3 : 0 ≤ ∑ A ∈ CopF F F.natDegree, wt K A := Finset.sum_nonneg fun A _ => wt_nonneg A
  have h4 := pow_le_pow_left₀ h3 (sum_CopF_wt_le F F.natDegree) 2
  have h5 := geom_sqrt_sq_le (K := K) F.natDegree
  have h6 : (∏ P ∈ s', (1 - wt K P)) ^ 2 ≤ 1 := pow_le_one₀ h1 h2
  have h7 : 0 ≤ (∑ A ∈ CopF F F.natDegree, wt K A) ^ 2 := sq_nonneg _
  have h8 : 0 ≤ (∏ P ∈ s', (1 - wt K P)) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul h6 (h4.trans h5) h7 zero_le_one]

end B1

section DFsec

variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
lemma mem_primeDivisors_iff {F P : K[X]} (hF : F ≠ 0) :
    P ∈ primeDivisors F ↔ P.Monic ∧ Irreducible P ∧ P ∣ F := by
  constructor
  · intro h
    exact ⟨monic_of_mem_primeDivisors h, irreducible_of_mem_primeDivisors h,
      dvd_of_mem_primeDivisors h⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨Q, hQ, hPQ⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hF h2 h3
    rw [eq_of_monic_of_associated h1 (monic_of_mem_normalizedFactors hQ) hPQ]
    exact Multiset.mem_toFinset.2 hQ

omit [Fintype K] in
lemma isCoprime_iff_forall {F A : K[X]} (hF : F ≠ 0) :
    IsCoprime A F ↔ ∀ P ∈ primeDivisors F, ¬ P ∣ A :=
  ⟨fun h _ hP => not_dvd_of_isCoprime h hP, isCoprime_of_forall hF⟩

noncomputable def DF (F : K[X]) (m : ℕ) : ℝ := ∑ C ∈ CopF F m, wt K C ^ 2

noncomputable def PiF (F : K[X]) : ℝ := ∏ P ∈ primeDivisors F, (1 - wt K P ^ 2)

noncomputable def LamF (F : K[X]) : ℝ :=
  ∑ u ∈ (primeDivisors F).powerset, wt K (Gp u) ^ 2 * ((Gp u).natDegree : ℝ)

lemma sum_Mon_wt_sq_dvd {G : K[X]} (hG : G.Monic) (m : ℕ) :
    ∑ C ∈ Mon K m, (if G ∣ C then wt K C ^ 2 else 0) =
      wt K G ^ 2 * ((m - G.natDegree : ℕ) : ℝ) := by
  rw [sum_Mon_dvd hG m (fun C => wt K C ^ 2), ← sum_wt_sq_Mon (K := K), Finset.mul_sum]
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [wt_mul hG.ne_zero (mem_Mon.1 hC).1.ne_zero, mul_pow]

lemma DF_eq {F : K[X]} (hF : F.Monic) (m : ℕ) :
    DF F m = ∑ u ∈ (primeDivisors F).powerset,
      (-1 : ℝ) ^ u.card * (wt K (Gp u) ^ 2 * ((m - (Gp u).natDegree : ℕ) : ℝ)) := by
  have h1 : DF F m = ∑ C ∈ Mon K m,
      (if ∀ P ∈ primeDivisors F, ¬ P ∣ C then (1 : ℝ) else 0) * wt K C ^ 2 := by
    rw [DF, CopF, Finset.sum_filter]
    refine Finset.sum_congr rfl fun C _ => ?_
    by_cases h : IsCoprime C F
    · rw [if_pos h, if_pos ((isCoprime_iff_forall hF.ne_zero).1 h), one_mul]
    · rw [if_neg h, if_neg (mt (isCoprime_iff_forall hF.ne_zero).2 h), zero_mul]
  rw [h1, Finset.sum_congr rfl fun C _ => by
    rw [sieve_indicator (Finset.Subset.refl (primeDivisors F)) C, Finset.sum_mul],
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := Finset.mem_powerset.1 hu
  rw [← sum_Mon_wt_sq_dvd (monic_Gp hu') m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [show (∏ P ∈ u, P) = Gp u from rfl]
  split_ifs <;> ring

lemma PiF_eq (F : K[X]) :
    PiF F = ∑ u ∈ (primeDivisors F).powerset, (-1 : ℝ) ^ u.card * wt K (Gp u) ^ 2 := by
  rw [PiF, ← prod_one_sub_eq]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [wt_Gp (Finset.mem_powerset.1 hu), Finset.prod_pow]

lemma DF_approx {F : K[X]} (hF : F.Monic) (m : ℕ) : |DF F m - PiF F * m| ≤ LamF F := by
  rw [DF_eq hF, PiF_eq, Finset.sum_mul, ← Finset.sum_sub_distrib, LamF]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  have h0 : 0 ≤ wt K (Gp u) ^ 2 := sq_nonneg _
  have h : |((m - (Gp u).natDegree : ℕ) : ℝ) - m| ≤ (Gp u).natDegree := by
    rcases le_total (Gp u).natDegree m with h | h
    · rw [Nat.cast_sub h, abs_le]
      constructor <;> linarith
    · rw [Nat.sub_eq_zero_of_le h, abs_le]
      have : (m : ℝ) ≤ (Gp u).natDegree := by exact_mod_cast h
      constructor <;> push_cast <;> linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have e : (-1 : ℝ) ^ u.card * (wt K (Gp u) ^ 2 * ((m - (Gp u).natDegree : ℕ) : ℝ)) -
      (-1 : ℝ) ^ u.card * wt K (Gp u) ^ 2 * m =
        (-1 : ℝ) ^ u.card * (wt K (Gp u) ^ 2 * (((m - (Gp u).natDegree : ℕ) : ℝ) - m)) := by ring
  rw [e, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left h h0

lemma PiF_nonneg (F : K[X]) : 0 ≤ PiF F :=
  Finset.prod_nonneg fun P _ => by
    have := wt_le_one (K := K) P
    have := wt_nonneg (K := K) P
    nlinarith

lemma PiF_le_one (F : K[X]) : PiF F ≤ 1 :=
  Finset.prod_le_one (fun P _ => by
    have := wt_le_one (K := K) P
    have := wt_nonneg (K := K) P
    nlinarith) fun P _ => by nlinarith [sq_nonneg (wt K P)]

lemma LamF_le (F : K[X]) :
    LamF F ≤ (∑ P ∈ primeDivisors F, (P.natDegree : ℝ) * wt K P ^ 2) *
      ∏ P ∈ primeDivisors F, (1 + wt K P ^ 2) := by
  have := der_bound (primeDivisors F) (fun P => (P.natDegree : ℝ)) (fun P => wt K P ^ 2)
    (fun _ => Nat.cast_nonneg _) (fun _ => sq_nonneg _)
  refine le_trans (le_of_eq ?_) this
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Finset.mem_powerset.1 ht
  rw [wt_Gp ht', natDegree_Gp ht', ← Finset.prod_pow]
  push_cast
  ring

lemma LamF_nonneg (F : K[X]) : 0 ≤ LamF F :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

end DFsec


section ExSec

variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
lemma Gp_split (t1 t2 : Finset K[X]) : Gp t1 = Gp (t1 ∩ t2) * Gp (t1 \ t2) := by
  rw [Gp, Gp, Gp, Finset.prod_inter_mul_prod_sdiff]

omit [Fintype K] in
lemma isCoprime_Gp_disjoint {R : K[X]} {u v : Finset K[X]} (hu : u ⊆ primeDivisors R)
    (hv : v ⊆ primeDivisors R) (huv : Disjoint u v) : IsCoprime (Gp u) (Gp v) := by
  refine IsCoprime.prod_left fun P hP => IsCoprime.prod_right fun Q hQ => ?_
  refine isCoprime_of_mem_primeDivisors (hu hP) (hv hQ) fun h => ?_
  rw [h] at hP
  exact Finset.disjoint_left.1 huv hP hQ

omit [Fintype K] in
lemma ex_decomp {H1 H2 A B : K[X]} (mH2 : H2.Monic) (cH : IsCoprime H2 H1)
    (he : H1 * A = H2 * B) : H2 * (A /ₘ H2) = A ∧ H1 * (A /ₘ H2) = B := by
  have hdvd : H2 ∣ A := cH.dvd_of_dvd_mul_left ⟨B, he⟩
  have hAC : H2 * (A /ₘ H2) = A := by
    rw [mul_comm]
    exact divByMonic_mul_eq mH2 hdvd
  refine ⟨hAC, ?_⟩
  have : H2 * (H1 * (A /ₘ H2)) = H2 * B := by
    rw [← he]
    nth_rewrite 2 [← hAC]
    ring
  exact mul_left_cancel₀ mH2.ne_zero this

lemma Ex_eval {R F : K[X]} {t1 t2 : Finset K[X]}
    (h1 : t1 ⊆ primeDivisors R) (h2 : t2 ⊆ primeDivisors R)
    (h1F : ∀ P ∈ t1, ¬ P ∣ F) (h2F : ∀ P ∈ t2, ¬ P ∣ F) :
    ∑ A ∈ CopF F F.natDegree, ∑ B ∈ CopF F F.natDegree,
      (if Gp t1 * A = Gp t2 * B then wt K A * wt K B else 0) =
    wt K (Gp (t1 \ t2)) * wt K (Gp (t2 \ t1)) *
      DF F (F.natDegree - max (Gp (t1 \ t2)).natDegree (Gp (t2 \ t1)).natDegree) := by
  have hs1 : t1 \ t2 ⊆ primeDivisors R := Finset.sdiff_subset.trans h1
  have hs2 : t2 \ t1 ⊆ primeDivisors R := Finset.sdiff_subset.trans h2
  have hsD : t1 ∩ t2 ⊆ primeDivisors R := Finset.inter_subset_left.trans h1
  have mH1 : (Gp (t1 \ t2)).Monic := monic_Gp hs1
  have mH2 : (Gp (t2 \ t1)).Monic := monic_Gp hs2
  have mD : (Gp (t1 ∩ t2)).Monic := monic_Gp hsD
  have cH : IsCoprime (Gp (t2 \ t1)) (Gp (t1 \ t2)) :=
    isCoprime_Gp_disjoint hs2 hs1 (Finset.disjoint_left.2 fun P ha hb =>
      (Finset.mem_sdiff.1 ha).2 (Finset.mem_sdiff.1 hb).1)
  have cH1F : IsCoprime (Gp (t1 \ t2)) F :=
    isCoprime_Gp hs1 fun P hP => h1F P (Finset.mem_sdiff.1 hP).1
  have cH2F : IsCoprime (Gp (t2 \ t1)) F :=
    isCoprime_Gp hs2 fun P hP => h2F P (Finset.mem_sdiff.1 hP).1
  have eG1 : Gp t1 = Gp (t1 ∩ t2) * Gp (t1 \ t2) := Gp_split t1 t2
  have eG2 : Gp t2 = Gp (t1 ∩ t2) * Gp (t2 \ t1) := by rw [Gp_split t2 t1, Finset.inter_comm]
  have key : ∀ A B : K[X], Gp t1 * A = Gp t2 * B ↔
      Gp (t1 \ t2) * A = Gp (t2 \ t1) * B := by
    intro A B
    rw [eG1, eG2, mul_assoc, mul_assoc]
    exact ⟨fun h => mul_left_cancel₀ mD.ne_zero h, fun h => by rw [h]⟩
  have e1 : ∑ A ∈ CopF F F.natDegree, ∑ B ∈ CopF F F.natDegree,
      (if Gp t1 * A = Gp t2 * B then wt K A * wt K B else 0) =
      ∑ p ∈ (CopF F F.natDegree ×ˢ CopF F F.natDegree).filter
        (fun p => Gp t1 * p.1 = Gp t2 * p.2), wt K p.1 * wt K p.2 := by
    simp only [Finset.sum_filter, Finset.sum_product]
  rw [e1, DF, Finset.mul_sum]
  refine Finset.sum_nbij' (fun p => p.1 /ₘ Gp (t2 \ t1))
    (fun C => (Gp (t2 \ t1) * C, Gp (t1 \ t2) * C)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, B⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hA, hB⟩, he⟩ := hp
    obtain ⟨eA, eB⟩ := ex_decomp mH2 cH ((key A B).1 he)
    dsimp only
    generalize A /ₘ Gp (t2 \ t1) = C at eA eB
    subst eA eB
    rw [CopF, Finset.mem_filter, mem_Mon] at hA hB ⊢
    have mC : C.Monic := mH2.of_mul_monic_left hA.1.1
    rw [mH2.natDegree_mul mC] at hA
    rw [mH1.natDegree_mul mC] at hB
    refine ⟨⟨mC, ?_⟩, hA.2.of_mul_left_right⟩
    rcases le_total (Gp (t1 \ t2)).natDegree (Gp (t2 \ t1)).natDegree with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      omega
  · intro C hC
    rw [CopF, Finset.mem_filter, mem_Mon] at hC
    have hmax1 := le_max_left (Gp (t1 \ t2)).natDegree (Gp (t2 \ t1)).natDegree
    have hmax2 := le_max_right (Gp (t1 \ t2)).natDegree (Gp (t2 \ t1)).natDegree
    rw [Finset.mem_filter, Finset.mem_product, CopF, Finset.mem_filter, Finset.mem_filter,
      mem_Mon, mem_Mon]
    refine ⟨⟨⟨⟨mH2.mul hC.1.1, ?_⟩, cH2F.mul_left hC.2⟩, ⟨⟨mH1.mul hC.1.1, ?_⟩,
      cH1F.mul_left hC.2⟩⟩, (key _ _).2 (by ring)⟩
    · rw [mH2.natDegree_mul hC.1.1]
      omega
    · rw [mH1.natDegree_mul hC.1.1]
      omega
  · rintro ⟨A, B⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨eA, eB⟩ := ex_decomp mH2 cH ((key A B).1 hp.2)
    exact Prod.ext eA eB
  · intro C _
    exact mul_divByMonic_cancel_left C mH2
  · rintro ⟨A, B⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hA, _⟩, he⟩ := hp
    obtain ⟨eA, eB⟩ := ex_decomp mH2 cH ((key A B).1 he)
    dsimp only
    generalize A /ₘ Gp (t2 \ t1) = C at eA eB
    subst eA eB
    rw [CopF, Finset.mem_filter, mem_Mon] at hA
    have mC : C.Monic := mH2.of_mul_monic_left hA.1.1
    rw [wt_mul mH2.ne_zero mC.ne_zero, wt_mul mH1.ne_zero mC.ne_zero]
    ring

end ExSec

section NESec

variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
lemma rel_unique_right {F G1 G2 A B B' : K[X]} (hc2 : IsCoprime G2 F)
    (h : AdjoinRoot.mk F (G1 * A) = AdjoinRoot.mk F (G2 * B))
    (h' : AdjoinRoot.mk F (G1 * A) = AdjoinRoot.mk F (G2 * B'))
    (hB : B.natDegree < F.natDegree) (hB' : B'.natDegree < F.natDegree) : B = B' := by
  have h2 : F ∣ G2 * (B - B') := by
    rw [mul_sub, ← AdjoinRoot.mk_eq_mk, ← h, h']
  have h3 : F ∣ B - B' := hc2.symm.dvd_of_dvd_mul_left h2
  have h4 : (B - B').natDegree < F.natDegree :=
    lt_of_le_of_lt (natDegree_sub_le B B') (max_lt hB hB')
  exact sub_eq_zero.1 (eq_zero_of_dvd_of_natDegree_lt h3 h4)

omit [Fintype K] in
lemma rel_unique_left {F G1 G2 A A' B : K[X]} (hc1 : IsCoprime G1 F)
    (h : AdjoinRoot.mk F (G1 * A) = AdjoinRoot.mk F (G2 * B))
    (h' : AdjoinRoot.mk F (G1 * A') = AdjoinRoot.mk F (G2 * B))
    (hA : A.natDegree < F.natDegree) (hA' : A'.natDegree < F.natDegree) : A = A' := by
  have h2 : F ∣ G1 * (A - A') := by
    rw [mul_sub, ← AdjoinRoot.mk_eq_mk, h, h']
  have h3 : F ∣ A - A' := hc1.symm.dvd_of_dvd_mul_left h2
  have h4 : (A - A').natDegree < F.natDegree :=
    lt_of_le_of_lt (natDegree_sub_le A A') (max_lt hA hA')
  exact sub_eq_zero.1 (eq_zero_of_dvd_of_natDegree_lt h3 h4)

omit [Fintype K] in
lemma rel_deg {F G1 G2 A B : K[X]} (hG1 : G1.Monic) (hG2 : G2.Monic) (hA : A.Monic)
    (hB : B.Monic) (h : AdjoinRoot.mk F (G1 * A) = AdjoinRoot.mk F (G2 * B))
    (hne : G1 * A ≠ G2 * B) :
    F.natDegree ≤ G1.natDegree + A.natDegree ∨ F.natDegree ≤ G2.natDegree + B.natDegree := by
  have h2 : F ∣ G1 * A - G2 * B := AdjoinRoot.mk_eq_mk.1 h
  have h3 := natDegree_le_of_dvd h2 (sub_ne_zero.2 hne)
  have h4 := natDegree_sub_le (G1 * A) (G2 * B)
  rw [hG1.natDegree_mul hA, hG2.natDegree_mul hB] at h4
  exact le_max_iff.1 (h3.trans h4)

lemma rho_le : (Real.sqrt (Fintype.card K))⁻¹ ≤ 5 / 7 := by
  have h1 : (7 : ℝ) / 5 ≤ Real.sqrt 2 := by
    have := Real.sqrt_le_sqrt (show (49 / 25 : ℝ) ≤ 2 by norm_num)
    rwa [show (49 / 25 : ℝ) = (7 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have h2 := sqrt_two_le_sqrt_card (K := K)
  rw [inv_le_comm₀ sqrt_card_pos (by norm_num)]
  calc (5 / 7 : ℝ)⁻¹ = 7 / 5 := by norm_num
    _ ≤ Real.sqrt 2 := h1
    _ ≤ _ := h2

lemma geom_dist_le (a f : ℕ) :
    ∑ b ∈ Finset.range f, (Real.sqrt (Fintype.card K))⁻¹ ^ ((a - b) + (b - a)) ≤ 6 := by
  set ρ := (Real.sqrt (Fintype.card K))⁻¹ with hρdef
  have hρ0 : 0 ≤ ρ := inv_nonneg.2 sqrt_card_pos.le
  have hρ : ρ ≤ 5 / 7 := rho_le
  have hρ1 : ρ < 1 := by linarith
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range f) (fun b => b ≤ a)]
  have p1 : ∑ b ∈ (Finset.range f).filter (fun b => b ≤ a), ρ ^ ((a - b) + (b - a)) ≤
      1 / (1 - ρ) := by
    have e : ∑ b ∈ (Finset.range f).filter (fun b => b ≤ a), ρ ^ ((a - b) + (b - a)) =
        ∑ k ∈ ((Finset.range f).filter (fun b => b ≤ a)).image (fun b => a - b), ρ ^ k := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun b hb => ?_
        have := (Finset.mem_filter.1 hb).2
        rw [show b - a = 0 by omega, add_zero]
      · intro x hx y hy hxy
        have := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
        have := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
        simp only at hxy
        omega
    rw [e]
    have hsub : ((Finset.range f).filter (fun b => b ≤ a)).image (fun b => a - b) ⊆
        Finset.Ico 0 (a + 1) := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨b, _, rfl⟩ := hk
      rw [Finset.mem_Ico]
      omega
    calc _ ≤ ∑ k ∈ Finset.Ico 0 (a + 1), ρ ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg hρ0 k
      _ ≤ ρ ^ 0 / (1 - ρ) := geom_sum_Ico_le_of_lt_one hρ0 hρ1
      _ = 1 / (1 - ρ) := by rw [pow_zero]
  have p2 : ∑ b ∈ (Finset.range f).filter (fun b => ¬ b ≤ a), ρ ^ ((a - b) + (b - a)) ≤
      ρ / (1 - ρ) := by
    have e : ∑ b ∈ (Finset.range f).filter (fun b => ¬ b ≤ a), ρ ^ ((a - b) + (b - a)) =
        ∑ k ∈ ((Finset.range f).filter (fun b => ¬ b ≤ a)).image (fun b => b - a), ρ ^ k := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun b hb => ?_
        have := (Finset.mem_filter.1 hb).2
        rw [show a - b = 0 by omega, zero_add]
      · intro x hx y hy hxy
        have := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
        have := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
        simp only at hxy
        omega
    rw [e]
    have hsub : ((Finset.range f).filter (fun b => ¬ b ≤ a)).image (fun b => b - a) ⊆
        Finset.Ico 1 f := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨b, hb, rfl⟩ := hk
      rw [Finset.mem_filter, Finset.mem_range] at hb
      rw [Finset.mem_Ico]
      omega
    calc _ ≤ ∑ k ∈ Finset.Ico 1 f, ρ ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg hρ0 k
      _ ≤ ρ ^ 1 / (1 - ρ) := geom_sum_Ico_le_of_lt_one hρ0 hρ1
      _ = ρ / (1 - ρ) := by rw [pow_one]
  have h3 : 1 / (1 - ρ) + ρ / (1 - ρ) ≤ 6 := by
    rw [← add_div, div_le_iff₀ (by linarith)]
    linarith
  linarith

lemma card_filter_le_of_add (f g : ℕ) :
    ((Finset.range f).filter (fun a => f ≤ g + a)).card ≤ g := by
  have hsub : (Finset.range f).filter (fun a => f ≤ g + a) ⊆ Finset.Ico (f - g) f := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    rw [Finset.mem_Ico]
    omega
  have := Finset.card_le_card hsub
  rw [Nat.card_Ico] at this
  omega

lemma grid_le (f g1 g2 : ℕ) :
    ∑ a ∈ Finset.range f, ∑ b ∈ Finset.range f,
      ((if f ≤ g1 + a then (1 : ℝ) else 0) + (if f ≤ g2 + b then (1 : ℝ) else 0)) *
        (Real.sqrt (Fintype.card K))⁻¹ ^ ((a - b) + (b - a)) ≤ 6 * ((g1 : ℝ) + g2) := by
  set ρ := (Real.sqrt (Fintype.card K))⁻¹ with hρdef
  have hρ0 : 0 ≤ ρ := inv_nonneg.2 sqrt_card_pos.le
  simp_rw [add_mul, Finset.sum_add_distrib]
  have e1 : ∑ a ∈ Finset.range f, ∑ b ∈ Finset.range f,
      (if f ≤ g1 + a then (1 : ℝ) else 0) * ρ ^ ((a - b) + (b - a)) =
      ∑ a ∈ Finset.range f, (if f ≤ g1 + a then (1 : ℝ) else 0) *
        ∑ b ∈ Finset.range f, ρ ^ ((a - b) + (b - a)) := by
    simp_rw [Finset.mul_sum]
  have e2 : ∑ a ∈ Finset.range f, ∑ b ∈ Finset.range f,
      (if f ≤ g2 + b then (1 : ℝ) else 0) * ρ ^ ((a - b) + (b - a)) =
      ∑ b ∈ Finset.range f, (if f ≤ g2 + b then (1 : ℝ) else 0) *
        ∑ a ∈ Finset.range f, ρ ^ ((b - a) + (a - b)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [add_comm (a - b)]
  rw [e1, e2]
  have b1 : ∀ g : ℕ, ∑ a ∈ Finset.range f, (if f ≤ g + a then (1 : ℝ) else 0) *
      ∑ b ∈ Finset.range f, ρ ^ ((a - b) + (b - a)) ≤ 6 * g := by
    intro g
    calc _ ≤ ∑ a ∈ Finset.range f, (if f ≤ g + a then (1 : ℝ) else 0) * 6 := by
          refine Finset.sum_le_sum fun a _ => ?_
          refine mul_le_mul_of_nonneg_left (geom_dist_le a f) ?_
          split_ifs <;> norm_num
      _ = 6 * ((Finset.range f).filter (fun a => f ≤ g + a)).card := by
          rw [← Finset.sum_mul, Finset.sum_boole, mul_comm]
      _ ≤ 6 * g := by
          have := card_filter_le_of_add f g
          have : (((Finset.range f).filter (fun a => f ≤ g + a)).card : ℝ) ≤ g := by
            exact_mod_cast this
          linarith
  have := b1 g1
  have := b1 g2
  linarith

lemma cell_le {F G1 G2 : K[X]} (hG1 : G1.Monic) (hG2 : G2.Monic)
    (hc1 : IsCoprime G1 F) (hc2 : IsCoprime G2 F) {a b : ℕ} (ha : a < F.natDegree)
    (hb : b < F.natDegree) :
    ∑ A ∈ monicOfDegree K a, ∑ B ∈ monicOfDegree K b,
      (if AdjoinRoot.mk F (G1 * A) = AdjoinRoot.mk F (G2 * B) ∧ G1 * A ≠ G2 * B then
        wt K A * wt K B else 0) ≤
    ((if F.natDegree ≤ G1.natDegree + a then (1 : ℝ) else 0) +
      (if F.natDegree ≤ G2.natDegree + b then (1 : ℝ) else 0)) *
        (Real.sqrt (Fintype.card K))⁻¹ ^ ((a - b) + (b - a)) := by
  set r := Real.sqrt (Fintype.card K) with hr
  have hr0 : 0 < r := sqrt_card_pos
  set N : ℝ := ∑ A ∈ monicOfDegree K a, ∑ B ∈ monicOfDegree K b,
      (if AdjoinRoot.mk F (G1 * A) = AdjoinRoot.mk F (G2 * B) ∧ G1 * A ≠ G2 * B then
        (1 : ℝ) else 0) with hN
  have hT : ∑ A ∈ monicOfDegree K a, ∑ B ∈ monicOfDegree K b,
      (if AdjoinRoot.mk F (G1 * A) = AdjoinRoot.mk F (G2 * B) ∧ G1 * A ≠ G2 * B then
        wt K A * wt K B else 0) = (r ^ a)⁻¹ * (r ^ b)⁻¹ * N := by
    rw [hN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [wt_eq_of_natDegree (mem_monicOfDegree.1 hA).2, wt_eq_of_natDegree (mem_monicOfDegree.1 hB).2]
    split_ifs <;> ring
  have hq : ∀ n : ℕ, ((monicOfDegree K n).card : ℝ) = r ^ n * r ^ n := by
    intro n
    rw [card_monicOfDegree, ← mul_pow, ← sq, hr, sqrt_card_sq]
    push_cast
    rfl
  have hNa : N ≤ r ^ a * r ^ a := by
    rw [← hq, hN]
    calc _ ≤ ∑ A ∈ monicOfDegree K a, (1 : ℝ) := by
          refine Finset.sum_le_sum fun A hA => ?_
          rw [Finset.sum_boole]
          have : ((monicOfDegree K b).filter (fun B =>
              AdjoinRoot.mk F (G1 * A) = AdjoinRoot.mk F (G2 * B) ∧ G1 * A ≠ G2 * B)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro B hB B' hB'
            rw [Finset.mem_filter, mem_monicOfDegree] at hB hB'
            exact rel_unique_right hc2 hB.2.1 hB'.2.1 (hB.1.2 ▸ hb) (hB'.1.2 ▸ hb)
          exact_mod_cast this
      _ = _ := by rw [Finset.sum_const, nsmul_one]
  have hNb : N ≤ r ^ b * r ^ b := by
    rw [← hq, hN, Finset.sum_comm]
    calc _ ≤ ∑ B ∈ monicOfDegree K b, (1 : ℝ) := by
          refine Finset.sum_le_sum fun B hB => ?_
          rw [Finset.sum_boole]
          have : ((monicOfDegree K a).filter (fun A =>
              AdjoinRoot.mk F (G1 * A) = AdjoinRoot.mk F (G2 * B) ∧ G1 * A ≠ G2 * B)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro A hA A' hA'
            rw [Finset.mem_filter, mem_monicOfDegree] at hA hA'
            exact rel_unique_left hc1 hA.2.1 hA'.2.1 (hA.1.2 ▸ ha) (hA'.1.2 ▸ ha)
          exact_mod_cast this
      _ = _ := by rw [Finset.sum_const, nsmul_one]
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> norm_num
  rw [hT]
  by_cases hc : F.natDegree ≤ G1.natDegree + a ∨ F.natDegree ≤ G2.natDegree + b
  · have hI : 1 ≤ (if F.natDegree ≤ G1.natDegree + a then (1 : ℝ) else 0) +
        (if F.natDegree ≤ G2.natDegree + b then (1 : ℝ) else 0) := by
      rcases hc with h | h
      · rw [if_pos h]
        split_ifs <;> norm_num
      · rw [if_pos h]
        split_ifs <;> norm_num
    have hmain : (r ^ a)⁻¹ * (r ^ b)⁻¹ * N ≤ r⁻¹ ^ ((a - b) + (b - a)) := by
      rw [inv_pow]
      rcases le_total a b with h | h
      · rw [show a - b = 0 by omega, zero_add]
        have e : r ^ b = r ^ a * r ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' h]
        rw [e]
        have h1 : 0 < r ^ a := pow_pos hr0 a
        have h2 : 0 < r ^ (b - a) := pow_pos hr0 _
        calc (r ^ a)⁻¹ * (r ^ a * r ^ (b - a))⁻¹ * N
            ≤ (r ^ a)⁻¹ * (r ^ a * r ^ (b - a))⁻¹ * (r ^ a * r ^ a) :=
              mul_le_mul_of_nonneg_left hNa (by positivity)
          _ = (r ^ (b - a))⁻¹ := by field_simp
      · rw [show b - a = 0 by omega, add_zero]
        have e : r ^ a = r ^ b * r ^ (a - b) := by rw [← pow_add, Nat.add_sub_cancel' h]
        rw [e]
        have h1 : 0 < r ^ b := pow_pos hr0 b
        have h2 : 0 < r ^ (a - b) := pow_pos hr0 _
        calc (r ^ b * r ^ (a - b))⁻¹ * (r ^ b)⁻¹ * N
            ≤ (r ^ b * r ^ (a - b))⁻¹ * (r ^ b)⁻¹ * (r ^ b * r ^ b) :=
              mul_le_mul_of_nonneg_left hNb (by positivity)
          _ = (r ^ (a - b))⁻¹ := by field_simp
    have hp : 0 ≤ r⁻¹ ^ ((a - b) + (b - a)) := pow_nonneg (inv_nonneg.2 hr0.le) _
    nlinarith
  · have hzero : N = 0 := by
      rw [hN]
      refine Finset.sum_eq_zero fun A hA => Finset.sum_eq_zero fun B hB => ?_
      rw [if_neg]
      rintro ⟨h1, h2⟩
      have hA' := mem_monicOfDegree.1 hA
      have hB' := mem_monicOfDegree.1 hB
      have := rel_deg hG1 hG2 hA'.1 hB'.1 h1 h2
      rw [hA'.2, hB'.2] at this
      exact hc this
    rw [hzero, mul_zero]
    have hp : 0 ≤ r⁻¹ ^ ((a - b) + (b - a)) := pow_nonneg (inv_nonneg.2 hr0.le) _
    have : 0 ≤ (if F.natDegree ≤ G1.natDegree + a then (1 : ℝ) else 0) +
        (if F.natDegree ≤ G2.natDegree + b then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    positivity

lemma NE_bound {F G1 G2 : K[X]} (hG1 : G1.Monic) (hG2 : G2.Monic)
    (hc1 : IsCoprime G1 F) (hc2 : IsCoprime G2 F) :
    ∑ A ∈ CopF F F.natDegree, ∑ B ∈ CopF F F.natDegree,
      (if AdjoinRoot.mk F (G1 * A) = AdjoinRoot.mk F (G2 * B) ∧ G1 * A ≠ G2 * B then
        wt K A * wt K B else 0) ≤ 6 * ((G1.natDegree : ℝ) + G2.natDegree) := by
  have hnn : ∀ A B : K[X], 0 ≤ (if AdjoinRoot.mk F (G1 * A) = AdjoinRoot.mk F (G2 * B) ∧
      G1 * A ≠ G2 * B then wt K A * wt K B else 0) := by
    intro A B
    split_ifs
    · exact mul_nonneg (wt_nonneg A) (wt_nonneg B)
    · exact le_rfl
  calc _ ≤ ∑ A ∈ CopF F F.natDegree, ∑ B ∈ Mon K F.natDegree,
        (if AdjoinRoot.mk F (G1 * A) = AdjoinRoot.mk F (G2 * B) ∧ G1 * A ≠ G2 * B then
          wt K A * wt K B else 0) :=
        Finset.sum_le_sum fun A _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun B _ _ => hnn A B
    _ ≤ ∑ A ∈ Mon K F.natDegree, ∑ B ∈ Mon K F.natDegree,
        (if AdjoinRoot.mk F (G1 * A) = AdjoinRoot.mk F (G2 * B) ∧ G1 * A ≠ G2 * B then
          wt K A * wt K B else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A _ _ =>
          Finset.sum_nonneg fun B _ => hnn A B
    _ = ∑ a ∈ Finset.range F.natDegree, ∑ b ∈ Finset.range F.natDegree,
        ∑ A ∈ monicOfDegree K a, ∑ B ∈ monicOfDegree K b,
        (if AdjoinRoot.mk F (G1 * A) = AdjoinRoot.mk F (G2 * B) ∧ G1 * A ≠ G2 * B then
          wt K A * wt K B else 0) := by
        rw [sum_Mon]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_congr rfl fun A _ => sum_Mon _ _]
        exact Finset.sum_comm
    _ ≤ ∑ a ∈ Finset.range F.natDegree, ∑ b ∈ Finset.range F.natDegree,
        ((if F.natDegree ≤ G1.natDegree + a then (1 : ℝ) else 0) +
          (if F.natDegree ≤ G2.natDegree + b then (1 : ℝ) else 0)) *
            (Real.sqrt (Fintype.card K))⁻¹ ^ ((a - b) + (b - a)) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
          cell_le hG1 hG2 hc1 hc2 (Finset.mem_range.1 ha) (Finset.mem_range.1 hb)
    _ ≤ 6 * ((G1.natDegree : ℝ) + G2.natDegree) := grid_le _ _ _

end NESec


section B2sec

variable {K : Type} [Field K] [Fintype K]

lemma W_eq {R : K[X]} {t1 t2 : Finset K[X]} (h1 : t1 ⊆ primeDivisors R)
    (h2 : t2 ⊆ primeDivisors R) :
    wt K (Gp t1) * wt K (Gp t2) * (wt K (Gp (t1 \ t2)) * wt K (Gp (t2 \ t1))) =
      ∏ P ∈ t1 ∪ t2, wt K P ^ 2 := by
  rw [wt_Gp h1, wt_Gp h2, wt_Gp (Finset.sdiff_subset.trans h1),
    wt_Gp (Finset.sdiff_subset.trans h2)]
  have e1 : ∏ P ∈ t1 ∪ t2, wt K P = (∏ P ∈ t2 \ t1, wt K P) * ∏ P ∈ t1, wt K P := by
    rw [← Finset.prod_sdiff (Finset.subset_union_left : t1 ⊆ t1 ∪ t2), Finset.union_sdiff_left]
  have e2 : ∏ P ∈ t1 ∪ t2, wt K P = (∏ P ∈ t1 \ t2, wt K P) * ∏ P ∈ t2, wt K P := by
    rw [← Finset.prod_sdiff (Finset.subset_union_right : t2 ⊆ t1 ∪ t2), Finset.union_sdiff_right]
  rw [Finset.prod_pow, sq]
  nth_rewrite 1 [e1]
  rw [e2]
  ring

lemma W_le {R : K[X]} {t1 t2 : Finset K[X]} (h1 : t1 ⊆ primeDivisors R)
    (h2 : t2 ⊆ primeDivisors R) :
    ∏ P ∈ t1 ∪ t2, wt K P ^ 2 ≤ wt K (Gp t1) * wt K (Gp t2) := by
  rw [← W_eq h1 h2]
  have a := wt_nonneg (K := K) (Gp t1)
  have b := wt_nonneg (K := K) (Gp t2)
  have d := wt_le_one (K := K) (Gp (t1 \ t2))
  have e := wt_nonneg (K := K) (Gp (t2 \ t1))
  have f := wt_le_one (K := K) (Gp (t2 \ t1))
  have : wt K (Gp (t1 \ t2)) * wt K (Gp (t2 \ t1)) ≤ 1 := mul_le_one₀ d e f
  have hab := mul_nonneg a b
  calc wt K (Gp t1) * wt K (Gp t2) * (wt K (Gp (t1 \ t2)) * wt K (Gp (t2 \ t1)))
      ≤ wt K (Gp t1) * wt K (Gp t2) * 1 := mul_le_mul_of_nonneg_left this hab
    _ = _ := mul_one _

noncomputable def Qs (F : K[X]) (t1 t2 : Finset K[X]) : ℝ :=
  ∑ A ∈ CopF F F.natDegree, ∑ B ∈ CopF F F.natDegree,
    (if AdjoinRoot.mk F (Gp t1 * A) = AdjoinRoot.mk F (Gp t2 * B) then wt K A * wt K B else 0)

lemma B2_eq (s' : Finset K[X]) (F : K[X]) :
    B2 (K := K) s' F = ∑ t1 ∈ s'.powerset, ∑ t2 ∈ s'.powerset,
      (-1 : ℝ) ^ t1.card * (-1 : ℝ) ^ t2.card * (wt K (Gp t1) * wt K (Gp t2) * Qs F t1 t2) := by
  rw [B2, idx]
  simp only [Finset.sum_product]
  refine Finset.sum_congr rfl fun t1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t2 _ => ?_
  rw [Qs]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  simp only [cf]
  split_ifs <;> ring

lemma Qs_eq (F : K[X]) (t1 t2 : Finset K[X]) :
    Qs F t1 t2 = (∑ A ∈ CopF F F.natDegree, ∑ B ∈ CopF F F.natDegree,
      (if Gp t1 * A = Gp t2 * B then wt K A * wt K B else 0)) +
      ∑ A ∈ CopF F F.natDegree, ∑ B ∈ CopF F F.natDegree,
      (if AdjoinRoot.mk F (Gp t1 * A) = AdjoinRoot.mk F (Gp t2 * B) ∧ Gp t1 * A ≠ Gp t2 * B then
        wt K A * wt K B else 0) := by
  rw [Qs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases h : Gp t1 * A = Gp t2 * B
  · rw [if_pos (congrArg _ h), if_pos h, if_neg (fun h' => h'.2 h), add_zero]
  · rw [if_neg h, zero_add]
    by_cases h2 : AdjoinRoot.mk F (Gp t1 * A) = AdjoinRoot.mk F (Gp t2 * B)
    · rw [if_pos h2, if_pos ⟨h2, h⟩]
    · rw [if_neg h2, if_neg (fun h' => h2 h'.1)]

lemma cast_sub_bound (f M : ℕ) :
    0 ≤ (f : ℝ) - ((f - M : ℕ) : ℝ) ∧ (f : ℝ) - ((f - M : ℕ) : ℝ) ≤ M := by
  rcases le_total M f with h | h
  · rw [Nat.cast_sub h]
    constructor <;> linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_zero]
    exact ⟨Nat.cast_nonneg f, by exact_mod_cast h⟩

lemma term_bound {R F : K[X]} (hF : F.Monic) {t1 t2 : Finset K[X]}
    (h1 : t1 ⊆ primeDivisors R) (h2 : t2 ⊆ primeDivisors R)
    (h1F : ∀ P ∈ t1, ¬ P ∣ F) (h2F : ∀ P ∈ t2, ¬ P ∣ F) :
    |(-1 : ℝ) ^ t1.card * (-1 : ℝ) ^ t2.card *
      (wt K (Gp t1) * wt K (Gp t2) * Qs F t1 t2 -
        (∏ P ∈ t1 ∪ t2, wt K P ^ 2) * (PiF F * F.natDegree))| ≤
      wt K (Gp t1) * wt K (Gp t2) *
        (LamF F + 7 * (((Gp t1).natDegree : ℝ) + (Gp t2).natDegree)) := by
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow, one_mul, one_mul,
    Qs_eq, Ex_eval h1 h2 h1F h2F, ← W_eq h1 h2]
  set NE := ∑ A ∈ CopF F F.natDegree, ∑ B ∈ CopF F F.natDegree,
      (if AdjoinRoot.mk F (Gp t1 * A) = AdjoinRoot.mk F (Gp t2 * B) ∧ Gp t1 * A ≠ Gp t2 * B then
        wt K A * wt K B else 0) with hNEdef
  have hNE := NE_bound (K := K) (monic_Gp h1) (monic_Gp h2) (isCoprime_Gp h1 h1F)
    (isCoprime_Gp h2 h2F) (F := F)
  rw [← hNEdef] at hNE
  have hNE0 : 0 ≤ NE := Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ => by
    split_ifs
    · exact mul_nonneg (wt_nonneg A) (wt_nonneg B)
    · exact le_rfl
  set M := max (Gp (t1 \ t2)).natDegree (Gp (t2 \ t1)).natDegree with hM
  set m := F.natDegree - M with hm
  have hMle : (M : ℝ) ≤ ((Gp t1).natDegree : ℝ) + (Gp t2).natDegree := by
    have a1 := natDegree_Gp_le h1 (Finset.sdiff_subset : t1 \ t2 ⊆ t1)
    have a2 := natDegree_Gp_le h2 (Finset.sdiff_subset : t2 \ t1 ⊆ t2)
    have : M ≤ (Gp t1).natDegree + (Gp t2).natDegree := by
      rw [hM]
      rcases le_total (Gp (t1 \ t2)).natDegree (Gp (t2 \ t1)).natDegree with h | h
      · rw [max_eq_right h]
        omega
      · rw [max_eq_left h]
        omega
    exact_mod_cast this
  have hD := DF_approx (K := K) hF m
  have hfm := cast_sub_bound F.natDegree M
  rw [← hm] at hfm
  have hP0 := PiF_nonneg (K := K) F
  have hP1 := PiF_le_one (K := K) F
  have hX : |DF F m - PiF F * F.natDegree| ≤
      LamF F + (((Gp t1).natDegree : ℝ) + (Gp t2).natDegree) := by
    have e : DF F m - PiF F * F.natDegree =
        (DF F m - PiF F * m) - PiF F * ((F.natDegree : ℝ) - m) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hP0 hfm.1)]
    have : PiF F * ((F.natDegree : ℝ) - m) ≤ (F.natDegree : ℝ) - m := by
      nlinarith [hfm.1]
    linarith [hfm.2]
  set W := wt K (Gp t1) * wt K (Gp t2) * (wt K (Gp (t1 \ t2)) * wt K (Gp (t2 \ t1))) with hW
  have hWle : W ≤ wt K (Gp t1) * wt K (Gp t2) := by
    rw [hW, W_eq h1 h2]
    exact W_le h1 h2
  have hW0 : 0 ≤ W := by
    rw [hW]
    have := wt_nonneg (K := K) (Gp t1)
    have := wt_nonneg (K := K) (Gp t2)
    have := wt_nonneg (K := K) (Gp (t1 \ t2))
    have := wt_nonneg (K := K) (Gp (t2 \ t1))
    positivity
  have hG0 : 0 ≤ wt K (Gp t1) * wt K (Gp t2) :=
    mul_nonneg (wt_nonneg _) (wt_nonneg _)
  have e : wt K (Gp t1) * wt K (Gp t2) *
      (wt K (Gp (t1 \ t2)) * wt K (Gp (t2 \ t1)) * DF F m + NE) - W * (PiF F * F.natDegree) =
      W * (DF F m - PiF F * F.natDegree) + wt K (Gp t1) * wt K (Gp t2) * NE := by
    rw [hW]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hW0, abs_of_nonneg (mul_nonneg hG0 hNE0)]
  have hX0 : 0 ≤ |DF F m - PiF F * F.natDegree| := abs_nonneg _
  have s1 : W * |DF F m - PiF F * F.natDegree| ≤
      wt K (Gp t1) * wt K (Gp t2) * (LamF F + (((Gp t1).natDegree : ℝ) + (Gp t2).natDegree)) :=
    (mul_le_mul_of_nonneg_right hWle hX0).trans (mul_le_mul_of_nonneg_left hX hG0)
  have s2 : wt K (Gp t1) * wt K (Gp t2) * NE ≤
      wt K (Gp t1) * wt K (Gp t2) * (6 * (((Gp t1).natDegree : ℝ) + (Gp t2).natDegree)) :=
    mul_le_mul_of_nonneg_left hNE hG0
  nlinarith

lemma B2_approx {R F : K[X]} (hF : F.Monic) {s' : Finset K[X]} (hs' : s' ⊆ primeDivisors R)
    (hs'F : ∀ P ∈ s', ¬ P ∣ F) :
    |B2 (K := K) s' F - PiF F * F.natDegree * ∏ P ∈ s', (1 - wt K P ^ 2)| ≤
      (LamF F + 14 * ∑ P ∈ s', (P.natDegree : ℝ) * wt K P) * (∏ P ∈ s', (1 + wt K P)) ^ 2 := by
  have e2 : PiF F * F.natDegree * ∏ P ∈ s', (1 - wt K P ^ 2) =
      ∑ t1 ∈ s'.powerset, ∑ t2 ∈ s'.powerset, (-1 : ℝ) ^ t1.card * (-1 : ℝ) ^ t2.card *
        ((∏ P ∈ t1 ∪ t2, wt K P ^ 2) * (PiF F * F.natDegree)) := by
    rw [← pair_identity s' (fun P => wt K P ^ 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    ring
  have e3 : B2 (K := K) s' F - PiF F * F.natDegree * ∏ P ∈ s', (1 - wt K P ^ 2) =
      ∑ t1 ∈ s'.powerset, ∑ t2 ∈ s'.powerset, (-1 : ℝ) ^ t1.card * (-1 : ℝ) ^ t2.card *
        (wt K (Gp t1) * wt K (Gp t2) * Qs F t1 t2 -
          (∏ P ∈ t1 ∪ t2, wt K P ^ 2) * (PiF F * F.natDegree)) := by
    rw [B2_eq, e2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    ring
  rw [e3]
  have hsum : ∑ t1 ∈ s'.powerset, ∑ t2 ∈ s'.powerset, wt K (Gp t1) * wt K (Gp t2) *
      (LamF F + 7 * (((Gp t1).natDegree : ℝ) + (Gp t2).natDegree)) =
      LamF F * ((∑ t ∈ s'.powerset, wt K (Gp t)) * ∑ t ∈ s'.powerset, wt K (Gp t)) +
        7 * ((∑ t ∈ s'.powerset, wt K (Gp t) * ((Gp t).natDegree : ℝ)) *
          ∑ t ∈ s'.powerset, wt K (Gp t)) +
        7 * ((∑ t ∈ s'.powerset, wt K (Gp t)) *
          ∑ t ∈ s'.powerset, wt K (Gp t) * ((Gp t).natDegree : ℝ)) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    ring
  set S0 := ∑ t ∈ s'.powerset, wt K (Gp t) with hS0
  set S1 := ∑ t ∈ s'.powerset, wt K (Gp t) * ((Gp t).natDegree : ℝ) with hS1
  have hS0e : S0 = ∏ P ∈ s', (1 + wt K P) := sum_wt_Gp hs'
  have hS1le := sum_wt_Gp_deg (K := K) hs'
  rw [← hS1] at hS1le
  have hPw0 : 0 ≤ ∏ P ∈ s', (1 + wt K P) :=
    Finset.prod_nonneg fun P _ => by linarith [wt_nonneg (K := K) P]
  have hL0 := LamF_nonneg (K := K) F
  calc _ ≤ ∑ t1 ∈ s'.powerset, ∑ t2 ∈ s'.powerset, |(-1 : ℝ) ^ t1.card * (-1 : ℝ) ^ t2.card *
        (wt K (Gp t1) * wt K (Gp t2) * Qs F t1 t2 -
          (∏ P ∈ t1 ∪ t2, wt K P ^ 2) * (PiF F * F.natDegree))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun t1 _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ t1 ∈ s'.powerset, ∑ t2 ∈ s'.powerset, wt K (Gp t1) * wt K (Gp t2) *
        (LamF F + 7 * (((Gp t1).natDegree : ℝ) + (Gp t2).natDegree)) := by
        refine Finset.sum_le_sum fun t1 ht1 => Finset.sum_le_sum fun t2 ht2 => ?_
        have ht1' := Finset.mem_powerset.1 ht1
        have ht2' := Finset.mem_powerset.1 ht2
        exact term_bound hF (ht1'.trans hs') (ht2'.trans hs') (fun P hP => hs'F P (ht1' hP))
          (fun P hP => hs'F P (ht2' hP))
    _ = LamF F * (S0 * S0) + 7 * (S1 * S0) + 7 * (S0 * S1) := hsum
    _ ≤ _ := by
        rw [hS0e]
        nlinarith [mul_le_mul_of_nonneg_right hS1le hPw0]

end B2sec

section PerS

variable {K : Type} [Field K] [Fintype K]

noncomputable def Fs (R : K[X]) (s : Finset K[X]) : K[X] := R /ₘ Gp s

noncomputable def Ss (R : K[X]) (s : Finset K[X]) : Finset K[X] := s.filter (fun P => ¬ P ∣ Fs R s)

omit [Fintype K] in
lemma Fs_mul {R : K[X]} {s : Finset K[X]} (hs : s ⊆ primeDivisors R) : Fs R s * Gp s = R :=
  divByMonic_mul_eq (monic_Gp hs) (prod_dvd_of_subset hs)

omit [Fintype K] in
lemma Fs_monic {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    (Fs R s).Monic :=
  quo_monic hR hs

omit [Fintype K] in
lemma natDegree_Fs {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    (Fs R s).natDegree + (Gp s).natDegree = R.natDegree := by
  conv_rhs => rw [← Fs_mul hs]
  rw [(Fs_monic hR hs).natDegree_mul (monic_Gp hs)]

omit [Fintype K] in
lemma mem_of_dvd_Gp {R P : K[X]} {s : Finset K[X]} (hs : s ⊆ primeDivisors R)
    (hP : P ∈ primeDivisors R) (h : P ∣ Gp s) : P ∈ s := by
  by_contra hPs
  have hc := isCoprime_prod_of_not_mem hs hP hPs
  exact (irreducible_of_mem_primeDivisors hP).not_isUnit (hc.isUnit_of_dvd' h dvd_rfl)

omit [Fintype K] in
lemma dvd_Fs_of_not_mem {R P : K[X]} {s : Finset K[X]} (hs : s ⊆ primeDivisors R)
    (hP : P ∈ primeDivisors R) (hPs : P ∉ s) : P ∣ Fs R s := by
  have hdvd : P ∣ Fs R s * Gp s := by
    rw [Fs_mul hs]
    exact dvd_of_mem_primeDivisors hP
  rcases (irreducible_of_mem_primeDivisors hP).prime.dvd_or_dvd hdvd with h | h
  · exact h
  · exact absurd (mem_of_dvd_Gp hs hP h) hPs

omit [Fintype K] in
lemma Ss_subset (R : K[X]) (s : Finset K[X]) : Ss R s ⊆ s := Finset.filter_subset _ _

omit [Fintype K] in
lemma not_dvd_of_mem_Ss {R P : K[X]} {s : Finset K[X]} (h : P ∈ Ss R s) : ¬ P ∣ Fs R s :=
  (Finset.mem_filter.1 h).2

omit [Fintype K] in
lemma hcop_Fs {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) (A : K[X]) :
    IsCoprime A R ↔ IsCoprime A (Fs R s) ∧ ∀ P ∈ Ss R s, ¬ P ∣ A := by
  constructor
  · intro h
    refine ⟨h.of_isCoprime_of_dvd_right ⟨Gp s, (Fs_mul hs).symm⟩, fun P hP => ?_⟩
    exact not_dvd_of_isCoprime h (hs (Ss_subset R s hP))
  · rintro ⟨h1, h2⟩
    refine isCoprime_of_forall hR.ne_zero fun P hP hPA => ?_
    by_cases hPF : P ∣ Fs R s
    · have hPF' : P ∈ primeDivisors (Fs R s) :=
        (mem_primeDivisors_iff (Fs_monic hR hs).ne_zero).2
          ⟨monic_of_mem_primeDivisors hP, irreducible_of_mem_primeDivisors hP, hPF⟩
      exact not_dvd_of_isCoprime h1 hPF' hPA
    · have hPs : P ∈ s := by
        by_contra hPs
        exact hPF (dvd_Fs_of_not_mem hs hP hPs)
      exact h2 P (Finset.mem_filter.2 ⟨hPs, hPF⟩) hPA

omit [Fintype K] in
lemma primes_Fs {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    primeDivisors (Fs R s) = primeDivisors R \ Ss R s := by
  ext P
  rw [Finset.mem_sdiff, mem_primeDivisors_iff (Fs_monic hR hs).ne_zero,
    mem_primeDivisors_iff hR.ne_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2, h3.trans ⟨Gp s, (Fs_mul hs).symm⟩⟩, fun h => not_dvd_of_mem_Ss h h3⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨h1, h2, ?_⟩
    have hP : P ∈ primeDivisors R := (mem_primeDivisors_iff hR.ne_zero).2 ⟨h1, h2, h3⟩
    by_cases hPs : P ∈ s
    · by_contra hPF
      exact h4 (Finset.mem_filter.2 ⟨hPs, hPF⟩)
    · exact dvd_Fs_of_not_mem hs hP hPs

omit [Fintype K] in
lemma primes_Fs_subset {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    primeDivisors (Fs R s) ⊆ primeDivisors R := by
  rw [primes_Fs hR hs]
  exact Finset.sdiff_subset

lemma PiF_Fs_mul {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    PiF (Fs R s) * ∏ P ∈ Ss R s, (1 - wt K P ^ 2) = PiF R := by
  rw [PiF, PiF, primes_Fs hR hs]
  exact Finset.prod_sdiff ((Ss_subset R s).trans hs)

lemma card_adjoinRoot {F : K[X]} (hF : F.Monic) :
    Nat.card (AdjoinRoot F) = Fintype.card K ^ F.natDegree := by
  have := hF.finite_adjoinRoot
  rw [Module.natCard_eq_pow_finrank (K := K), (AdjoinRoot.powerBasis' hF).finrank,
    AdjoinRoot.powerBasis'_dim, Nat.card_eq_fintype_card]

lemma card_units_le {F : K[X]} (hF : F.Monic) :
    (Nat.card (AdjoinRoot F)ˣ : ℝ) ≤ (Fintype.card K : ℝ) ^ F.natDegree := by
  have := finite_adjoinRoot hF
  have h : Nat.card (AdjoinRoot F)ˣ ≤ Nat.card (AdjoinRoot F) :=
    Nat.card_le_card_of_injective _ Units.val_injective
  rw [card_adjoinRoot hF] at h
  exact_mod_cast h

noncomputable def LamR (R : K[X]) : ℝ :=
  (∑ P ∈ primeDivisors R, (P.natDegree : ℝ) * wt K P ^ 2) *
    ∏ P ∈ primeDivisors R, (1 + wt K P ^ 2)

lemma LamF_Fs_le {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    LamF (Fs R s) ≤ LamR R := by
  refine (LamF_le _).trans ?_
  have hsub := primes_Fs_subset hR hs
  have h1 : ∑ P ∈ primeDivisors (Fs R s), (P.natDegree : ℝ) * wt K P ^ 2 ≤
      ∑ P ∈ primeDivisors R, (P.natDegree : ℝ) * wt K P ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun P _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have h2 : ∏ P ∈ primeDivisors (Fs R s), (1 + wt K P ^ 2) ≤
      ∏ P ∈ primeDivisors R, (1 + wt K P ^ 2) :=
    prod_le_prod_of_subset_one_le hsub _ fun P _ => by nlinarith [sq_nonneg (wt K P)]
  have h3 : 0 ≤ ∑ P ∈ primeDivisors (Fs R s), (P.natDegree : ℝ) * wt K P ^ 2 :=
    Finset.sum_nonneg fun P _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have h4 : 0 ≤ ∏ P ∈ primeDivisors R, (1 + wt K P ^ 2) :=
    Finset.prod_nonneg fun P _ => by nlinarith [sq_nonneg (wt K P)]
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun P _ => by nlinarith [sq_nonneg (wt K P)])
    (h3.trans h1)

lemma LamR_nonneg (R : K[X]) : 0 ≤ LamR R :=
  mul_nonneg (Finset.sum_nonneg fun P _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (Finset.prod_nonneg fun P _ => by nlinarith [sq_nonneg (wt K P)])

theorem per_s {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    |(Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ) * T R (Fs R s) - WR R ^ 2 -
        (Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ) * PiF R * (Fs R s).natDegree| ≤
      (Fintype.card K : ℝ) ^ (Fs R s).natDegree *
        ((LamR R + 14 * ∑ P ∈ s, (P.natDegree : ℝ) * wt K P) * (4 : ℝ) ^ s.card + 6) := by
  have hF := Fs_monic hR hs
  have hs' : Ss R s ⊆ primeDivisors R := (Ss_subset R s).trans hs
  have hdeg : (Fs R s).natDegree + (Gp (Ss R s)).natDegree ≤ R.natDegree := by
    have := natDegree_Gp_le hs (Ss_subset R s)
    have := natDegree_Fs hR hs
    omega
  have hkey := key_identity hF hs' (fun P hP => not_dvd_of_mem_Ss hP) (hcop_Fs hR hs) hdeg
  set φ := (Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ) with hφ
  have hφ0 : 0 ≤ φ := Nat.cast_nonneg _
  have hφq := card_units_le (K := K) hF
  rw [← hφ] at hφq
  have hB2 := B2_approx (K := K) hF hs' (fun P hP => not_dvd_of_mem_Ss hP)
  have hB1 := B1_sq_le (K := K) (F := Fs R s) hs'
  have e : φ * T R (Fs R s) - WR R ^ 2 - φ * PiF R * (Fs R s).natDegree =
      φ * (B2 (K := K) (Ss R s) (Fs R s) - PiF (Fs R s) * (Fs R s).natDegree *
        ∏ P ∈ Ss R s, (1 - wt K P ^ 2)) - B1 (K := K) (Ss R s) (Fs R s) ^ 2 := by
    rw [hkey, ← PiF_Fs_mul hR hs]
    ring
  rw [e]
  have hq0 : 0 ≤ (Fintype.card K : ℝ) ^ (Fs R s).natDegree := pow_nonneg (Nat.cast_nonneg _) _
  have hL := LamF_Fs_le hR hs
  have hσ : ∑ P ∈ Ss R s, (P.natDegree : ℝ) * wt K P ≤ ∑ P ∈ s, (P.natDegree : ℝ) * wt K P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Ss_subset R s) fun P _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (wt_nonneg P)
  have hPw : (∏ P ∈ Ss R s, (1 + wt K P)) ^ 2 ≤ (4 : ℝ) ^ s.card := by
    have a1 : ∏ P ∈ Ss R s, (1 + wt K P) ≤ ∏ P ∈ s, (1 + wt K P) :=
      prod_le_prod_of_subset_one_le (Ss_subset R s) _ fun P _ => by
        linarith [wt_nonneg (K := K) P]
    have a0 : 0 ≤ ∏ P ∈ Ss R s, (1 + wt K P) :=
      Finset.prod_nonneg fun P _ => by linarith [wt_nonneg (K := K) P]
    have a2 : (∏ P ∈ s, (1 + wt K P)) ^ 2 ≤ (4 : ℝ) ^ s.card := by
      rw [← Finset.prod_pow, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun P _ => sq_nonneg _) fun P _ => ?_
      have := wt_le_one (K := K) P
      have := wt_nonneg (K := K) P
      nlinarith
    exact (pow_le_pow_left₀ a0 a1 2).trans a2
  have hP4 : 0 ≤ (4 : ℝ) ^ s.card := by positivity
  have hσ0 : 0 ≤ ∑ P ∈ Ss R s, (P.natDegree : ℝ) * wt K P :=
    Finset.sum_nonneg fun P _ => mul_nonneg (Nat.cast_nonneg _) (wt_nonneg P)
  have hLF0 := LamF_nonneg (K := K) (Fs R s)
  have hPw0 : 0 ≤ (∏ P ∈ Ss R s, (1 + wt K P)) ^ 2 := sq_nonneg _
  have hbig : (LamF (Fs R s) + 14 * ∑ P ∈ Ss R s, (P.natDegree : ℝ) * wt K P) *
      (∏ P ∈ Ss R s, (1 + wt K P)) ^ 2 ≤
      (LamR R + 14 * ∑ P ∈ s, (P.natDegree : ℝ) * wt K P) * (4 : ℝ) ^ s.card :=
    mul_le_mul (by linarith) hPw hPw0 (by linarith [LamR_nonneg (K := K) R])
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hφ0, abs_of_nonneg (sq_nonneg (B1 (K := K) (Ss R s) (Fs R s)))]
  have hA0 : 0 ≤ |B2 (K := K) (Ss R s) (Fs R s) - PiF (Fs R s) * (Fs R s).natDegree *
      ∏ P ∈ Ss R s, (1 - wt K P ^ 2)| := abs_nonneg _
  have t1 : φ * |B2 (K := K) (Ss R s) (Fs R s) - PiF (Fs R s) * (Fs R s).natDegree *
      ∏ P ∈ Ss R s, (1 - wt K P ^ 2)| ≤
      (Fintype.card K : ℝ) ^ (Fs R s).natDegree *
        ((LamR R + 14 * ∑ P ∈ s, (P.natDegree : ℝ) * wt K P) * (4 : ℝ) ^ s.card) :=
    mul_le_mul hφq (hB2.trans hbig) hA0 hq0
  nlinarith

end PerS


section SumS

variable {K : Type} [Field K] [Fintype K]

lemma sum_sign_eq_zero {ι : Type*} (s : Finset ι) (hs : s.Nonempty) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = 0 := by
  have h := prod_one_sub_eq s (fun _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one, sub_self] at h
  rw [h]
  obtain ⟨a, ha⟩ := hs
  exact Finset.prod_eq_zero ha rfl

omit [Fintype K] in
lemma primes_nonempty {R : K[X]} (hR : R.Monic) (hn : 0 < R.natDegree) :
    (primeDivisors R).Nonempty := by
  rw [primeDivisors, Multiset.toFinset_nonempty]
  intro h
  rw [UniqueFactorizationMonoid.normalizedFactors_eq_zero_iff hR.ne_zero] at h
  exact absurd (natDegree_eq_zero_of_isUnit h) hn.ne'

noncomputable def X4 (R : K[X]) : ℝ := ∏ P ∈ primeDivisors R, (1 + 4 * wt K P ^ 2)

noncomputable def Sig1 (R : K[X]) : ℝ := ∑ P ∈ primeDivisors R, (P.natDegree : ℝ) * wt K P ^ 2

noncomputable def ErrR (R : K[X]) : ℝ := X4 R * (LamR R + 6 + 60 * Sig1 R)

lemma pow_Fs {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    (Fintype.card K : ℝ) ^ (Fs R s).natDegree =
      (Fintype.card K : ℝ) ^ R.natDegree * ∏ P ∈ s, wt K P ^ 2 := by
  rw [Finset.prod_pow, ← wt_Gp hs, wt_sq, ← natDegree_Fs hR hs, pow_add]
  have : (0 : ℝ) < (Fintype.card K : ℝ) ^ (Gp s).natDegree :=
    pow_pos (by linarith [two_le_card (K := K)]) _
  field_simp

lemma per_term {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    |(-1 : ℝ) ^ s.card * (((Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ) * T R (Fs R s) - WR R ^ 2 -
        (Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ) * PiF R * (Fs R s).natDegree) -
        (Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ) * PiF R * (Gp s).natDegree)| ≤
      (Fintype.card K : ℝ) ^ R.natDegree * ((∏ P ∈ s, (4 * wt K P ^ 2)) *
        (LamR R + 6 + ∑ P ∈ s, 15 * (P.natDegree : ℝ))) := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hF := Fs_monic hR hs
  have h1 := per_s (K := K) hR hs
  have hφq := card_units_le (K := K) hF
  have hφ0 : (0 : ℝ) ≤ (Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ) := Nat.cast_nonneg _
  have hP0 := PiF_nonneg (K := K) R
  have hP1 := PiF_le_one (K := K) R
  have hg0 : (0 : ℝ) ≤ (Gp s).natDegree := Nat.cast_nonneg _
  have hq0 : 0 ≤ (Fintype.card K : ℝ) ^ (Fs R s).natDegree := pow_nonneg (Nat.cast_nonneg _) _
  have h2 : (Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ) * PiF R * (Gp s).natDegree ≤
      (Fintype.card K : ℝ) ^ (Fs R s).natDegree * (Gp s).natDegree := by
    have : (Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ) * PiF R ≤ (Fintype.card K : ℝ) ^ (Fs R s).natDegree :=
      (mul_le_of_le_one_right hφ0 hP1).trans hφq
    exact mul_le_mul_of_nonneg_right this hg0
  have h3 : 0 ≤ (Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ) * PiF R * (Gp s).natDegree :=
    mul_nonneg (mul_nonneg hφ0 hP0) hg0
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg h3]
  refine (add_le_add h1 h2).trans ?_
  rw [pow_Fs hR hs, Finset.prod_mul_distrib, Finset.prod_const]
  set X := ∏ P ∈ s, wt K P ^ 2 with hX
  set Y := (4 : ℝ) ^ s.card with hY
  have hX0 : 0 ≤ X := Finset.prod_nonneg fun P _ => sq_nonneg _
  have hY1 : 1 ≤ Y := one_le_pow₀ (by norm_num)
  have hG : ((Gp s).natDegree : ℝ) = ∑ P ∈ s, (P.natDegree : ℝ) := by
    rw [natDegree_Gp hs]
    push_cast
    rfl
  have hσ : ∑ P ∈ s, (P.natDegree : ℝ) * wt K P ≤ ∑ P ∈ s, (P.natDegree : ℝ) :=
    Finset.sum_le_sum fun P _ => mul_le_of_le_one_right (Nat.cast_nonneg _) (wt_le_one P)
  have hS : ∑ P ∈ s, 15 * (P.natDegree : ℝ) = 15 * ∑ P ∈ s, (P.natDegree : ℝ) := by
    rw [Finset.mul_sum]
  rw [hS, ← hG]
  rw [← hG] at hσ
  have hL0 := LamR_nonneg (K := K) R
  have hq0' : 0 ≤ (Fintype.card K : ℝ) ^ R.natDegree := pow_nonneg (Nat.cast_nonneg _) _
  have hXY : 0 ≤ X * Y := mul_nonneg hX0 (by linarith)
  have key : X * ((LamR R + 14 * ∑ P ∈ s, (P.natDegree : ℝ) * wt K P) * Y + 6) +
      X * (Gp s).natDegree ≤ X * Y * (LamR R + 6 + 15 * (Gp s).natDegree) := by
    have a1 : X * ((LamR R + 14 * ∑ P ∈ s, (P.natDegree : ℝ) * wt K P) * Y) ≤
        X * Y * (LamR R + 14 * (Gp s).natDegree) := by
      have : X * ((LamR R + 14 * ∑ P ∈ s, (P.natDegree : ℝ) * wt K P) * Y) =
          X * Y * (LamR R + 14 * ∑ P ∈ s, (P.natDegree : ℝ) * wt K P) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) hXY
    have a2 : X * (6 + (Gp s).natDegree) ≤ X * Y * (6 + (Gp s).natDegree) := by
      have : X ≤ X * Y := le_mul_of_one_le_right hX0 hY1
      exact mul_le_mul_of_nonneg_right this (by linarith)
    nlinarith
  calc (Fintype.card K : ℝ) ^ R.natDegree * X *
        ((LamR R + 14 * ∑ P ∈ s, (P.natDegree : ℝ) * wt K P) * Y + 6) +
      (Fintype.card K : ℝ) ^ R.natDegree * X * (Gp s).natDegree
      = (Fintype.card K : ℝ) ^ R.natDegree * (X * ((LamR R + 14 * ∑ P ∈ s,
          (P.natDegree : ℝ) * wt K P) * Y + 6) + X * (Gp s).natDegree) := by ring
    _ ≤ (Fintype.card K : ℝ) ^ R.natDegree * (X * Y * (LamR R + 6 + 15 * (Gp s).natDegree)) :=
        mul_le_mul_of_nonneg_left key hq0'
    _ = _ := by ring

theorem sum_estimate {R : K[X]} (hR : R.Monic) (hn : 0 < R.natDegree) :
    |∑ s ∈ (primeDivisors R).powerset, (-1 : ℝ) ^ s.card *
        ((Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ) * T R (Fs R s)) -
      PiF R * R.natDegree * ∑ s ∈ (primeDivisors R).powerset, (-1 : ℝ) ^ s.card *
        (Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ)| ≤
    (Fintype.card K : ℝ) ^ R.natDegree * ErrR R := by
  have hz : ∑ s ∈ (primeDivisors R).powerset, (-1 : ℝ) ^ s.card * WR R ^ 2 = 0 := by
    rw [← Finset.sum_mul, sum_sign_eq_zero _ (primes_nonempty hR hn), zero_mul]
  have e : ∑ s ∈ (primeDivisors R).powerset, (-1 : ℝ) ^ s.card *
        ((Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ) * T R (Fs R s)) -
      PiF R * R.natDegree * ∑ s ∈ (primeDivisors R).powerset, (-1 : ℝ) ^ s.card *
        (Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ) =
      ∑ s ∈ (primeDivisors R).powerset, (-1 : ℝ) ^ s.card *
        (((Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ) * T R (Fs R s) - WR R ^ 2 -
          (Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ) * PiF R * (Fs R s).natDegree) -
          (Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ) * PiF R * (Gp s).natDegree) +
      ∑ s ∈ (primeDivisors R).powerset, (-1 : ℝ) ^ s.card * WR R ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have := natDegree_Fs hR (Finset.mem_powerset.1 hs)
    have h' : (R.natDegree : ℝ) = (Fs R s).natDegree + (Gp s).natDegree := by
      exact_mod_cast this.symm
    rw [h']
    ring
  rw [e, hz, add_zero]
  have hb : ∀ s ∈ (primeDivisors R).powerset,
      |(-1 : ℝ) ^ s.card * (((Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ) * T R (Fs R s) - WR R ^ 2 -
        (Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ) * PiF R * (Fs R s).natDegree) -
        (Nat.card (AdjoinRoot (Fs R s))ˣ : ℝ) * PiF R * (Gp s).natDegree)| ≤
      (Fintype.card K : ℝ) ^ R.natDegree * ((∏ P ∈ s, (4 * wt K P ^ 2)) *
        (LamR R + 6 + ∑ P ∈ s, 15 * (P.natDegree : ℝ))) :=
    fun s hs => per_term hR (Finset.mem_powerset.1 hs)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hb).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) _)
  have e2 : ∑ s ∈ (primeDivisors R).powerset, (∏ P ∈ s, (4 * wt K P ^ 2)) *
      (LamR R + 6 + ∑ P ∈ s, 15 * (P.natDegree : ℝ)) =
      (LamR R + 6) * ∑ s ∈ (primeDivisors R).powerset, ∏ P ∈ s, (4 * wt K P ^ 2) +
      ∑ s ∈ (primeDivisors R).powerset, (∑ P ∈ s, 15 * (P.natDegree : ℝ)) *
        ∏ P ∈ s, (4 * wt K P ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [e2, prod_one_add_eq]
  have hd := der_bound (primeDivisors R) (fun P => 15 * (P.natDegree : ℝ))
    (fun P => 4 * wt K P ^ 2) (fun _ => by positivity) (fun _ => by positivity)
  have e3 : ∑ P ∈ primeDivisors R, 15 * (P.natDegree : ℝ) * (4 * wt K P ^ 2) = 60 * Sig1 R := by
    rw [Sig1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    ring
  rw [e3] at hd
  rw [ErrR, X4]
  nlinarith [hd]

end SumS

section Units

variable {K : Type} [Field K] [Fintype K]

lemma monicOfDegree_mk_inj {F A B : K[X]} (hF : F.Monic) (hA : A ∈ monicOfDegree K F.natDegree)
    (hB : B ∈ monicOfDegree K F.natDegree) (h : AdjoinRoot.mk F A = AdjoinRoot.mk F B) :
    A = B := by
  rw [mem_monicOfDegree] at hA hB
  have hdvd : F ∣ A - B := AdjoinRoot.mk_eq_mk.1 h
  by_contra hne
  have hlt : degree (A - B) < degree A := by
    refine degree_sub_lt_left ?_ hA.1.ne_zero ?_
    · rw [degree_eq_natDegree hA.1.ne_zero, degree_eq_natDegree hB.1.ne_zero, hA.2, hB.2]
    · rw [hA.1.leadingCoeff, hB.1.leadingCoeff]
  have hFA : degree A = degree F := by
    rw [degree_eq_natDegree hA.1.ne_zero, degree_eq_natDegree hF.ne_zero, hA.2]
  rw [hFA] at hlt
  exact hne (sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt hdvd hlt))

lemma card_units_eq {F : K[X]} (hF : F.Monic) :
    Nat.card (AdjoinRoot F)ˣ =
      ((monicOfDegree K F.natDegree).filter (fun A => IsCoprime A F)).card := by
  have := finite_adjoinRoot hF
  set S := (monicOfDegree K F.natDegree).filter (fun A => IsCoprime A F) with hS
  let g : S → (AdjoinRoot F)ˣ := fun A => (isUnit_mk_iff.2 (Finset.mem_filter.1 A.2).2).unit
  have hg : Function.Bijective g := by
    constructor
    · intro A B h
      have h' : AdjoinRoot.mk F A.1 = AdjoinRoot.mk F B.1 := by
        have := congrArg Units.val h
        simpa only [g, IsUnit.unit_spec] using this
      exact Subtype.ext (monicOfDegree_mk_inj hF (Finset.mem_filter.1 A.2).1
        (Finset.mem_filter.1 B.2).1 h')
    · intro u
      obtain ⟨C, hC⟩ := AdjoinRoot.mk_surjective (u : AdjoinRoot F)
      have hlt : degree (C %ₘ F) < degree F := degree_modByMonic_lt C hF
      have hmk : AdjoinRoot.mk F (F + C %ₘ F) = u := by
        rw [map_add, AdjoinRoot.mk_self, zero_add, ← hC]
        refine AdjoinRoot.mk_eq_mk.2 ⟨-(C /ₘ F), ?_⟩
        rw [modByMonic_eq_sub_mul_div C F]
        ring
      have hmem : F + C %ₘ F ∈ S := by
        rw [hS, Finset.mem_filter, mem_monicOfDegree]
        refine ⟨⟨hF.add_of_left hlt, natDegree_add_eq_left_of_degree_lt hlt⟩, ?_⟩
        apply isUnit_mk_iff.1
        rw [hmk]
        exact u.isUnit
      refine ⟨⟨F + C %ₘ F, hmem⟩, Units.ext ?_⟩
      simp only [g, IsUnit.unit_spec]
      exact hmk
  rw [← Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_coe]

lemma card_monicOfDegree_dvd {G : K[X]} (hG : G.Monic) {n : ℕ} (h : G.natDegree ≤ n) :
    ((monicOfDegree K n).filter (fun A => G ∣ A)).card = Fintype.card K ^ (n - G.natDegree) := by
  rw [← card_monicOfDegree]
  refine Finset.card_nbij' (fun A => A /ₘ G) (fun C => G * C) ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_filter, mem_monicOfDegree] at hA
    rw [Finset.mem_coe, mem_monicOfDegree]
    refine ⟨monic_divByMonic_of_dvd hA.1.1 hG hA.2, ?_⟩
    rw [natDegree_divByMonic A hG, hA.1.2]
  · intro C hC
    rw [Finset.mem_coe, mem_monicOfDegree] at hC
    rw [Finset.mem_coe, Finset.mem_filter, mem_monicOfDegree]
    refine ⟨⟨hG.mul hC.1, ?_⟩, dvd_mul_right G C⟩
    rw [hG.natDegree_mul hC.1, hC.2]
    omega
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_filter] at hA
    dsimp only
    rw [mul_comm]
    exact divByMonic_mul_eq hG hA.2
  · intro C _
    exact mul_divByMonic_cancel_left C hG

theorem card_units_formula {F : K[X]} (hF : F.Monic) :
    (Nat.card (AdjoinRoot F)ˣ : ℝ) = (Fintype.card K : ℝ) ^ F.natDegree * PiF F := by
  rw [card_units_eq hF]
  have h1 : (((monicOfDegree K F.natDegree).filter (fun A => IsCoprime A F)).card : ℝ) =
      ∑ A ∈ monicOfDegree K F.natDegree,
        (if ∀ P ∈ primeDivisors F, ¬ P ∣ A then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole]
    congr 2
    exact Finset.filter_congr fun A _ => isCoprime_iff_forall hF.ne_zero
  rw [h1, Finset.sum_congr rfl fun A _ => sieve_indicator (Finset.Subset.refl _) A,
    Finset.sum_comm, PiF_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := Finset.mem_powerset.1 hu
  have hG := monic_Gp hu'
  have hdeg : (Gp u).natDegree ≤ F.natDegree :=
    natDegree_le_of_dvd (prod_dvd_of_subset hu') hF.ne_zero
  rw [← Finset.mul_sum, Finset.sum_boole]
  have hc := card_monicOfDegree_dvd (K := K) hG hdeg
  have e : ((monicOfDegree K F.natDegree).filter (fun A => (∏ P ∈ u, P) ∣ A)).card =
      ((monicOfDegree K F.natDegree).filter (fun A => Gp u ∣ A)).card := rfl
  rw [e, hc, wt_sq]
  push_cast
  have hq : (0 : ℝ) < (Fintype.card K : ℝ) ^ (Gp u).natDegree :=
    pow_pos (by linarith [two_le_card (K := K)]) _
  have hpow : (Fintype.card K : ℝ) ^ F.natDegree =
      (Fintype.card K : ℝ) ^ (F.natDegree - (Gp u).natDegree) *
        (Fintype.card K : ℝ) ^ (Gp u).natDegree := by
    rw [← pow_add, Nat.sub_add_cancel hdeg]
  rw [hpow]
  field_simp

end Units

section PhiStar

variable {K : Type} [Field K] [Fintype K]

noncomputable def yP (R P : K[X]) : ℝ :=
  if P ^ 2 ∣ R then wt K P ^ 2 else wt K P ^ 2 / (1 - wt K P ^ 2)

lemma wt_sq_le_half {P : K[X]} (hP : 0 < P.natDegree) : wt K P ^ 2 ≤ 1 / 2 := by
  rw [wt_sq]
  have h1 : (2 : ℝ) ≤ (Fintype.card K : ℝ) ^ P.natDegree := by
    calc (2 : ℝ) ≤ Fintype.card K := two_le_card
      _ = (Fintype.card K : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith [two_le_card (K := K)]) hP
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

omit [Fintype K] in
lemma natDegree_pos_of_mem_primes {R P : K[X]} (hP : P ∈ primeDivisors R) : 0 < P.natDegree :=
  (irreducible_of_mem_primeDivisors hP).natDegree_pos

omit [Fintype K] in
lemma dvd_Fs_iff {R P : K[X]} {s : Finset K[X]} (hs : s ⊆ primeDivisors R)
    (hPs : P ∈ s) : P ∣ Fs R s ↔ P ^ 2 ∣ R := by
  have hP := hs hPs
  have hGp : Gp s = P * Gp (s.erase P) := by
    rw [Gp, Gp, Finset.mul_prod_erase s (fun Q => Q) hPs]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c * Gp (s.erase P), ?_⟩
    rw [← Fs_mul hs, hc, hGp]
    ring
  · intro h
    have hR' : R = Fs R s * P * Gp (s.erase P) := by
      rw [mul_assoc, ← hGp, Fs_mul hs]
    rw [hR', sq] at h
    have hP0 : P ≠ 0 := (monic_of_mem_primeDivisors hP).ne_zero
    have h2 : P ∣ Fs R s * Gp (s.erase P) := by
      obtain ⟨c, hc⟩ := h
      refine ⟨c, ?_⟩
      have : P * (Fs R s * Gp (s.erase P)) = P * (P * c) := by
        linear_combination hc
      exact mul_left_cancel₀ hP0 this
    rcases (irreducible_of_mem_primeDivisors hP).prime.dvd_or_dvd h2 with h3 | h3
    · exact h3
    · have hsub : s.erase P ⊆ primeDivisors R := (Finset.erase_subset P s).trans hs
      have := mem_of_dvd_Gp hsub hP h3
      exact absurd this (Finset.notMem_erase P s)

lemma prod_x_mul_PiF {R : K[X]} (hR : R.Monic) {s : Finset K[X]} (hs : s ⊆ primeDivisors R) :
    (∏ P ∈ s, wt K P ^ 2) * PiF (Fs R s) = PiF R * ∏ P ∈ s, yP R P := by
  have hx : ∏ P ∈ s, wt K P ^ 2 =
      (∏ P ∈ s, yP R P) * ∏ P ∈ Ss R s, (1 - wt K P ^ 2) := by
    have e1 : ∏ P ∈ Ss R s, (1 - wt K P ^ 2) =
        ∏ P ∈ s, (if ¬ P ∣ Fs R s then (1 - wt K P ^ 2) else 1) := by
      rw [Ss, Finset.prod_filter]
    rw [e1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P hP => ?_
    have hpos := natDegree_pos_of_mem_primes (hs hP)
    have hhalf := wt_sq_le_half (K := K) hpos
    have hne : (1 : ℝ) - wt K P ^ 2 ≠ 0 := by linarith
    rw [yP]
    by_cases h : P ∣ Fs R s
    · rw [if_pos ((dvd_Fs_iff hs hP).1 h), if_neg (not_not.2 h), mul_one]
    · rw [if_neg (mt (dvd_Fs_iff hs hP).2 h), if_pos h]
      field_simp
  rw [hx, mul_assoc, mul_comm (∏ P ∈ Ss R s, (1 - wt K P ^ 2)), PiF_Fs_mul hR hs]
  ring

theorem phiStar_formula {R : K[X]} (hR : R.Monic) :
    (phiStar R : ℝ) = (Fintype.card K : ℝ) ^ R.natDegree * PiF R *
      ∏ P ∈ primeDivisors R, (1 - yP R P) := by
  rw [phiStar_eq hR, mul_assoc, ← prod_one_sub_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := Finset.mem_powerset.1 hs
  have e : R /ₘ ∏ P ∈ s, P = Fs R s := rfl
  rw [e, card_units_formula (Fs_monic hR hs'), pow_Fs hR hs']
  have := prod_x_mul_PiF hR hs'
  calc (-1 : ℝ) ^ s.card * (((Fintype.card K : ℝ) ^ R.natDegree * ∏ P ∈ s, wt K P ^ 2) *
        PiF (Fs R s))
      = (Fintype.card K : ℝ) ^ R.natDegree * ((-1 : ℝ) ^ s.card *
          ((∏ P ∈ s, wt K P ^ 2) * PiF (Fs R s))) := by ring
    _ = _ := by rw [this]; ring

lemma one_sub_yP_nonneg {R P : K[X]} (hP : P ∈ primeDivisors R) : 0 ≤ 1 - yP R P := by
  have hpos := natDegree_pos_of_mem_primes hP
  have hhalf := wt_sq_le_half (K := K) hpos
  have h0 : 0 ≤ wt K P ^ 2 := sq_nonneg _
  rw [yP]
  split_ifs
  · linarith
  · rw [sub_nonneg, div_le_one (by linarith)]
    linarith

lemma one_le_one_sub_yP_mul {R P : K[X]} (hP : P ∈ primeDivisors R) (h : 0 < 1 - yP R P) :
    1 ≤ (1 - yP R P) * (1 + 4 * wt K P ^ 2) := by
  have hpos := natDegree_pos_of_mem_primes hP
  have hhalf := wt_sq_le_half (K := K) hpos
  have h0 : 0 ≤ wt K P ^ 2 := sq_nonneg _
  rw [yP] at h ⊢
  split_ifs at h ⊢ with hc
  · nlinarith
  · have hlt : wt K P ^ 2 < 1 / 2 := by
      have h1 : wt K P ^ 2 / (1 - wt K P ^ 2) < 1 := by linarith
      rw [div_lt_one (by linarith)] at h1
      linarith
    have hthird : wt K P ^ 2 ≤ 1 / 3 := by
      rw [wt_sq] at hlt ⊢
      have hq : (0 : ℝ) < (Fintype.card K : ℝ) ^ P.natDegree :=
        pow_pos (by linarith [two_le_card (K := K)]) _
      have h2 : (2 : ℝ) < (Fintype.card K : ℝ) ^ P.natDegree := by
        rw [inv_lt_comm₀ hq (by norm_num)] at hlt
        linarith
      have h3 : (3 : ℝ) ≤ (Fintype.card K : ℝ) ^ P.natDegree := by
        have : (2 : ℕ) < Fintype.card K ^ P.natDegree := by exact_mod_cast h2
        exact_mod_cast this
      rw [inv_le_comm₀ hq (by norm_num)]
      linarith
    have hne : 0 < 1 - wt K P ^ 2 := by linarith
    rw [div_eq_mul_inv]
    have e : (1 - wt K P ^ 2 * (1 - wt K P ^ 2)⁻¹) = (1 - 2 * wt K P ^ 2) / (1 - wt K P ^ 2) := by
      field_simp
      ring
    rw [e, div_mul_eq_mul_div, le_div_iff₀ hne]
    nlinarith

theorem phiStar_lower {R : K[X]} (hR : R.Monic) (hφ : 0 < phiStar R) :
    1 ≤ (∏ P ∈ primeDivisors R, (1 - yP R P)) * X4 R := by
  have hpos : 0 < ∏ P ∈ primeDivisors R, (1 - yP R P) := by
    have h := phiStar_formula hR
    have hφ' : (0 : ℝ) < phiStar R := by exact_mod_cast hφ
    rw [h] at hφ'
    have hq : 0 < (Fintype.card K : ℝ) ^ R.natDegree := pow_pos (by linarith [two_le_card (K := K)]) _
    have hP0 := PiF_nonneg (K := K) R
    have hprod0 : 0 ≤ ∏ P ∈ primeDivisors R, (1 - yP R P) :=
      Finset.prod_nonneg fun P hP => one_sub_yP_nonneg hP
    rcases hprod0.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, mul_zero] at hφ'
      exact absurd hφ' (lt_irrefl 0)
  have hfac : ∀ P ∈ primeDivisors R, 0 < 1 - yP R P := by
    intro P hP
    rcases (one_sub_yP_nonneg hP).lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have : ∏ P ∈ primeDivisors R, (1 - yP R P) = 0 := Finset.prod_eq_zero hP h1.symm
      rw [this] at hpos
      exact lt_irrefl 0 hpos
  rw [X4, ← Finset.prod_mul_distrib]
  have := Finset.prod_le_prod (s := primeDivisors R) (f := fun _ => (1 : ℝ))
    (g := fun P => (1 - yP R P) * (1 + 4 * wt K P ^ 2)) (fun _ _ => zero_le_one)
    (fun P hP => one_le_one_sub_yP_mul hP (hfac P hP))
  rwa [Finset.prod_const_one] at this

lemma PiF_X4 (R : K[X]) : 1 ≤ PiF R * X4 R := by
  rw [PiF, X4, ← Finset.prod_mul_distrib]
  have := Finset.prod_le_prod (s := primeDivisors R) (f := fun _ => (1 : ℝ))
    (g := fun P => (1 - wt K P ^ 2) * (1 + 4 * wt K P ^ 2)) (fun _ _ => zero_le_one)
    (fun P hP => by
      have hhalf := wt_sq_le_half (K := K) (natDegree_pos_of_mem_primes hP)
      have h0 : 0 ≤ wt K P ^ 2 := sq_nonneg _
      nlinarith)
  rwa [Finset.prod_const_one] at this

lemma X4_ge_one (R : K[X]) : 1 ≤ X4 R := by
  rw [X4]
  have := Finset.prod_le_prod (s := primeDivisors R) (f := fun _ => (1 : ℝ))
    (g := fun P => 1 + 4 * wt K P ^ 2) (fun _ _ => zero_le_one)
    (fun P _ => by nlinarith [sq_nonneg (wt K P)])
  rwa [Finset.prod_const_one] at this

lemma LamR_le (R : K[X]) : LamR R ≤ Sig1 R * X4 R := by
  rw [LamR, Sig1, X4]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun P _ =>
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  exact Finset.prod_le_prod (fun P _ => by nlinarith [sq_nonneg (wt K P)])
    fun P _ => by nlinarith [sq_nonneg (wt K P)]

end PhiStar

section Count

variable {K : Type} [Field K] [Fintype K]

lemma dvd_X_pow_sub_X {P : K[X]} (hP : Irreducible P) (hPm : P.Monic) :
    P ∣ X ^ (Fintype.card K ^ P.natDegree) - X := by
  have : Fact (Irreducible P) := ⟨hP⟩
  have hfin := finite_adjoinRoot hPm
  let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot P) = Fintype.card K ^ P.natDegree := by
    rw [← Nat.card_eq_fintype_card, card_adjoinRoot hPm]
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, ← hcard,
    FiniteField.pow_card, sub_self]

lemma count_deg_le (R : K[X]) {d : ℕ} (hd : 0 < d) :
    (d : ℝ) * ((primeDivisors R).filter (fun P => P.natDegree = d)).card ≤
      (Fintype.card K : ℝ) ^ d := by
  set S := (primeDivisors R).filter (fun P => P.natDegree = d) with hS
  have hdvd : ∏ P ∈ S, P ∣ X ^ (Fintype.card K ^ d) - X := by
    refine Finset.prod_dvd_of_coprime ?_ fun P hP => ?_
    · intro P hP Q hQ hPQ
      exact isCoprime_of_mem_primeDivisors (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).1
        (Finset.mem_filter.1 (Finset.mem_coe.1 hQ)).1 hPQ
    · have h1 := Finset.mem_filter.1 hP
      rw [← h1.2]
      exact dvd_X_pow_sub_X (irreducible_of_mem_primeDivisors h1.1)
        (monic_of_mem_primeDivisors h1.1)
  have h1 : 1 < Fintype.card K ^ d := Nat.one_lt_pow hd.ne' Fintype.one_lt_card
  have hdeg : (X ^ (Fintype.card K ^ d) - X : K[X]).natDegree = Fintype.card K ^ d := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; exact h1),
      natDegree_X_pow]
  have hne : (X ^ (Fintype.card K ^ d) - X : K[X]) ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  have hle := natDegree_le_of_dvd hdvd hne
  rw [natDegree_prod_of_monic _ _ (fun P hP => monic_of_mem_primeDivisors
    (Finset.mem_filter.1 hP).1), hdeg, Finset.sum_congr rfl (fun P hP => (Finset.mem_filter.1 hP).2),
    Finset.sum_const, smul_eq_mul] at hle
  have : (S.card : ℝ) * d ≤ (Fintype.card K ^ d : ℕ) := by exact_mod_cast hle
  push_cast at this
  linarith

omit [Fintype K] in
lemma sum_deg_le {R : K[X]} (hR : R.Monic) :
    ∑ P ∈ primeDivisors R, (P.natDegree : ℝ) ≤ R.natDegree := by
  have h := natDegree_le_of_dvd (prod_dvd_of_subset (Finset.Subset.refl (primeDivisors R)))
    hR.ne_zero
  rw [natDegree_prod_of_monic _ _ fun P hP => monic_of_mem_primeDivisors hP] at h
  exact_mod_cast h

noncomputable def Sig0 (R : K[X]) : ℝ := ∑ P ∈ primeDivisors R, wt K P ^ 2

omit [Fintype K] in
lemma sum_head (R : K[X]) (D : ℕ) (φ : ℕ → ℝ) (hφ : ∀ d, 0 ≤ φ d) :
    ∑ P ∈ (primeDivisors R).filter (fun P => P.natDegree ≤ D), φ P.natDegree ≤
      ∑ d ∈ Finset.Icc 1 D,
        (((primeDivisors R).filter (fun P => P.natDegree = d)).card : ℝ) * φ d := by
  rw [← Finset.sum_fiberwise_of_maps_to' (t := Finset.Icc 1 D) (g := Polynomial.natDegree)
    (fun P hP => ?_) φ]
  · refine Finset.sum_le_sum fun d _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hφ d)
    have hsub : ((primeDivisors R).filter (fun P => P.natDegree ≤ D)).filter
        (fun P => P.natDegree = d) ⊆ (primeDivisors R).filter (fun P => P.natDegree = d) := by
      intro P hP
      rw [Finset.mem_filter, Finset.mem_filter] at hP
      exact Finset.mem_filter.2 ⟨hP.1.1, hP.2⟩
    exact_mod_cast Finset.card_le_card hsub
  · rw [Finset.mem_filter] at hP
    rw [Finset.mem_Icc]
    exact ⟨natDegree_pos_of_mem_primes hP.1, hP.2⟩

lemma tail_bound {R : K[X]} (hR : R.Monic) {D : ℕ}
    (hD : (R.natDegree : ℝ) ≤ (Fintype.card K : ℝ) ^ D) :
    ∑ P ∈ (primeDivisors R).filter (fun P => ¬ P.natDegree ≤ D),
      (P.natDegree : ℝ) * wt K P ^ 2 ≤ 1 := by
  have hq : (0 : ℝ) < (Fintype.card K : ℝ) ^ D := pow_pos (by linarith [two_le_card (K := K)]) _
  have h1 : ∀ P ∈ (primeDivisors R).filter (fun P => ¬ P.natDegree ≤ D),
      (P.natDegree : ℝ) * wt K P ^ 2 ≤ (P.natDegree : ℝ) * ((Fintype.card K : ℝ) ^ D)⁻¹ := by
    intro P hP
    rw [Finset.mem_filter] at hP
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [wt_sq]
    exact inv_anti₀ hq (pow_le_pow_right₀ (by linarith [two_le_card (K := K)]) (by omega))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  have h2 : ∑ P ∈ (primeDivisors R).filter (fun P => ¬ P.natDegree ≤ D), (P.natDegree : ℝ) ≤
      R.natDegree :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun P _ _ => Nat.cast_nonneg _).trans (sum_deg_le hR)
  calc _ ≤ (R.natDegree : ℝ) * ((Fintype.card K : ℝ) ^ D)⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hq.le)
    _ ≤ (Fintype.card K : ℝ) ^ D * ((Fintype.card K : ℝ) ^ D)⁻¹ :=
        mul_le_mul_of_nonneg_right hD (inv_nonneg.2 hq.le)
    _ = 1 := mul_inv_cancel₀ hq.ne'

lemma Sig1_bound {R : K[X]} (hR : R.Monic) {D : ℕ}
    (hD : (R.natDegree : ℝ) ≤ (Fintype.card K : ℝ) ^ D) : Sig1 R ≤ D + 1 := by
  rw [Sig1, ← Finset.sum_filter_add_sum_filter_not (primeDivisors R) (fun P => P.natDegree ≤ D)]
  have ht := tail_bound hR hD
  have hh : ∑ P ∈ (primeDivisors R).filter (fun P => P.natDegree ≤ D),
      (P.natDegree : ℝ) * wt K P ^ 2 ≤ D := by
    have e : ∑ P ∈ (primeDivisors R).filter (fun P => P.natDegree ≤ D),
        (P.natDegree : ℝ) * wt K P ^ 2 =
        ∑ P ∈ (primeDivisors R).filter (fun P => P.natDegree ≤ D),
          (fun d : ℕ => (d : ℝ) * ((Fintype.card K : ℝ) ^ d)⁻¹) P.natDegree := by
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [wt_sq]
    rw [e]
    refine (sum_head R D (fun d : ℕ => (d : ℝ) * ((Fintype.card K : ℝ) ^ d)⁻¹)
      fun d => mul_nonneg (Nat.cast_nonneg _)
        (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) _))).trans ?_
    calc _ ≤ ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 0 < d := (Finset.mem_Icc.1 hd).1
          have hc := count_deg_le (K := K) R hd1
          have hq : (0 : ℝ) < (Fintype.card K : ℝ) ^ d :=
            pow_pos (by linarith [two_le_card (K := K)]) _
          rw [← mul_assoc, mul_comm _ (d : ℝ), ← div_eq_mul_inv, div_le_one hq]
          exact hc
      _ = D := by rw [Finset.sum_const, Nat.card_Icc, nsmul_one]; push_cast; ring
  linarith

lemma Sig0_bound {R : K[X]} (hR : R.Monic) {D : ℕ}
    (hD : (R.natDegree : ℝ) ≤ (Fintype.card K : ℝ) ^ D) :
    Sig0 R ≤ (∑ d ∈ Finset.Icc 1 D, ((d : ℝ))⁻¹) + 1 := by
  rw [Sig0, ← Finset.sum_filter_add_sum_filter_not (primeDivisors R) (fun P => P.natDegree ≤ D)]
  have ht := tail_bound hR hD
  have ht' : ∑ P ∈ (primeDivisors R).filter (fun P => ¬ P.natDegree ≤ D), wt K P ^ 2 ≤
      ∑ P ∈ (primeDivisors R).filter (fun P => ¬ P.natDegree ≤ D),
        (P.natDegree : ℝ) * wt K P ^ 2 := by
    refine Finset.sum_le_sum fun P hP => ?_
    have h1 : (1 : ℝ) ≤ P.natDegree := by
      exact_mod_cast natDegree_pos_of_mem_primes (Finset.mem_filter.1 hP).1
    nlinarith [sq_nonneg (wt K P)]
  have hh : ∑ P ∈ (primeDivisors R).filter (fun P => P.natDegree ≤ D), wt K P ^ 2 ≤
      ∑ d ∈ Finset.Icc 1 D, ((d : ℝ))⁻¹ := by
    have e : ∑ P ∈ (primeDivisors R).filter (fun P => P.natDegree ≤ D), wt K P ^ 2 =
        ∑ P ∈ (primeDivisors R).filter (fun P => P.natDegree ≤ D),
          (fun d : ℕ => ((Fintype.card K : ℝ) ^ d)⁻¹) P.natDegree := by
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [wt_sq]
    rw [e]
    refine (sum_head R D (fun d : ℕ => ((Fintype.card K : ℝ) ^ d)⁻¹)
      fun d => inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 0 < d := (Finset.mem_Icc.1 hd).1
    have hc := count_deg_le (K := K) R hd1
    have hq : (0 : ℝ) < (Fintype.card K : ℝ) ^ d :=
      pow_pos (by linarith [two_le_card (K := K)]) _
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    rw [← div_eq_mul_inv, div_le_iff₀ hq, inv_mul_eq_div, le_div_iff₀ hdpos]
    linarith
  linarith

lemma X4_le_exp (R : K[X]) : X4 R ≤ Real.exp (4 * Sig0 R) := by
  rw [X4, Sig0, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod (fun P _ => by nlinarith [sq_nonneg (wt K P)]) fun P _ => ?_
  have := Real.add_one_le_exp (4 * wt K P ^ 2)
  linarith

lemma harmonic_bound (D : ℕ) :
    ∑ d ∈ Finset.Icc 1 D, ((d : ℝ))⁻¹ ≤ 1 + Real.log D := by
  have h := harmonic_le_one_add_log D
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

end Count

section Final

theorem final_bound (K : Type) [Field K] [Fintype K] (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ R : K[X], R.Monic → N ≤ R.natDegree →
      X4 R ^ 5 * (61 * Sig1 R + 6) ≤ ε * R.natDegree := by
  set q := Fintype.card K with hqdef
  have hq1 : 1 < q := Fintype.one_lt_card
  set c := ε / (256 * Real.exp 40) with hc
  have hc0 : 0 < c := by positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 21 (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨D0, hD0⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 ht).2 c hc0)
  refine ⟨q ^ D0, Nat.one_le_pow _ _ (by omega), fun R hR hN => ?_⟩
  set n := R.natDegree with hn
  have hn0 : n ≠ 0 := by
    have : 1 ≤ q ^ D0 := Nat.one_le_pow _ _ (by omega)
    omega
  set D := Nat.log q n + 1 with hD
  have hD1 : 1 ≤ D := by omega
  have hDD0 : D0 ≤ D := by
    have h1 : Nat.log q (q ^ D0) ≤ Nat.log q n := Nat.log_mono_right hN
    rw [Nat.log_pow hq1] at h1
    omega
  have hlt : n < q ^ D := Nat.lt_pow_succ_log_self hq1 n
  have hle : q ^ (D - 1) ≤ n := by
    rw [show D - 1 = Nat.log q n by omega]
    exact Nat.pow_log_le_self q hn0
  have hltR : (n : ℝ) ≤ (q : ℝ) ^ D := by exact_mod_cast hlt.le
  have hS1 := Sig1_bound (K := K) hR hltR
  have hS0 := Sig0_bound (K := K) hR hltR
  have hH := harmonic_bound D
  have hX := X4_le_exp (K := K) R
  have hX1 := X4_ge_one (K := K) R
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD1
  have hX5 : X4 R ^ 5 ≤ Real.exp 40 * (D : ℝ) ^ 20 := by
    have h1 : X4 R ^ 5 ≤ Real.exp (4 * Sig0 R) ^ 5 := pow_le_pow_left₀ (by linarith) hX 5
    have h2 : Real.exp (4 * Sig0 R) ^ 5 = Real.exp (20 * Sig0 R) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    have h3 : Real.exp (20 * Sig0 R) ≤ Real.exp (20 * (2 + Real.log D)) :=
      Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (20 * (2 + Real.log D)) = Real.exp 40 * (D : ℝ) ^ 20 := by
      rw [show (20 : ℝ) * (2 + Real.log D) = 40 + (20 : ℕ) * Real.log D by push_cast; ring,
        Real.exp_add, Real.exp_nat_mul, Real.exp_log hDpos]
    linarith
  have hS1' : 61 * Sig1 R + 6 ≤ 128 * (D : ℝ) := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
    linarith
  have hS1pos : 0 ≤ 61 * Sig1 R + 6 := by
    have : 0 ≤ Sig1 R := Finset.sum_nonneg fun P _ =>
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    linarith
  have hstep1 : X4 R ^ 5 * (61 * Sig1 R + 6) ≤ Real.exp 40 * (D : ℝ) ^ 20 * (128 * D) :=
    mul_le_mul hX5 hS1' hS1pos (by positivity)
  have hlim := hD0 D hDD0
  have h2D : (0 : ℝ) < 2 ^ D := by positivity
  rw [div_lt_iff₀ h2D] at hlim
  have h2n : (2 : ℝ) ^ D ≤ 2 * n := by
    have h1 : (2 : ℝ) ^ D = 2 * 2 ^ (D - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hD1]
    have h2 : (2 : ℝ) ^ (D - 1) ≤ (q : ℝ) ^ (D - 1) := by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq1
      exact pow_le_pow_left₀ (by norm_num) this _
    have h3 : (q : ℝ) ^ (D - 1) ≤ n := by exact_mod_cast hle
    linarith
  have he : 0 < Real.exp 40 := Real.exp_pos 40
  have key : Real.exp 40 * (D : ℝ) ^ 20 * (128 * D) = 128 * Real.exp 40 * (D : ℝ) ^ 21 := by ring
  have hfin : 128 * Real.exp 40 * (D : ℝ) ^ 21 ≤ ε * n := by
    have h1 : 128 * Real.exp 40 * (D : ℝ) ^ 21 ≤ 128 * Real.exp 40 * (c * 2 ^ D) :=
      mul_le_mul_of_nonneg_left hlim.le (by positivity)
    have h2 : 128 * Real.exp 40 * (c * 2 ^ D) = ε * 2 ^ D / 2 := by
      rw [hc]
      field_simp
      ring
    have h3 : ε * 2 ^ D / 2 ≤ ε * n := by
      have := mul_le_mul_of_nonneg_left h2n hε.le
      linarith
    linarith
  linarith

end Final

theorem H1_main : OMA.R_arxiv_2107_02037_R1.H1 := by
  intro K _ _ ε hε
  obtain ⟨N, hN1, hN⟩ := final_bound K ε hε
  refine ⟨N, fun R hR hn hφ => ?_⟩
  have hdeg : 0 < R.natDegree := by omega
  have hfb := hN R hR hn
  have hPi : (∏ P ∈ primeDivisors R, (1 - (absVal P)⁻¹)) = PiF R := by
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [wt_sq]
    rfl
  rw [hPi]
  have hmom : moment 1 R = (∑ᶠ (χ : DirichletChar R) (_ : S_arxiv_2107_02037.IsPrimitive χ),
      ‖Lhalf χ‖ ^ 2) / (phiStar R : ℝ) := by
    unfold moment
    rfl
  rw [hmom]
  have hS := sum_prim_norm_sq hR
  have hφe := phiStar_eq hR
  have hest := sum_estimate (K := K) hR hdeg
  set S := ∑ᶠ (χ : DirichletChar R) (_ : S_arxiv_2107_02037.IsPrimitive χ), ‖Lhalf χ‖ ^ 2
    with hSdef
  set φ := (phiStar R : ℝ) with hφdef
  have hest' : |S - PiF R * R.natDegree * φ| ≤
      (Fintype.card K : ℝ) ^ R.natDegree * ErrR R := by
    rw [hS, hφe]
    exact hest
  have hφpos : 0 < φ := by rw [hφdef]; exact_mod_cast hφ
  have hform := phiStar_formula hR
  rw [← hφdef] at hform
  set Y := ∏ P ∈ primeDivisors R, (1 - yP R P) with hY
  have hlow := phiStar_lower hR hφ
  rw [← hY] at hlow
  have hPX := PiF_X4 (K := K) R
  have hX1 := X4_ge_one (K := K) R
  have hLam := LamR_le (K := K) R
  have hSig0 : 0 ≤ Sig1 R := Finset.sum_nonneg fun P _ =>
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hP0 := PiF_nonneg (K := K) R
  have hE : ErrR R ≤ X4 R ^ 2 * (61 * Sig1 R + 6) := by
    rw [ErrR]
    have h1 : X4 R * (LamR R + 6 + 60 * Sig1 R) ≤ X4 R * (Sig1 R * X4 R + 6 + 60 * Sig1 R) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : Sig1 R * X4 R + 6 + 60 * Sig1 R ≤ X4 R * (61 * Sig1 R + 6) := by
      nlinarith
    have h3 : X4 R * (Sig1 R * X4 R + 6 + 60 * Sig1 R) ≤ X4 R * (X4 R * (61 * Sig1 R + 6)) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    nlinarith
  have hA : 1 ≤ PiF R ^ 2 * Y * X4 R ^ 3 := by
    have h1 : 1 ≤ (PiF R * X4 R) * (PiF R * X4 R) := by nlinarith
    have h2 : 1 ≤ (PiF R * X4 R) * (PiF R * X4 R) * (Y * X4 R) := by nlinarith
    calc (1 : ℝ) ≤ (PiF R * X4 R) * (PiF R * X4 R) * (Y * X4 R) := h2
      _ = PiF R ^ 2 * Y * X4 R ^ 3 := by ring
  have hn0 : (0 : ℝ) ≤ R.natDegree := Nat.cast_nonneg _
  have hεn : 0 ≤ ε * R.natDegree := mul_nonneg hε.le hn0
  have hX3 : 0 < X4 R ^ 3 := by positivity
  have hB : X4 R ^ 3 * (X4 R ^ 2 * (61 * Sig1 R + 6)) ≤
      X4 R ^ 3 * (ε * R.natDegree * (PiF R ^ 2 * Y)) := by
    calc X4 R ^ 3 * (X4 R ^ 2 * (61 * Sig1 R + 6)) = X4 R ^ 5 * (61 * Sig1 R + 6) := by ring
      _ ≤ ε * R.natDegree := hfb
      _ ≤ ε * R.natDegree * (PiF R ^ 2 * Y * X4 R ^ 3) := le_mul_of_one_le_right hεn hA
      _ = X4 R ^ 3 * (ε * R.natDegree * (PiF R ^ 2 * Y)) := by ring
  have hC : X4 R ^ 2 * (61 * Sig1 R + 6) ≤ ε * R.natDegree * (PiF R ^ 2 * Y) :=
    le_of_mul_le_mul_left hB hX3
  have hq0 : 0 ≤ (Fintype.card K : ℝ) ^ R.natDegree := pow_nonneg (Nat.cast_nonneg _) _
  have hfinal : |S - PiF R * R.natDegree * φ| ≤ ε * (PiF R * R.natDegree) * φ := by
    calc |S - PiF R * R.natDegree * φ| ≤ (Fintype.card K : ℝ) ^ R.natDegree * ErrR R := hest'
      _ ≤ (Fintype.card K : ℝ) ^ R.natDegree * (ε * R.natDegree * (PiF R ^ 2 * Y)) :=
          mul_le_mul_of_nonneg_left (hE.trans hC) hq0
      _ = ε * (PiF R * R.natDegree) * φ := by rw [hform]; ring
  have e : S / φ - PiF R * R.natDegree = (S - PiF R * R.natDegree * φ) / φ := by
    field_simp
  rw [e, abs_div, abs_of_pos hφpos, div_le_iff₀ hφpos]
  exact hfinal

end OMA.P_arxiv_2107_02037_R1_H1

theorem OMA.solution : OMA.R_arxiv_2107_02037_R1.H1 := OMA.P_arxiv_2107_02037_R1_H1.H1_main
