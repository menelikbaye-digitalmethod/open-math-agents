import OMAStatements.S_mo_334735

namespace OMA.P334735

open OMA.S_mo_334735 Polynomial AlgebraicGeometry CategoryTheory

noncomputable section

abbrev R₀ := MvPolynomial (Fin 2) ℚ
def X₀ : R₀ := MvPolynomial.X 0
def Y₀ : R₀ := MvPolynomial.X 1

def m₀ : Ideal R₀ := RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ))

lemma m₀_isMaximal : m₀.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun q => ⟨MvPolynomial.C q, by simp⟩

instance m₀_isPrime : m₀.IsPrime := m₀_isMaximal.isPrime

lemma eval_zero_eq_coeff_zero (f : R₀) :
    MvPolynomial.eval (0 : Fin 2 → ℚ) f = f.coeff 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [MvPolynomial.eval_monomial, MvPolynomial.coeff_monomial]
    split_ifs with hd
    · subst hd; simp
    · obtain ⟨i, hi⟩ : ∃ i : Fin 2, d i ≠ 0 := by
        by_contra h
        push Not at h
        exact hd (Finsupp.ext h)
      have hprod : (d.prod fun n e => (0 : Fin 2 → ℚ) n ^ e) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi)
      rw [hprod, mul_zero]
  | add f g hf hg => rw [map_add, hf, hg, ← MvPolynomial.coeff_add]

lemma mem_m₀_iff (f : R₀) : f ∈ m₀ ↔ f.coeff 0 = 0 := by
  rw [m₀, RingHom.mem_ker, eval_zero_eq_coeff_zero]

lemma m₀_eq_span : m₀ = Ideal.span {X₀, Y₀} := by
  apply le_antisymm
  · intro f hf
    rw [mem_m₀_iff] at hf
    have himg : ({X₀, Y₀} : Set R₀) = MvPolynomial.X '' Set.univ := by
      ext p
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · left; rfl
        · right; rfl
    rw [himg, MvPolynomial.mem_ideal_span_X_image]
    intro d hd
    have hd0 : d ≠ 0 := fun h => MvPolynomial.mem_support_iff.mp hd (h ▸ hf)
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, d i ≠ 0 := by
      by_contra h
      push Not at h
      exact hd0 (Finsupp.ext h)
    exact ⟨i, Set.mem_univ i, hi⟩
  · refine Ideal.span_le.mpr ?_
    rintro p (rfl | rfl) <;> simp [m₀, X₀, Y₀]

abbrev A₀ := Localization.AtPrime m₀

lemma isNoetherian_A₀ : IsNoetherianRing A₀ :=
  IsLocalization.isNoetherianRing m₀.primeCompl A₀ inferInstance

lemma isLocal_A₀ : IsLocalRing A₀ :=
  Localization.AtPrime.isLocalRing m₀

lemma algebraMap_A₀_injective : Function.Injective (algebraMap R₀ A₀) :=
  IsLocalization.injective (M := m₀.primeCompl) A₀ fun s (hs : s ∈ m₀.primeCompl) =>
    mem_nonZeroDivisors_of_ne_zero fun h0 => hs (h0 ▸ m₀.zero_mem)

def z₀ (j : Fin 2) : R₀ := MvPolynomial.X j
def zA (j : Fin 2) : A₀ := algebraMap R₀ A₀ (z₀ j)
def xA : A₀ := zA 0
def yA : A₀ := zA 1

def I₀ : Ideal A₀ := Ideal.span {xA, yA}
def J₀ : Ideal A₀ := Ideal.span {xA, yA ^ 2}

lemma zA_mem_I₀ (j : Fin 2) : zA j ∈ I₀ := by
  fin_cases j
  · exact Ideal.subset_span (by simp [xA])
  · exact Ideal.subset_span (by simp [yA])

lemma I₀_sq_le_J₀ : I₀ ^ 2 ≤ J₀ := by
  rw [sq, I₀, Ideal.span_mul_span]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · exact Ideal.subset_span (by simp [sq])

lemma xA_notMem_I₀_sq : xA ∉ I₀ ^ 2 := by
  intro hx
  have hI : I₀ = Ideal.map (algebraMap R₀ A₀) m₀ := by
    calc I₀ = Ideal.map (algebraMap R₀ A₀) (Ideal.span {X₀, Y₀}) := by
          rw [Ideal.map_span, Set.image_pair]
          rfl
      _ = Ideal.map (algebraMap R₀ A₀) m₀ := congr_arg (Ideal.map _) m₀_eq_span.symm
  rw [hI, ← Ideal.map_pow, IsLocalization.mem_map_algebraMap_iff m₀.primeCompl A₀] at hx
  obtain ⟨⟨⟨p, hp⟩, ⟨s, hs⟩⟩, hsp⟩ := hx
  have hzero : p.coeff (Finsupp.single 0 1) = 0 := by
    rw [sq] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro a ha b hb
      rw [mem_m₀_iff] at ha hb
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' : x.1 + x.2 = Finsupp.single 0 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have h0 : x.1 = 0 ∨ x.2 = 0 := by
        have h00 : x.1 0 + x.2 0 = 1 := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hx'
          simpa using this
        have h01 : x.1 1 + x.2 1 = 0 := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hx'
          simpa using this
        have h1b : x.2 1 = 0 := by omega
        by_cases hc : x.1 0 = 0
        · left; ext i; fin_cases i
          · exact hc
          · change x.1 1 = 0; omega
        · right; ext i; fin_cases i
          · change x.2 0 = 0; omega
          · exact h1b
      rcases h0 with h | h
      · simp [h, ha]
      · simp [h, hb]
    · intro a b ha hb
      simp [ha, hb]
  have hcoeff : (s * X₀).coeff (Finsupp.single 0 1) = s.coeff 0 := by
    have : s * X₀ = s * MvPolynomial.monomial (Finsupp.single 0 1) 1 := by
      simp [X₀, MvPolynomial.monomial_eq]
    rw [← zero_add (Finsupp.single 0 1), this, MvPolynomial.coeff_mul_monomial]
    simp
  have hps : s * X₀ = p := algebraMap_A₀_injective (by
    simpa [xA, zA, z₀, X₀, mul_comm] using hsp)
  exact hs ((mem_m₀_iff s).mpr (by rw [← hcoeff, hps, hzero]))

lemma I₀_sq_lt_J₀ : I₀ ^ 2 < J₀ :=
  lt_of_le_of_ne I₀_sq_le_J₀ fun h =>
    xA_notMem_I₀_sq (h ▸ Ideal.subset_span (by simp))

lemma J₀_le_I₀ : J₀ ≤ I₀ := by
  refine Ideal.span_le.mpr ?_
  rintro p (rfl | rfl)
  · exact Ideal.subset_span (by simp)
  · rw [sq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

lemma yA_notMem_J₀ : yA ∉ J₀ := by
  intro hy
  have hJ : J₀ = Ideal.map (algebraMap R₀ A₀) (Ideal.span {X₀, Y₀ ^ 2}) := by
    rw [Ideal.map_span, Set.image_pair]
    simp [J₀, xA, yA, zA, z₀, X₀, Y₀, map_pow]
  rw [hJ, IsLocalization.mem_map_algebraMap_iff m₀.primeCompl A₀] at hy
  obtain ⟨⟨⟨p, hp⟩, ⟨s, hs⟩⟩, hsp⟩ := hy
  have hzero : p.coeff 0 = 0 ∧ p.coeff (Finsupp.single 1 1) = 0 := by
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha.1, hb.1, ha.2, hb.2])
      (fun r a _ ha => ?_) hp
    · rintro q (rfl | rfl)
      · constructor
        · simp [X₀, MvPolynomial.coeff_X]
        · simp [X₀, MvPolynomial.coeff_X, Finsupp.ext_iff]
      · have hY2 : Y₀ ^ 2 = MvPolynomial.monomial (Finsupp.single 1 2) (1 : ℚ) := by
          simp [Y₀, sq, MvPolynomial.monomial_eq]
        constructor
        · rw [hY2, MvPolynomial.coeff_monomial]
          simp [Finsupp.ext_iff]
        · rw [hY2, MvPolynomial.coeff_monomial]
          simp [Finsupp.ext_iff]
    · rw [smul_eq_mul]
      constructor
      · rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx' : x.1 + x.2 = 0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hx2 : x.2 = 0 := (add_eq_zero.mp hx').2
        simp [hx2, ha.1]
      · rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx' : x.1 + x.2 = Finsupp.single 1 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have h2 : x.2 = 0 ∨ x.2 = Finsupp.single 1 1 := by
          have h0 : x.1 0 + x.2 0 = 0 := by
            have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hx'
            simpa using this
          have h1 : x.1 1 + x.2 1 = 1 := by
            have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hx'
            simpa using this
          by_cases hc : x.2 1 = 0
          · left; ext i; fin_cases i
            · change x.2 0 = 0; omega
            · exact hc
          · right; ext i; fin_cases i
            · change x.2 0 = (Finsupp.single (1 : Fin 2) 1) 0
              simp only [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
              omega
            · change x.2 1 = (Finsupp.single (1 : Fin 2) 1) 1
              simp only [Finsupp.single_eq_same]
              omega
        rcases h2 with h2 | h2
        · simp [h2, ha.1]
        · simp [h2, ha.2]
  have hcoeff : (s * Y₀).coeff (Finsupp.single 1 1) = s.coeff 0 := by
    have : s * Y₀ = s * MvPolynomial.monomial (Finsupp.single 1 1) 1 := by
      simp [Y₀, MvPolynomial.monomial_eq]
    rw [← zero_add (Finsupp.single 1 1), this, MvPolynomial.coeff_mul_monomial]
    simp
  have hps : s * Y₀ = p := algebraMap_A₀_injective (by
    simpa [yA, zA, z₀, Y₀, mul_comm] using hsp)
  exact hs ((mem_m₀_iff s).mpr (by rw [← hcoeff, hps, hzero.2]))

lemma J₀_lt_I₀ : J₀ < I₀ :=
  lt_of_le_of_ne J₀_le_I₀ fun h =>
    yA_notMem_J₀ (h.symm ▸ Ideal.subset_span (by simp [yA]))

lemma zA_ne_zero (j : Fin 2) : zA j ≠ 0 := by
  intro h
  have : z₀ j = 0 := algebraMap_A₀_injective (by simpa [zA] using h)
  have hc := congr_arg (fun p : R₀ => p.coeff (Finsupp.single j 1)) this
  simp [z₀, MvPolynomial.coeff_X] at hc

def homValRingHom {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (x : Submonoid A) :
    HomogeneousLocalization 𝒜 x →+* Localization x where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' _ _ := HomogeneousLocalization.val_mul _ _
  map_zero' := HomogeneousLocalization.val_zero
  map_add' _ _ := HomogeneousLocalization.val_add _ _

lemma homLoc_mk_add {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (x : Submonoid A) (n : ℕ)
    (a b d : 𝒜 n) (hd : (d : A) ∈ x) :
    HomogeneousLocalization.mk ⟨n, a + b, d, hd⟩ =
      HomogeneousLocalization.mk ⟨n, a, d, hd⟩ + HomogeneousLocalization.mk ⟨n, b, d, hd⟩ := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_add, HomogeneousLocalization.val_mk,
    HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
    Localization.add_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq]
  congr 1
  change (d : A) * (d : A) * ((a : A) + (b : A)) = (d : A) * ((d : A) * (b : A) + (d : A) * (a : A))
  ring

lemma homLoc_mk_mul {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (x : Submonoid A) (n m : ℕ)
    (a d₁ : 𝒜 n) (b d₂ : 𝒜 m) (hd₁ : (d₁ : A) ∈ x) (hd₂ : (d₂ : A) ∈ x) :
    HomogeneousLocalization.mk
        ⟨n + m, ⟨(a : A) * (b : A), SetLike.GradedMul.mul_mem a.2 b.2⟩,
          ⟨(d₁ : A) * (d₂ : A), SetLike.GradedMul.mul_mem d₁.2 d₂.2⟩, x.mul_mem hd₁ hd₂⟩ =
      HomogeneousLocalization.mk ⟨n, a, d₁, hd₁⟩ * HomogeneousLocalization.mk ⟨m, b, d₂, hd₂⟩ := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mk,
    HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
    Localization.mk_mul]
  rfl

lemma homLoc_mk_zero {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (x : Submonoid A) (n : ℕ) (d : 𝒜 n) (hd : (d : A) ∈ x) :
    (HomogeneousLocalization.mk ⟨n, 0, d, hd⟩ : HomogeneousLocalization 𝒜 x) = 0 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk']
  dsimp only
  exact IsLocalization.mk'_zero _

lemma homLoc_mk_self {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (n : ℕ) (f : A) (a b : 𝒜 n) (hb : (b : A) ∈ Submonoid.powers f)
    (hab : (a : A) = (b : A)) :
    (HomogeneousLocalization.mk ⟨n, a, b, hb⟩ : HomogeneousLocalization.Away 𝒜 f) = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_one,
    ← map_one (algebraMap A (Localization (Submonoid.powers f))),
    Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul, map_one, one_mul]
  congr 1

def tzI (j : Fin 2) : reesAlgebra I₀ :=
  ⟨Polynomial.monomial 1 (zA j), reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact zA_mem_I₀ j)⟩

lemma tzI_mem_piece (j : Fin 2) : tzI j ∈ reesPiece I₀ 1 := fun i hi => by
  simp [tzI, Polynomial.coeff_monomial, hi.symm]

def degZeroNum {I : Ideal A₀} (a : A₀) : reesPiece I 0 :=
  ⟨⟨Polynomial.C a, (reesAlgebra I).algebraMap_mem a⟩, fun i hi => by
    simp [Polynomial.coeff_C, hi]⟩

def degZeroAway {I : Ideal A₀} (f : reesAlgebra I) (a : A₀) :
    HomogeneousLocalization.Away (reesPiece I) f :=
  HomogeneousLocalization.mk ⟨0, degZeroNum a, ⟨1, SetLike.GradedOne.one_mem⟩, ⟨0, pow_zero f⟩⟩

lemma degZeroAway_val {I : Ideal A₀} (f : reesAlgebra I) (a : A₀) :
    (degZeroAway f a).val =
      algebraMap (reesAlgebra I) (Localization (Submonoid.powers f)) (degZeroNum a).1 := by
  unfold degZeroAway
  rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
  exact IsLocalization.mk'_one _ _

def degZeroToAway {I : Ideal A₀} (f : reesAlgebra I) :
    A₀ →+* HomogeneousLocalization.Away (reesPiece I) f where
  toFun := degZeroAway f
  map_one' := by
    apply HomogeneousLocalization.val_injective
    rw [degZeroAway_val, HomogeneousLocalization.val_one]
    have h1 : (degZeroNum (I := I) 1).1 = 1 := by apply Subtype.ext; exact Polynomial.C_1
    rw [h1, map_one]
  map_mul' a b := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, degZeroAway_val, degZeroAway_val, degZeroAway_val,
      ← map_mul]
    congr 1; apply Subtype.ext; exact Polynomial.C_mul
  map_zero' := by
    apply HomogeneousLocalization.val_injective
    rw [degZeroAway_val, HomogeneousLocalization.val_zero]
    have h0 : (degZeroNum (I := I) 0).1 = 0 := by apply Subtype.ext; exact Polynomial.C_0
    rw [h0, map_zero]
  map_add' a b := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_add, degZeroAway_val, degZeroAway_val, degZeroAway_val,
      ← map_add]
    congr 1; apply Subtype.ext; exact Polynomial.C_add

def reesHomLocMk {I : Ideal A₀} (f : reesAlgebra I) (n : ℕ) (a : A₀) (ha : a ∈ I ^ n)
    (hfn : (f ^ n : reesAlgebra I) ∈ reesPiece I n) :
    HomogeneousLocalization.Away (reesPiece I) f :=
  HomogeneousLocalization.mk
    ⟨n, ⟨⟨Polynomial.monomial n a, reesAlgebra.monomial_mem.mpr ha⟩,
        fun i hi => by rw [Polynomial.coeff_monomial]; exact if_neg hi.symm⟩,
      ⟨f ^ n, hfn⟩, ⟨n, rfl⟩⟩

lemma reesHomLocMk_mul {I : Ideal A₀} (f : reesAlgebra I) (n m : ℕ) (b c : A₀)
    (hb : b ∈ I ^ n) (hc : c ∈ I ^ m)
    (hfn : (f ^ n : reesAlgebra I) ∈ reesPiece I n)
    (hfm : (f ^ m : reesAlgebra I) ∈ reesPiece I m)
    (hfnm : (f ^ (n + m) : reesAlgebra I) ∈ reesPiece I (n + m)) :
    reesHomLocMk f (n + m) (b * c) (by rw [pow_add]; exact Ideal.mul_mem_mul hb hc) hfnm =
      reesHomLocMk f n b hb hfn * reesHomLocMk f m c hc hfm := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, reesHomLocMk, reesHomLocMk, reesHomLocMk,
    HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
    HomogeneousLocalization.val_mk, Localization.mk_mul]
  congr 1
  · apply Subtype.ext; exact (Polynomial.monomial_mul_monomial n m b c).symm
  · apply Subtype.ext; dsimp only; exact pow_add f n m

lemma reesHomLocMk_add {I : Ideal A₀} (f : reesAlgebra I) (n : ℕ) (a₁ a₂ : A₀)
    (ha₁ : a₁ ∈ I ^ n) (ha₂ : a₂ ∈ I ^ n)
    (hfn : (f ^ n : reesAlgebra I) ∈ reesPiece I n) :
    reesHomLocMk f n (a₁ + a₂) (Submodule.add_mem _ ha₁ ha₂) hfn =
      reesHomLocMk f n a₁ ha₁ hfn + reesHomLocMk f n a₂ ha₂ hfn := by
  let p₁ : reesPiece I n := ⟨⟨Polynomial.monomial n a₁, reesAlgebra.monomial_mem.mpr ha₁⟩,
    fun i hi => by rw [Polynomial.coeff_monomial]; exact if_neg hi.symm⟩
  let p₂ : reesPiece I n := ⟨⟨Polynomial.monomial n a₂, reesAlgebra.monomial_mem.mpr ha₂⟩,
    fun i hi => by rw [Polynomial.coeff_monomial]; exact if_neg hi.symm⟩
  rw [reesHomLocMk, reesHomLocMk, reesHomLocMk,
    ← homLoc_mk_add (reesPiece I) (Submonoid.powers f) n p₁ p₂ ⟨f ^ n, hfn⟩ ⟨n, rfl⟩]
  congr 2
  apply Subtype.ext; apply Subtype.ext
  exact map_add (Polynomial.monomial n) a₁ a₂

lemma reesHomLocMk_smul1 {I : Ideal A₀} (f : reesAlgebra I) (r c₁ : A₀) (hc₁ : c₁ ∈ I)
    (hf1 : (f ^ 1 : reesAlgebra I) ∈ reesPiece I 1) :
    reesHomLocMk f 1 (r • c₁) (by rw [pow_one]; exact I.smul_mem r hc₁) hf1 =
      degZeroToAway f r * reesHomLocMk f 1 c₁ (by rw [pow_one]; exact hc₁) hf1 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, degZeroToAway, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, reesHomLocMk, reesHomLocMk,
    HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
  change Localization.mk _ (⟨f ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers f) =
    Localization.mk (degZeroNum r).1 (1 : Submonoid.powers f) *
    Localization.mk _ (⟨f ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers f)
  rw [Localization.mk_mul, one_mul]
  congr 1
  apply Subtype.ext
  simp [degZeroNum, Polynomial.C_mul_monomial, smul_eq_mul]

lemma reesHomLocMk_zero {I : Ideal A₀} (f : reesAlgebra I) (n : ℕ)
    (hfn : (f ^ n : reesAlgebra I) ∈ reesPiece I n) :
    reesHomLocMk f n 0 (I ^ n |>.zero_mem) hfn = 0 := by
  apply HomogeneousLocalization.val_injective
  rw [reesHomLocMk, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk',
    ← IsLocalization.mk'_zero (M := Submonoid.powers f)
      (S := Localization (Submonoid.powers f)) ⟨f ^ n, ⟨n, rfl⟩⟩]
  congr 1; apply Subtype.ext; exact Polynomial.monomial_zero_right n

lemma reesHomLocMk_self1 {I : Ideal A₀} (f : reesAlgebra I) (a : A₀) (ha : a ∈ I ^ 1)
    (hf1 : (f ^ 1 : reesAlgebra I) ∈ reesPiece I 1)
    (hfa : (f : reesAlgebra I) = ⟨Polynomial.monomial 1 a, reesAlgebra.monomial_mem.mpr ha⟩) :
    reesHomLocMk f 1 a ha hf1 = 1 := by
  apply homLoc_mk_self (reesPiece I) 1 f _ _ ⟨1, rfl⟩
  dsimp only
  rw [pow_one, hfa]

lemma degZeroToAway_eq_mk0 {I : Ideal A₀} (f : reesAlgebra I) (a : A₀) (ha : a ∈ I ^ 0)
    (hf0 : (f ^ 0 : reesAlgebra I) ∈ reesPiece I 0) :
    reesHomLocMk f 0 a ha hf0 = degZeroToAway f a := by
  apply HomogeneousLocalization.val_injective
  rw [reesHomLocMk, HomogeneousLocalization.val_mk, degZeroToAway, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, degZeroAway_val, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_iff_eq_mul]
  dsimp only
  have hpow0 : (f ^ 0 : reesAlgebra I) = 1 := pow_zero f
  rw [hpow0, map_one, mul_one]
  congr 1

lemma tzI_pow_val (j : Fin 2) (d : ℕ) :
    ((tzI j ^ d : reesAlgebra I₀).val) = Polynomial.monomial d (zA j ^ d) := by
  induction d with
  | zero => simp [Polynomial.monomial_zero_left]
  | succ d hd =>
    rw [pow_succ, Subalgebra.coe_mul, hd, tzI, Polynomial.monomial_mul_monomial, pow_succ]

lemma tzI_pow_mem_piece (j : Fin 2) (d : ℕ) : (tzI j ^ d : reesAlgebra I₀) ∈ reesPiece I₀ d :=
  fun i hi => by rw [tzI_pow_val, Polynomial.coeff_monomial]; exact if_neg hi.symm

lemma degZeroToAway_isUnit {I : Ideal A₀} (f : reesAlgebra I) {a : A₀} (ha : IsUnit a) :
    IsUnit (degZeroToAway f a) :=
  ha.map (degZeroToAway f)

lemma I_hmk_mem (j : Fin 2) (sub : Subring (HomogeneousLocalization.Away (reesPiece I₀) (tzI j)))
    (himg_A : ∀ a : A₀, degZeroToAway (tzI j) a ∈ sub)
    (himg_other : reesHomLocMk (tzI j) 1 (zA (Equiv.swap (0 : Fin 2) 1 j))
      (by rw [pow_one]; exact zA_mem_I₀ _) (tzI_pow_mem_piece j 1) ∈ sub)
    (n : ℕ) (a : A₀) (ha : a ∈ I₀ ^ n) :
    reesHomLocMk (tzI j) n a ha (tzI_pow_mem_piece j n) ∈ sub := by
  induction n generalizing a with
  | zero =>
    rw [degZeroToAway_eq_mk0 (tzI j) a ha (tzI_pow_mem_piece j 0)]
    exact himg_A a
  | succ n ih =>
    have hstep : ∀ x : A₀, x ∈ I₀ ^ n * I₀ →
        ∃ (hm : x ∈ I₀ ^ (n + 1)),
          reesHomLocMk (tzI j) (n + 1) x hm (tzI_pow_mem_piece j (n + 1)) ∈ sub := by
      intro x hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro b hb c hc
        refine ⟨by rw [pow_succ]; exact Ideal.mul_mem_mul hb hc, ?_⟩
        rw [reesHomLocMk_mul (tzI j) n 1 b c hb (by rw [pow_one]; exact hc)
          (tzI_pow_mem_piece j n) (tzI_pow_mem_piece j 1) (tzI_pow_mem_piece j (n + 1))]
        refine sub.mul_mem (ih b hb) ?_
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
        · rintro q (rfl | rfl)
          · by_cases hq : j = 0
            · convert sub.one_mem using 1
              exact reesHomLocMk_self1 (tzI j) xA
                (by rw [pow_one]; exact Ideal.subset_span (by simp))
                (tzI_pow_mem_piece j 1) (by simp [tzI, hq, xA])
            · have hj1 : j = 1 := by omega
              convert himg_other using 2
              simp [hj1, xA]
          · by_cases hq : j = 1
            · convert sub.one_mem using 1
              exact reesHomLocMk_self1 (tzI j) yA
                (by rw [pow_one]; exact Ideal.subset_span (by simp))
                (tzI_pow_mem_piece j 1) (by simp [tzI, hq, yA])
            · have hj0 : j = 0 := by omega
              convert himg_other using 2
              simp [hj0, yA]
        · convert sub.zero_mem using 1
          exact reesHomLocMk_zero (tzI j) 1 (tzI_pow_mem_piece j 1)
        · intro c₁ c₂ hc₁m hc₂m hc₁ hc₂
          rw [reesHomLocMk_add (tzI j) 1 c₁ c₂ (by rw [pow_one]; exact hc₁m)
            (by rw [pow_one]; exact hc₂m) (tzI_pow_mem_piece j 1)]
          exact sub.add_mem hc₁ hc₂
        · intro r c₁ hc₁m hc₁
          rw [reesHomLocMk_smul1 (tzI j) r c₁ hc₁m (tzI_pow_mem_piece j 1)]
          exact sub.mul_mem (himg_A r) hc₁
      · rintro a₁ a₂ ⟨ha₁m, ha₁'⟩ ⟨ha₂m, ha₂'⟩
        refine ⟨Submodule.add_mem _ ha₁m ha₂m, ?_⟩
        rw [reesHomLocMk_add (tzI j) (n + 1) a₁ a₂ ha₁m ha₂m (tzI_pow_mem_piece j (n + 1))]
        exact sub.add_mem ha₁' ha₂'
    obtain ⟨_, hres⟩ := hstep a (by rw [← pow_succ]; exact ha)
    exact hres

def I_iotaFrac : A₀ →+* FractionRing R₀ := IsLocalization.lift (M := m₀.primeCompl)
  (g := algebraMap R₀ (FractionRing R₀)) fun s =>
    IsUnit.mk0 _ (fun h => by
      have hs0 : s.1 = 0 := IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h)
      exact s.2 (hs0 ▸ m₀.zero_mem))

def I_evalPoly (j : Fin 2) : A₀[X] →+* FractionRing R₀ :=
  Polynomial.eval₂RingHom I_iotaFrac ((algebraMap R₀ (FractionRing R₀) (z₀ j))⁻¹)

def I_evalRees (j : Fin 2) : reesAlgebra I₀ →+* FractionRing R₀ :=
  (I_evalPoly j).comp (reesAlgebra I₀).val

lemma I_tz1 (j : Fin 2) : I_evalRees j (tzI j) = 1 := by
  change I_evalPoly j (Polynomial.monomial 1 (zA j)) = 1
  rw [I_evalPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, pow_one]
  simp only [zA, I_iotaFrac, IsLocalization.lift_eq]
  refine mul_inv_cancel₀ fun h => zA_ne_zero j ?_
  have : z₀ j = 0 := IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h)
  simp [zA, this]

lemma I_tz_unit (j : Fin 2) (s : Submonoid.powers (tzI j)) : IsUnit (I_evalRees j s.1) := by
  rcases s with ⟨_, n, rfl⟩
  rw [map_pow, I_tz1 j, one_pow]
  exact isUnit_one

def I_psiLoc (j : Fin 2) : Localization (Submonoid.powers (tzI j)) →+* FractionRing R₀ :=
  IsLocalization.lift (I_tz_unit j)

def I_psi (j : Fin 2) : HomogeneousLocalization.Away (reesPiece I₀) (tzI j) →+* FractionRing R₀ :=
  (I_psiLoc j).comp (homValRingHom (reesPiece I₀) (Submonoid.powers (tzI j)))

lemma I_psi_deg0 (j : Fin 2) (a : A₀) : I_psi j (degZeroToAway (tzI j) a) = I_iotaFrac a := by
  rw [I_psi, RingHom.coe_comp, Function.comp_apply, degZeroToAway, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk]
  change I_psiLoc j (HomogeneousLocalization.val (degZeroAway (tzI j) a)) = I_iotaFrac a
  rw [degZeroAway_val, I_psiLoc, IsLocalization.lift_eq]
  change I_evalPoly j (Polynomial.C a) = I_iotaFrac a
  exact Polynomial.eval₂_C _ _

def I_u (j : Fin 2) : HomogeneousLocalization.Away (reesPiece I₀) (tzI j) :=
  HomogeneousLocalization.mk ⟨1, ⟨tzI (Equiv.swap (0 : Fin 2) 1 j), tzI_mem_piece _⟩,
    ⟨tzI j, tzI_mem_piece j⟩, ⟨1, pow_one _⟩⟩

lemma I_psi_u (j : Fin 2) :
    I_psi j (I_u j) =
      algebraMap R₀ (FractionRing R₀) (z₀ (Equiv.swap (0 : Fin 2) 1 j)) /
        algebraMap R₀ (FractionRing R₀) (z₀ j) := by
  rw [I_psi, RingHom.coe_comp, Function.comp_apply]
  change I_psiLoc j (HomogeneousLocalization.val (I_u j)) = _
  rw [I_u, HomogeneousLocalization.val_mk, Localization.mk_eq_mk', I_psiLoc,
    IsLocalization.lift_mk']
  change I_evalPoly j (tzI (Equiv.swap (0 : Fin 2) 1 j)).1 *
    (((I_tz_unit j ⟨tzI j, ⟨1, pow_one _⟩⟩).unit⁻¹ : _)) = _
  have htz_unit_1 : (I_tz_unit j ⟨tzI j, ⟨1, pow_one _⟩⟩).unit = 1 := by
    ext; exact I_tz1 j
  rw [htz_unit_1, inv_one, Units.val_one, mul_one]
  change I_evalPoly j (Polynomial.monomial 1 (zA (Equiv.swap (0 : Fin 2) 1 j))) = _
  rw [I_evalPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, pow_one]
  simp only [zA, I_iotaFrac, IsLocalization.lift_eq, div_eq_mul_inv]

def I_alpha (j : Fin 2) : R₀ →+* R₀ := MvPolynomial.eval₂Hom (algebraMap ℚ R₀)
  (fun i => if i = j then MvPolynomial.X j else MvPolynomial.X j * MvPolynomial.X (Equiv.swap (0 : Fin 2) 1 j))

def I_gamma (j : Fin 2) : R₀ →+* FractionRing R₀ := MvPolynomial.eval₂Hom
  ((algebraMap R₀ (FractionRing R₀)).comp (algebraMap ℚ R₀))
  (fun i => if i = j then algebraMap R₀ (FractionRing R₀) (z₀ j)
    else algebraMap R₀ (FractionRing R₀) (z₀ (Equiv.swap (0 : Fin 2) 1 j)) /
      algebraMap R₀ (FractionRing R₀) (z₀ j))

lemma I_z0_ne (j : Fin 2) : algebraMap R₀ (FractionRing R₀) (z₀ j) ≠ 0 := by
  intro h
  have : z₀ j = 0 := IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h)
  exact zA_ne_zero j (by simp [zA, this])

lemma I_gamma_alpha (j : Fin 2) : (I_gamma j).comp (I_alpha j) = algebraMap R₀ (FractionRing R₀) := by
  let k : Fin 2 := Equiv.swap (0 : Fin 2) 1 j
  have hkj : k ≠ j := by fin_cases j <;> decide
  have hjk : ∀ i : Fin 2, i = j ∨ i = k := by fin_cases j <;> intro i <;> fin_cases i <;> simp [k]
  apply MvPolynomial.ringHom_ext'
  · ext q; simp [I_alpha, I_gamma]
  · intro i
    simp only [RingHom.coe_comp, Function.comp_apply, I_alpha, MvPolynomial.eval₂Hom_X']
    split_ifs with hij
    · simp [I_gamma, hij, z₀]
    · have hik : i = k := (hjk i).resolve_left hij
      have hkj' : Equiv.swap (0 : Fin 2) 1 j ≠ j := hkj
      simp only [map_mul, I_gamma, MvPolynomial.eval₂Hom_X', ite_true, if_neg hkj']
      rw [mul_div_cancel₀ _ (I_z0_ne j), z₀, hik]

lemma I_alpha_inj (j : Fin 2) : Function.Injective (I_alpha j) := by
  have hcomp : Function.Injective ((I_gamma j).comp (I_alpha j)) :=
    I_gamma_alpha j ▸ IsFractionRing.injective R₀ (FractionRing R₀)
  exact Function.Injective.of_comp (f := I_gamma j) hcomp

def I_delta (j : Fin 2) : FractionRing R₀ →+* FractionRing R₀ :=
  IsFractionRing.lift (g := (algebraMap R₀ (FractionRing R₀)).comp (I_alpha j))
    ((IsFractionRing.injective R₀ (FractionRing R₀)).comp (I_alpha_inj j))

lemma I_delta_gamma (j : Fin 2) : (I_delta j).comp (I_gamma j) = algebraMap R₀ (FractionRing R₀) := by
  let k : Fin 2 := Equiv.swap (0 : Fin 2) 1 j
  have hkj : k ≠ j := by fin_cases j <;> decide
  have hjk : ∀ i : Fin 2, i = j ∨ i = k := by fin_cases j <;> intro i <;> fin_cases i <;> simp [k]
  apply MvPolynomial.ringHom_ext'
  · ext q; simp [I_gamma, I_delta]
  · intro i
    simp only [RingHom.coe_comp, Function.comp_apply, I_gamma, MvPolynomial.eval₂Hom_X']
    split_ifs with hij
    · simp [I_delta, I_alpha, z₀, hij]
    · have hik : i = k := (hjk i).resolve_left hij
      have hkj' : Equiv.swap (0 : Fin 2) 1 j ≠ j := hkj
      simp only [map_div₀, I_delta, IsFractionRing.lift_algebraMap, RingHom.coe_comp,
        Function.comp_apply, I_alpha, z₀, MvPolynomial.eval₂Hom_X', if_true, if_neg hkj', map_mul]
      have hzx : algebraMap R₀ (FractionRing R₀) (MvPolynomial.X j) ≠ 0 := I_z0_ne j
      rw [mul_div_cancel_left₀ _ hzx, hik]

lemma I_gamma_inj (j : Fin 2) : Function.Injective (I_gamma j) := by
  have hcomp : Function.Injective ((I_delta j).comp (I_gamma j)) :=
    I_delta_gamma j ▸ IsFractionRing.injective R₀ (FractionRing R₀)
  exact Function.Injective.of_comp (f := I_delta j) hcomp

def I_S (j : Fin 2) : Submonoid R₀ := Submonoid.map (I_alpha j) m₀.primeCompl

lemma I_S_nzd (j : Fin 2) : I_S j ≤ nonZeroDivisors R₀ := by
  rintro _ ⟨s, hs, rfl⟩
  refine mem_nonZeroDivisors_of_ne_zero fun h => ?_
  apply hs
  have hs0 : s = 0 := I_alpha_inj j (h.trans (map_zero (I_alpha j)).symm)
  rw [hs0]
  exact m₀.zero_mem

lemma away_ufm (j : Fin 2) :
    IsDomain (HomogeneousLocalization.Away (reesPiece I₀) (tzI j)) ∧
      UniqueFactorizationMonoid (HomogeneousLocalization.Away (reesPiece I₀) (tzI j)) := by
  let k : Fin 2 := Equiv.swap (0 : Fin 2) 1 j
  have hkj : k ≠ j := by fin_cases j <;> decide
  have hjk : ∀ i : Fin 2, i = j ∨ i = k := by fin_cases j <;> intro i <;> fin_cases i <;> simp [k]
  let α := I_alpha j
  let γ := I_gamma j
  have hα_inj := I_alpha_inj j
  have hγ_inj := I_gamma_inj j
  let S := I_S j
  let u : HomogeneousLocalization.Away (reesPiece I₀) (tzI j) := I_u j
  let Φ₀ : R₀ →+* HomogeneousLocalization.Away (reesPiece I₀) (tzI j) :=
    MvPolynomial.eval₂Hom ((degZeroToAway (tzI j)).comp (algebraMap ℚ A₀))
      (fun i => if i = j then degZeroToAway (tzI j) (zA j) else u)
  have hΦ₀α : Φ₀.comp α = (degZeroToAway (tzI j)).comp (algebraMap R₀ A₀) := by
    apply MvPolynomial.ringHom_ext'
    · ext q
      simp only [RingHom.coe_comp, Function.comp_apply, Φ₀, α, I_alpha, MvPolynomial.eval₂Hom_C,
        MvPolynomial.algebraMap_eq]
      rw [IsScalarTower.algebraMap_apply ℚ R₀ A₀ q]
      rfl
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, α, I_alpha, MvPolynomial.eval₂Hom_X']
      split_ifs with hij
      · simp [Φ₀, hij, zA, z₀]
      · have hik : i = k := (hjk i).resolve_left hij
        have hkj' : Equiv.swap (0 : Fin 2) 1 j ≠ j := hkj
        simp only [map_mul, Φ₀, MvPolynomial.eval₂Hom_X', if_true, if_neg hkj']
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_mul]
        change (degZeroAway (tzI j) (zA j)).val * u.val = (degZeroAway (tzI j) (zA i)).val
        have hu_mem : tzI j ∈ Submonoid.powers (tzI j) := ⟨1, pow_one _⟩
        have hu : u.val = IsLocalization.mk' (Localization (Submonoid.powers (tzI j)))
            (tzI k) ⟨tzI j, hu_mem⟩ := by
          dsimp only [u, I_u]
          rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
        obtain ⟨v, hv⟩ := IsLocalization.map_units (Localization (Submonoid.powers (tzI j)))
          ⟨tzI j, hu_mem⟩
        have hmul_eq : (degZeroAway (tzI j) (zA j)).val * u.val * (v : _) =
            (degZeroAway (tzI j) (zA i)).val * (v : _) := by
          rw [degZeroAway_val, degZeroAway_val, hu, hv, mul_assoc, IsLocalization.mk'_spec,
            ← map_mul, ← map_mul]
          congr 1; apply Subtype.ext
          change (degZeroNum (zA j)).1.1 * (tzI k).1 = (degZeroNum (zA i)).1.1 * (tzI j).1
          simp [degZeroNum, tzI, hik, Polynomial.C_mul_monomial, mul_comm]
        calc (degZeroAway (tzI j) (zA j)).val * u.val
            = (degZeroAway (tzI j) (zA j)).val * u.val * ↑v * ↑(v⁻¹) := by
              rw [mul_assoc, Units.mul_inv, mul_one]
          _ = (degZeroAway (tzI j) (zA i)).val * ↑v * ↑(v⁻¹) := by
              rw [hmul_eq]
          _ = (degZeroAway (tzI j) (zA i)).val := by
              rw [mul_assoc, Units.mul_inv, mul_one]
  have hS_unit : ∀ s : S, IsUnit (Φ₀ s.1) := by
    rintro ⟨_, s, hs, rfl⟩
    change IsUnit ((Φ₀.comp α) s)
    rw [hΦ₀α]
    exact degZeroToAway_isUnit _ (IsLocalization.map_units A₀ ⟨s, hs⟩)
  let Φ : Localization S →+* HomogeneousLocalization.Away (reesPiece I₀) (tzI j) :=
    IsLocalization.lift hS_unit
  have hΦ_surj : Function.Surjective Φ := by
    have himg_A : ∀ a : A₀, degZeroToAway (tzI j) a ∈ Φ.range := by
      intro a
      obtain ⟨⟨r, ⟨s, hs⟩⟩, ha⟩ := IsLocalization.mk'_surjective m₀.primeCompl a
      refine ⟨IsLocalization.mk' (M := S) (Localization S) (α r) ⟨α s, s, hs, rfl⟩, ?_⟩
      obtain ⟨v, hv⟩ := degZeroToAway_isUnit (tzI j) (IsLocalization.map_units A₀ ⟨s, hs⟩)
      have hs_eq : Φ (algebraMap R₀ (Localization S) (α s)) =
          degZeroToAway (tzI j) (algebraMap R₀ A₀ s) := by
        rw [IsLocalization.lift_eq]
        exact RingHom.congr_fun hΦ₀α s
      have hr_eq : Φ (algebraMap R₀ (Localization S) (α r)) =
          degZeroToAway (tzI j) (algebraMap R₀ A₀ r) := by
        rw [IsLocalization.lift_eq]
        exact RingHom.congr_fun hΦ₀α r
      have hmul_eq : Φ (IsLocalization.mk' (M := S) (Localization S) (α r) ⟨α s, s, hs, rfl⟩) * ↑v =
          degZeroToAway (tzI j) a * ↑v := by
        rw [← ha, hv, ← hs_eq, ← map_mul, IsLocalization.mk'_spec, hr_eq, hs_eq, ← map_mul,
          IsLocalization.mk'_spec]
      exact (Units.mul_inv_cancel_right (Φ _) v).symm.trans
        ((congr_arg (· * (↑(v⁻¹) : HomogeneousLocalization.Away (reesPiece I₀) (tzI j)))
          hmul_eq).trans (Units.mul_inv_cancel_right _ v))
    have hpow_ne : ∀ d : ℕ, (zA j) ^ d ≠ 0 := fun d => pow_ne_zero d (zA_ne_zero j)
    have himg_other : reesHomLocMk (tzI j) 1 (zA (Equiv.swap (0 : Fin 2) 1 j))
        (by rw [pow_one]; exact zA_mem_I₀ _) (tzI_pow_mem_piece j 1) ∈ Φ.range := by
      refine ⟨algebraMap R₀ (Localization S) (MvPolynomial.X k), ?_⟩
      rw [IsLocalization.lift_eq]
      simp only [Φ₀, MvPolynomial.eval₂Hom_X', hkj, ↓reduceIte]
      apply HomogeneousLocalization.val_injective
      simp [reesHomLocMk, HomogeneousLocalization.val_mk, u, I_u, tzI]
    intro z
    obtain ⟨⟨n, ⟨f, hf⟩, ⟨g, hg⟩, ⟨d, hd⟩⟩, hz⟩ := HomogeneousLocalization.mk_surjective z
    have hd_eq : d = n := by
      by_contra hdn
      have h0 : g.val.coeff d = 0 := hg d hdn
      have hgd : (g : reesAlgebra I₀) = tzI j ^ d := hd.symm
      rw [hgd, tzI_pow_val, Polynomial.coeff_monomial, if_pos rfl] at h0
      exact hpow_ne d h0
    have hf_eq : f = ⟨Polynomial.monomial n (f.val.coeff n),
        reesAlgebra.monomial_mem.mpr (f.2 n)⟩ := by
      apply Subtype.ext
      ext i
      rw [Polynomial.coeff_monomial]
      split_ifs with hin
      · subst hin; rfl
      · exact hf i (Ne.symm hin)
    have hg_eq : g = tzI j ^ n := hd_eq ▸ hd.symm
    have heq_mk : z = reesHomLocMk (tzI j) n (f.val.coeff n) (f.2 n) (tzI_pow_mem_piece j n) := by
      rw [← hz]
      apply HomogeneousLocalization.val_injective
      simp only [reesHomLocMk, HomogeneousLocalization.val_mk, Localization.mk_eq_mk',
        IsLocalization.mk'_eq_iff_eq]
      conv_lhs => rw [hf_eq]
      conv_rhs => rw [hg_eq]
    rw [heq_mk]
    exact I_hmk_mem j Φ.range himg_A himg_other n (f.val.coeff n) (f.2 n)
  have hΦ_inj : Function.Injective Φ := by
    let ψ := I_psi j
    have hcomp : (ψ.comp Φ).comp (algebraMap R₀ (Localization S)) = γ := by
      apply MvPolynomial.ringHom_ext'
      · ext q
        simp only [RingHom.coe_comp, Function.comp_apply, ψ, γ, I_gamma, Φ, IsLocalization.lift_eq,
          Φ₀, MvPolynomial.eval₂Hom_C, MvPolynomial.algebraMap_eq]
        rw [I_psi_deg0, IsScalarTower.algebraMap_apply ℚ R₀ A₀ q, I_iotaFrac,
          IsLocalization.lift_eq]
        rfl
      · intro i
        simp only [RingHom.coe_comp, Function.comp_apply, ψ, γ, I_gamma, MvPolynomial.eval₂Hom_X',
          Φ, IsLocalization.lift_eq, Φ₀]
        split_ifs with hij
        · rw [I_psi_deg0, zA, I_iotaFrac]
          exact IsLocalization.lift_eq _ _
        · dsimp only [u]
          rw [I_psi_u]
    intro x y hxy
    obtain ⟨⟨rx, ⟨sx, hsx⟩⟩, rfl⟩ := IsLocalization.mk'_surjective S x
    obtain ⟨⟨ry, ⟨sy, hsy⟩⟩, rfl⟩ := IsLocalization.mk'_surjective S y
    have hxy' : (ψ.comp Φ) (IsLocalization.mk' (Localization S) rx ⟨sx, hsx⟩) =
        (ψ.comp Φ) (IsLocalization.mk' (Localization S) ry ⟨sy, hsy⟩) :=
      congr_arg ψ hxy
    have hmul := congr_arg (· * (ψ.comp Φ) (algebraMap R₀ (Localization S) sx) *
        (ψ.comp Φ) (algebraMap R₀ (Localization S) sy)) hxy'
    have h1 : ∀ (r s : R₀) (hs : s ∈ S),
        (ψ.comp Φ) (IsLocalization.mk' (Localization S) r ⟨s, hs⟩) *
          (ψ.comp Φ) (algebraMap R₀ (Localization S) s) = γ r := by
      intro r s hs
      rw [← map_mul, IsLocalization.mk'_spec]
      exact RingHom.congr_fun hcomp r
    have hγx : (ψ.comp Φ) (algebraMap R₀ (Localization S) sx) = γ sx :=
      RingHom.congr_fun hcomp sx
    have hγy : (ψ.comp Φ) (algebraMap R₀ (Localization S) sy) = γ sy :=
      RingHom.congr_fun hcomp sy
    have heq_γ : γ (rx * sy) = γ (ry * sx) := by
      simp only [map_mul]
      calc γ rx * γ sy
          = (ψ.comp Φ) (IsLocalization.mk' (Localization S) rx ⟨sx, hsx⟩) *
              (ψ.comp Φ) (algebraMap R₀ (Localization S) sx) *
              (ψ.comp Φ) (algebraMap R₀ (Localization S) sy) := by
            rw [h1 rx sx hsx, hγy]
        _ = (ψ.comp Φ) (IsLocalization.mk' (Localization S) ry ⟨sy, hsy⟩) *
              (ψ.comp Φ) (algebraMap R₀ (Localization S) sy) *
              (ψ.comp Φ) (algebraMap R₀ (Localization S) sx) := by
            rw [hmul]; ring
        _ = γ ry * γ sx := by
            rw [h1 ry sy hsy, hγx]
    have heq_R : rx * sy = ry * sx := hγ_inj heq_γ
    rw [IsLocalization.mk'_eq_iff_eq]
    congr 1; dsimp only
    rw [mul_comm sy rx, heq_R, mul_comm ry sx]
  let e : Localization S ≃+* HomogeneousLocalization.Away (reesPiece I₀) (tzI j) :=
    RingEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  have : IsDomain (Localization S) := IsLocalization.isDomain_localization (I_S_nzd j)
  have hufm_S : UniqueFactorizationMonoid (Localization S) :=
    UniqueFactorizationMonoid.of_isLocalization S (Localization S)
  exact ⟨e.symm.injective.isDomain _, e.toMulEquiv.uniqueFactorizationMonoid hufm_S⟩

lemma all_stalks_proj_I₀_ufm (p : AlgebraicGeometry.Proj (reesPiece I₀)) :
    UniqueFactorizationMonoid ((AlgebraicGeometry.Proj (reesPiece I₀)).presheaf.stalk p) := by
  have hex : ∃ j : Fin 2, (tzI j : reesAlgebra I₀) ∉ p.asHomogeneousIdeal := by
    by_contra h
    push Not at h
    refine p.not_irrelevant_le fun f hf => ?_
    rw [HomogeneousIdeal.mem_irrelevant_iff] at hf
    have hf0 : f.val.coeff 0 = 0 := by
      have hf' : (GradedRing.proj (reesPiece I₀) 0 f).val.coeff 0 = 0 := by
        rw [hf]; rfl
      rw [GradedRing.proj_apply] at hf'
      change (DirectSum.decompose (reesPiece I₀) f 0 : reesAlgebra I₀).val.coeff 0 = 0 at hf'
      change ((∑ n ∈ f.val.support, DirectSum.of (fun i => ↥(reesPiece I₀ i)) n
        ⟨⟨Polynomial.monomial n (f.val.coeff n), reesAlgebra.monomial_mem.mpr (f.2 n)⟩,
          fun i hi => by simp [Polynomial.coeff_monomial, hi.symm]⟩) 0 : reesAlgebra I₀).val.coeff 0 = 0 at hf'
      rw [DFinsupp.finsetSum_apply] at hf'
      by_cases h0s : 0 ∈ f.val.support
      · rw [Finset.sum_eq_single 0 (fun m _ hm => by simp [DirectSum.of_eq_of_ne m 0 _ hm.symm])
          (fun h => absurd h0s h), DirectSum.of_eq_same] at hf'
        simpa [Polynomial.coeff_monomial] using hf'
      · exact Polynomial.notMem_support_iff.mp h0s
    have hf_sum : f = ∑ n ∈ f.val.support,
        ⟨Polynomial.monomial n (f.val.coeff n), reesAlgebra.monomial_mem.mpr (f.2 n)⟩ := by
      apply Subtype.ext
      push_cast
      exact f.val.as_sum_support
    rw [hf_sum]
    refine p.asHomogeneousIdeal.toIdeal.sum_mem fun n hn => ?_
    have hn0 : n ≠ 0 := fun h0 => Polynomial.mem_support_iff.mp hn (h0 ▸ hf0)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hdeg1 : ∀ (c : A₀) (hc : c ∈ I₀), (⟨Polynomial.monomial 1 c,
        reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact hc)⟩ :
        reesAlgebra I₀) ∈ p.asHomogeneousIdeal.toIdeal := by
      intro c hc
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
      · rintro q (rfl | rfl)
        · exact h 0
        · exact h 1
      · convert p.asHomogeneousIdeal.toIdeal.zero_mem
        simp
      · intro c₁ c₂ hc₁m hc₂m hc₁ hc₂
        have hadd : (⟨Polynomial.monomial 1 (c₁ + c₂),
            reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact I₀.add_mem hc₁m hc₂m)⟩ :
            reesAlgebra I₀) =
            ⟨Polynomial.monomial 1 c₁, reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact hc₁m)⟩ +
            ⟨Polynomial.monomial 1 c₂, reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact hc₂m)⟩ := by
          apply Subtype.ext
          change Polynomial.monomial 1 (c₁ + c₂) = Polynomial.monomial 1 c₁ + Polynomial.monomial 1 c₂
          simp [map_add]
        exact hadd ▸ p.asHomogeneousIdeal.toIdeal.add_mem hc₁ hc₂
      · intro r c₁ hc₁m hc₁
        have hmul : (⟨Polynomial.monomial 1 (r • c₁),
            reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact I₀.smul_mem r hc₁m)⟩ :
            reesAlgebra I₀) =
            algebraMap A₀ (reesAlgebra I₀) r *
            ⟨Polynomial.monomial 1 c₁, reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact hc₁m)⟩ := by
          apply Subtype.ext
          simp [Polynomial.C_mul_monomial, smul_eq_mul]
        exact hmul ▸ Ideal.mul_mem_left _ _ hc₁
    have hmem_deg : ∀ a : A₀, a ∈ I₀ ^ m * I₀ →
        ∃ (hm : a ∈ I₀ ^ (m + 1)),
          (⟨Polynomial.monomial (m + 1) a, reesAlgebra.monomial_mem.mpr hm⟩ :
            reesAlgebra I₀) ∈ p.asHomogeneousIdeal.toIdeal := by
      intro a ha
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro b hb c hc
        refine ⟨by rw [pow_succ]; exact Ideal.mul_mem_mul hb hc, ?_⟩
        have heq : (⟨Polynomial.monomial (m + 1) (b * c),
            reesAlgebra.monomial_mem.mpr (by rw [pow_succ]; exact Ideal.mul_mem_mul hb hc)⟩ :
            reesAlgebra I₀) =
            ⟨Polynomial.monomial m b, reesAlgebra.monomial_mem.mpr hb⟩ *
            ⟨Polynomial.monomial 1 c, reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact hc)⟩ := by
          apply Subtype.ext
          simp [Polynomial.monomial_mul_monomial]
        rw [heq]
        exact Ideal.mul_mem_left _ _ (hdeg1 c hc)
      · rintro a₁ a₂ ⟨ha₁m, ha₁'⟩ ⟨ha₂m, ha₂'⟩
        refine ⟨Submodule.add_mem _ ha₁m ha₂m, ?_⟩
        have hadd : (⟨Polynomial.monomial (m + 1) (a₁ + a₂),
            reesAlgebra.monomial_mem.mpr (Submodule.add_mem _ ha₁m ha₂m)⟩ :
            reesAlgebra I₀) =
            ⟨Polynomial.monomial (m + 1) a₁, reesAlgebra.monomial_mem.mpr ha₁m⟩ +
            ⟨Polynomial.monomial (m + 1) a₂, reesAlgebra.monomial_mem.mpr ha₂m⟩ := by
          apply Subtype.ext
          change Polynomial.monomial (m + 1) (a₁ + a₂) =
            Polynomial.monomial (m + 1) a₁ + Polynomial.monomial (m + 1) a₂
          simp [map_add]
        exact hadd ▸ p.asHomogeneousIdeal.toIdeal.add_mem ha₁' ha₂'
    obtain ⟨_, hres⟩ := hmem_deg (f.val.coeff (m + 1)) (by rw [← pow_succ]; exact f.2 (m + 1))
    exact hres
  obtain ⟨j, hj⟩ := hex
  have hp : p ∈ ProjectiveSpectrum.basicOpen (reesPiece I₀) (tzI j) :=
    (ProjectiveSpectrum.mem_basicOpen _ _ _).mpr hj
  have : (p : ProjectiveSpectrum (reesPiece I₀)).asHomogeneousIdeal.toIdeal.IsPrime :=
    ProjectiveSpectrum.isPrime p
  have hmem : (tzI j : reesAlgebra I₀) ∈ (p : ProjectiveSpectrum (reesPiece I₀)).asHomogeneousIdeal.toIdeal.primeCompl := hj
  have hufm_at : UniqueFactorizationMonoid
      (HomogeneousLocalization.AtPrime (reesPiece I₀) p.asHomogeneousIdeal.toIdeal) := by
    let : Algebra (HomogeneousLocalization.Away (reesPiece I₀) (tzI j))
        (HomogeneousLocalization.AtPrime (reesPiece I₀) p.asHomogeneousIdeal.toIdeal) :=
      (HomogeneousLocalization.mapId (reesPiece I₀) (Submonoid.powers_le.mpr hmem)).toAlgebra
    have hloc := ProjectiveSpectrum.Proj.isLocalization_atPrime (reesPiece I₀) (tzI j) ⟨p, hp⟩
      (tzI_mem_piece j) Nat.one_pos
    have : ((ProjectiveSpectrum.Proj.toSpec (reesPiece I₀) (tzI j)).base ⟨p, hp⟩).asIdeal.IsPrime :=
      PrimeSpectrum.isPrime _
    have : IsLocalization
        ((ProjectiveSpectrum.Proj.toSpec (reesPiece I₀) (tzI j)).base ⟨p, hp⟩).asIdeal.primeCompl
        (HomogeneousLocalization.AtPrime (reesPiece I₀) p.asHomogeneousIdeal.toIdeal) := hloc
    have : IsDomain (HomogeneousLocalization.Away (reesPiece I₀) (tzI j)) := (away_ufm j).1
    have : UniqueFactorizationMonoid (HomogeneousLocalization.Away (reesPiece I₀) (tzI j)) :=
      (away_ufm j).2
    exact UniqueFactorizationMonoid.of_isLocalization
      ((ProjectiveSpectrum.Proj.toSpec (reesPiece I₀) (tzI j)).base ⟨p, hp⟩).asIdeal.primeCompl
      (HomogeneousLocalization.AtPrime (reesPiece I₀) p.asHomogeneousIdeal.toIdeal)
  exact (Proj.stalkIso' (reesPiece I₀) p).symm.toMulEquiv.uniqueFactorizationMonoid hufm_at

def tzJ0 : reesAlgebra J₀ :=
  ⟨Polynomial.monomial 1 xA, reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact Ideal.subset_span (by simp))⟩

def tzJ1 : reesAlgebra J₀ :=
  ⟨Polynomial.monomial 1 (yA ^ 2), reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact Ideal.subset_span (by simp))⟩

lemma tzJ0_mem_piece : tzJ0 ∈ reesPiece J₀ 1 := fun i hi => by
  simp [tzJ0, Polynomial.coeff_monomial, hi.symm]

lemma tzJ1_mem_piece : tzJ1 ∈ reesPiece J₀ 1 := fun i hi => by
  simp [tzJ1, Polynomial.coeff_monomial, hi.symm]

def EvenPoly : Subring R₀ where
  carrier := {f : R₀ | ∀ d ∈ f.support, Even (d 0 + d 1)}
  zero_mem' d hd := by simp at hd
  one_mem' d hd := by
    rw [MvPolynomial.support_one] at hd
    simp only [Finset.mem_singleton] at hd
    subst hd
    simp
  add_mem' {a b} ha hb d hd := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
    · exact ha d h
    · exact hb d h
  neg_mem' {a} ha d hd := by
    rw [MvPolynomial.support_neg] at hd
    exact ha d hd
  mul_mem' {a b} ha hb d hd := by
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b hd)
    simpa [add_add_add_comm] using (ha d₁ hd₁).add (hb d₂ hd₂)

def J_sigma₀ : R₀ →+* R₀ := MvPolynomial.eval₂Hom (algebraMap ℚ R₀) ![X₀ ^ 2, X₀ * Y₀]

lemma J_sigma₀_eval : (MvPolynomial.eval (0 : Fin 2 → ℚ)).comp J_sigma₀ = MvPolynomial.eval 0 := by
  apply MvPolynomial.ringHom_ext'
  · ext q; simp [J_sigma₀]
  · intro i; fin_cases i <;> simp [J_sigma₀, X₀, Y₀]

lemma J_sigma₀_compl : ∀ s ∈ m₀.primeCompl, J_sigma₀ s ∈ m₀.primeCompl := by
  intro s hs hmem
  apply hs
  change MvPolynomial.eval 0 s = 0
  rw [← RingHom.congr_fun J_sigma₀_eval s]
  exact hmem

def J_sigmaA : A₀ →+* A₀ := IsLocalization.lift (M := m₀.primeCompl) (S := A₀)
  (g := (algebraMap R₀ A₀).comp J_sigma₀) fun s =>
    IsLocalization.map_units A₀ ⟨J_sigma₀ s.1, J_sigma₀_compl s.1 s.2⟩

lemma J_hm_unit : ∀ s : m₀.primeCompl, IsUnit (algebraMap R₀ (FractionRing R₀) s.1) := fun s =>
  IsUnit.mk0 _ fun h =>
    s.2 ((IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h)) ▸ m₀.zero_mem)

def J_iotaFrac : A₀ →+* FractionRing R₀ := IsLocalization.lift (M := m₀.primeCompl) (S := A₀)
  (g := algebraMap R₀ (FractionRing R₀)) J_hm_unit

lemma J_iotaFrac_inj : Function.Injective J_iotaFrac := by
  intro a b hab
  obtain ⟨⟨ra, ⟨sa, hsa⟩⟩, rfl⟩ := IsLocalization.mk'_surjective m₀.primeCompl a
  obtain ⟨⟨rb, ⟨sb, hsb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective m₀.primeCompl b
  have hmul : algebraMap R₀ (FractionRing R₀) (ra * sb) =
      algebraMap R₀ (FractionRing R₀) (rb * sa) := by
    have ha' := congr_arg (· * algebraMap R₀ (FractionRing R₀) sa *
      algebraMap R₀ (FractionRing R₀) sb) hab
    have h1 : ∀ (r s : R₀) (hs : s ∈ m₀.primeCompl),
        J_iotaFrac (IsLocalization.mk' A₀ r ⟨s, hs⟩) * algebraMap R₀ (FractionRing R₀) s =
          algebraMap R₀ (FractionRing R₀) r := fun r s hs => by
      rw [J_iotaFrac, ← IsLocalization.lift_eq (M := m₀.primeCompl) (S := A₀)
        (g := algebraMap R₀ (FractionRing R₀)) J_hm_unit s,
        ← map_mul, IsLocalization.mk'_spec]
      exact IsLocalization.lift_eq _ _
    simp only [map_mul]
    calc algebraMap R₀ (FractionRing R₀) ra * algebraMap R₀ (FractionRing R₀) sb
        = J_iotaFrac (IsLocalization.mk' A₀ ra ⟨sa, hsa⟩) *
            algebraMap R₀ (FractionRing R₀) sa * algebraMap R₀ (FractionRing R₀) sb := by
          rw [h1 ra sa hsa]
      _ = J_iotaFrac (IsLocalization.mk' A₀ rb ⟨sb, hsb⟩) *
            algebraMap R₀ (FractionRing R₀) sb * algebraMap R₀ (FractionRing R₀) sa := by
          rw [ha']; ring
      _ = algebraMap R₀ (FractionRing R₀) rb * algebraMap R₀ (FractionRing R₀) sa := by
          rw [h1 rb sb hsb]
  have heq : ra * sb = rb * sa := IsFractionRing.injective R₀ (FractionRing R₀) hmul
  rw [IsLocalization.mk'_eq_iff_eq, mul_comm sb ra, heq, mul_comm rb sa]

lemma J_X0_ne : algebraMap R₀ (FractionRing R₀) X₀ ≠ 0 := by
  intro h
  have : X₀ = 0 := IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h)
  have hc := congr_arg (fun p : R₀ => p.coeff (Finsupp.single 0 1)) this
  simp [X₀, MvPolynomial.coeff_X] at hc

def J_evalPoly : A₀[X] →+* FractionRing R₀ :=
  Polynomial.eval₂RingHom (J_iotaFrac.comp J_sigmaA) ((algebraMap R₀ (FractionRing R₀) X₀ ^ 2)⁻¹)

def J_evalRees : reesAlgebra J₀ →+* FractionRing R₀ :=
  J_evalPoly.comp (reesAlgebra J₀).val

lemma J_tzJ0_unit : ∀ s : Submonoid.powers tzJ0, IsUnit (J_evalRees s.1) := by
  rintro ⟨_, n, rfl⟩
  have h1 : J_evalRees tzJ0 = 1 := by
    change J_evalPoly (Polynomial.monomial 1 xA) = 1
    rw [J_evalPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, pow_one]
    simp only [RingHom.coe_comp, Function.comp_apply, xA, zA, z₀, J_sigmaA, IsLocalization.lift_eq,
      J_iotaFrac, J_sigma₀, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, map_pow]
    exact mul_inv_cancel₀ (pow_ne_zero 2 J_X0_ne)
  rw [map_pow, h1, one_pow]
  exact isUnit_one

def J_psiLoc : Localization (Submonoid.powers tzJ0) →+* FractionRing R₀ :=
  IsLocalization.lift J_tzJ0_unit

def J_phi : HomogeneousLocalization.Away (reesPiece J₀) tzJ0 →+* FractionRing R₀ :=
  J_psiLoc.comp (homValRingHom (reesPiece J₀) (Submonoid.powers tzJ0))

lemma tzJ0_pow_val (d : ℕ) : (tzJ0 ^ d : reesAlgebra J₀).val = Polynomial.monomial d (xA ^ d) := by
  induction d with
  | zero => simp [Polynomial.monomial_zero_left]
  | succ d hd =>
    rw [pow_succ, Subalgebra.coe_mul, hd, tzJ0, Polynomial.monomial_mul_monomial, pow_succ]

lemma tzJ0_pow_mem_piece (d : ℕ) : (tzJ0 ^ d : reesAlgebra J₀) ∈ reesPiece J₀ d :=
  fun i hi => by rw [tzJ0_pow_val, Polynomial.coeff_monomial]; exact if_neg hi.symm

def J_v0 : HomogeneousLocalization.Away (reesPiece J₀) tzJ0 :=
  HomogeneousLocalization.mk ⟨1, ⟨tzJ1, tzJ1_mem_piece⟩, ⟨tzJ0, tzJ0_mem_piece⟩, ⟨1, pow_one _⟩⟩

lemma J_phi_v0 : J_phi J_v0 = algebraMap R₀ (FractionRing R₀) (Y₀ ^ 2) := by
  rw [J_phi, RingHom.coe_comp, Function.comp_apply]
  change J_psiLoc (HomogeneousLocalization.val J_v0) = _
  rw [J_v0, HomogeneousLocalization.val_mk, Localization.mk_eq_mk', J_psiLoc,
    IsLocalization.lift_mk']
  change J_evalRees tzJ1 * ((J_tzJ0_unit ⟨tzJ0, ⟨1, pow_one _⟩⟩).unit⁻¹ : _) = _
  have htzj0 : J_evalRees tzJ0 = 1 := by
    change J_evalPoly (tzJ0 : A₀[X]) = 1
    rw [tzJ0, J_evalPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, pow_one,
      RingHom.coe_comp, Function.comp_apply, xA, zA, z₀, J_sigmaA, IsLocalization.lift_eq,
      RingHom.coe_comp, Function.comp_apply, J_sigma₀, MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_zero, J_iotaFrac, IsLocalization.lift_eq, map_pow]
    exact mul_inv_cancel₀ (pow_ne_zero 2 J_X0_ne)
  have hu1 : (J_tzJ0_unit ⟨tzJ0, ⟨1, pow_one _⟩⟩).unit = 1 := by ext; exact htzj0
  rw [hu1, inv_one, Units.val_one, mul_one]
  change J_evalPoly (tzJ1 : A₀[X]) = _
  rw [tzJ1, J_evalPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    pow_one, map_pow, RingHom.coe_comp, Function.comp_apply, yA, zA, z₀, J_sigmaA,
    IsLocalization.lift_eq, RingHom.coe_comp, Function.comp_apply, J_sigma₀,
    MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero, J_iotaFrac,
    IsLocalization.lift_eq, map_mul, mul_pow, mul_right_comm,
    mul_inv_cancel₀ (pow_ne_zero 2 J_X0_ne), one_mul, map_pow]

lemma J_phi_v0_mk :
    J_phi (reesHomLocMk tzJ0 1 (yA ^ 2)
      (by rw [pow_one]; exact Ideal.subset_span (by simp)) (tzJ0_pow_mem_piece 1)) =
      algebraMap R₀ (FractionRing R₀) (Y₀ ^ 2) := by
  convert J_phi_v0 using 2
  apply HomogeneousLocalization.val_injective
  simp [reesHomLocMk, J_v0, tzJ1, HomogeneousLocalization.val_mk]

lemma J_phi_degZero (r : A₀) : J_phi (degZeroToAway tzJ0 r) = J_iotaFrac (J_sigmaA r) := by
  rw [J_phi, RingHom.coe_comp, Function.comp_apply, degZeroToAway, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk]
  change J_psiLoc (HomogeneousLocalization.val (degZeroAway tzJ0 r)) = _
  rw [degZeroAway_val, J_psiLoc, IsLocalization.lift_eq]
  change J_evalPoly (Polynomial.C r) = _
  exact Polynomial.eval₂_C _ _

lemma J_sigma_even (r : R₀) : J_sigma₀ r ∈ EvenPoly := by
  induction r using MvPolynomial.induction_on with
  | C q =>
    intro d hd
    by_cases hq : q = 0
    · simp [J_sigma₀, hq] at hd
    · have hmem : d ∈ (MvPolynomial.C q : R₀).support := by simpa [J_sigma₀] using hd
      have : d = 0 := by
        rw [MvPolynomial.support_C] at hmem
        split_ifs at hmem <;> simp_all
      subst this; simp
  | add a b ha hb =>
    rw [map_add]
    exact EvenPoly.add_mem ha hb
  | mul_X p i hp =>
    rw [map_mul]
    refine EvenPoly.mul_mem hp ?_
    fin_cases i
    · simp only [J_sigma₀, MvPolynomial.eval₂Hom_X']
      intro d hd
      have h0 : (![X₀ ^ 2, X₀ * Y₀] : Fin 2 → R₀) ⟨0, by decide⟩ = X₀ ^ 2 := rfl
      rw [h0] at hd
      have hX2 : X₀ ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℚ) := by
        simp [X₀, sq, MvPolynomial.monomial_eq]
      rw [hX2, MvPolynomial.support_monomial] at hd
      simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hd
      subst hd; simp
    · simp only [J_sigma₀, MvPolynomial.eval₂Hom_X']
      intro d hd
      have h1 : (![X₀ ^ 2, X₀ * Y₀] : Fin 2 → R₀) ⟨1, by decide⟩ = X₀ * Y₀ := rfl
      rw [h1] at hd
      have hXY : X₀ * Y₀ = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℚ) := by
        simp [X₀, Y₀, MvPolynomial.monomial_eq]
      rw [hXY, MvPolynomial.support_monomial] at hd
      simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hd
      subst hd; simp

lemma J_himg_A (a : A₀) :
    ∃ f g : R₀, f ∈ EvenPoly ∧ g ∈ EvenPoly ∧ g ∉ m₀ ∧
      J_iotaFrac (J_sigmaA a) =
        algebraMap R₀ (FractionRing R₀) f / algebraMap R₀ (FractionRing R₀) g := by
  obtain ⟨⟨r, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective m₀.primeCompl a
  refine ⟨J_sigma₀ r, J_sigma₀ s, J_sigma_even r, J_sigma_even s, J_sigma₀_compl s hs, ?_⟩
  have h1 : J_sigmaA (IsLocalization.mk' A₀ r ⟨s, hs⟩) =
      IsLocalization.mk' A₀ (J_sigma₀ r) ⟨J_sigma₀ s, J_sigma₀_compl s hs⟩ := by
    symm
    rw [IsLocalization.mk'_eq_iff_eq_mul]
    have hmul : J_sigmaA (IsLocalization.mk' A₀ r ⟨s, hs⟩) * algebraMap R₀ A₀ (J_sigma₀ s) =
        algebraMap R₀ A₀ (J_sigma₀ r) := by
      change J_sigmaA (IsLocalization.mk' A₀ r ⟨s, hs⟩) * ((algebraMap R₀ A₀).comp J_sigma₀) s = _
      rw [J_sigmaA, ← IsLocalization.lift_eq (M := m₀.primeCompl) (S := A₀)
        (g := (algebraMap R₀ A₀).comp J_sigma₀)
        (fun y => IsLocalization.map_units A₀ ⟨J_sigma₀ y.1, J_sigma₀_compl y.1 y.2⟩) s,
        ← map_mul, IsLocalization.mk'_spec, IsLocalization.lift_eq]
      rfl
    exact hmul.symm
  rw [h1]
  have h2 : J_iotaFrac (IsLocalization.mk' A₀ (J_sigma₀ r) ⟨J_sigma₀ s, J_sigma₀_compl s hs⟩) *
      algebraMap R₀ (FractionRing R₀) (J_sigma₀ s) = algebraMap R₀ (FractionRing R₀) (J_sigma₀ r) := by
    rw [J_iotaFrac, ← IsLocalization.lift_eq (M := m₀.primeCompl) (S := A₀)
      (g := algebraMap R₀ (FractionRing R₀)) J_hm_unit (J_sigma₀ s),
      ← map_mul, IsLocalization.mk'_spec]
    exact IsLocalization.lift_eq _ _
  have hs0 : algebraMap R₀ (FractionRing R₀) (J_sigma₀ s) ≠ 0 := fun h => by
    have : J_sigma₀ s = 0 := IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h)
    exact J_sigma₀_compl s hs (this ▸ m₀.zero_mem)
  exact eq_div_of_mul_eq hs0 h2

lemma J_hmk_even (n : ℕ) (a : A₀) (ha : a ∈ J₀ ^ n) :
    ∃ f g : R₀, f ∈ EvenPoly ∧ g ∈ EvenPoly ∧ g ∉ m₀ ∧
      J_phi (reesHomLocMk tzJ0 n a ha (tzJ0_pow_mem_piece n)) =
        algebraMap R₀ (FractionRing R₀) f / algebraMap R₀ (FractionRing R₀) g := by
  induction n generalizing a with
  | zero =>
    rw [degZeroToAway_eq_mk0 tzJ0 a ha (tzJ0_pow_mem_piece 0), J_phi_degZero a]
    exact J_himg_A a
  | succ n ih =>
    have hstep : ∀ x : A₀, x ∈ J₀ ^ n * J₀ →
        ∃ (hm : x ∈ J₀ ^ (n + 1)), ∃ f g : R₀, f ∈ EvenPoly ∧ g ∈ EvenPoly ∧ g ∉ m₀ ∧
          J_phi (reesHomLocMk tzJ0 (n + 1) x hm (tzJ0_pow_mem_piece (n + 1))) =
            algebraMap R₀ (FractionRing R₀) f / algebraMap R₀ (FractionRing R₀) g := by
      intro x hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro b hb c hc
        refine ⟨by rw [pow_succ]; exact Ideal.mul_mem_mul hb hc, ?_⟩
        rw [reesHomLocMk_mul tzJ0 n 1 b c hb (by rw [pow_one]; exact hc)
          (tzJ0_pow_mem_piece n) (tzJ0_pow_mem_piece 1) (tzJ0_pow_mem_piece (n + 1)), map_mul]
        obtain ⟨f₁, g₁, hf₁, hg₁, hg₁m, h1⟩ := ih b hb
        have h2 : ∃ f₂ g₂ : R₀, f₂ ∈ EvenPoly ∧ g₂ ∈ EvenPoly ∧ g₂ ∉ m₀ ∧
            J_phi (reesHomLocMk tzJ0 1 c (by rw [pow_one]; exact hc) (tzJ0_pow_mem_piece 1)) =
              algebraMap R₀ (FractionRing R₀) f₂ / algebraMap R₀ (FractionRing R₀) g₂ := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
          · rintro q (rfl | rfl)
            · refine ⟨1, 1, EvenPoly.one_mem, EvenPoly.one_mem, fun h => m₀_isPrime.ne_top
                (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), ?_⟩
              rw [reesHomLocMk_self1 tzJ0 xA (by rw [pow_one]; exact Ideal.subset_span (by simp))
                (tzJ0_pow_mem_piece 1) rfl, map_one, map_one, div_one]
            · refine ⟨Y₀ ^ 2, 1, ?_, EvenPoly.one_mem, fun h => m₀_isPrime.ne_top
                (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), ?_⟩
              · intro d hd
                have hY2 : Y₀ ^ 2 = MvPolynomial.monomial (Finsupp.single 1 2) (1 : ℚ) := by
                  simp [Y₀, sq, MvPolynomial.monomial_eq]
                rw [hY2, MvPolynomial.support_monomial] at hd
                simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hd
                subst hd; simp
              · rw [map_one, div_one]
                exact J_phi_v0_mk
          · refine ⟨0, 1, EvenPoly.zero_mem, EvenPoly.one_mem, fun h => m₀_isPrime.ne_top
              (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), ?_⟩
            rw [reesHomLocMk_zero, map_zero, map_zero, zero_div]
          · rintro c₁ c₂ hc₁m hc₂m ⟨fa, ga, hfa, hga, hgam, ha'⟩ ⟨fb, gb, hfb, hgb, hgbm, hb'⟩
            refine ⟨fa * gb + fb * ga, ga * gb,
              EvenPoly.add_mem (EvenPoly.mul_mem hfa hgb) (EvenPoly.mul_mem hfb hga),
              EvenPoly.mul_mem hga hgb, m₀_isPrime.mul_notMem hgam hgbm, ?_⟩
            rw [reesHomLocMk_add tzJ0 1 c₁ c₂ (by rw [pow_one]; exact hc₁m)
              (by rw [pow_one]; exact hc₂m) (tzJ0_pow_mem_piece 1), map_add, ha', hb']
            have hga0 : algebraMap R₀ (FractionRing R₀) ga ≠ 0 := fun h =>
              hgam (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
            have hgb0 : algebraMap R₀ (FractionRing R₀) gb ≠ 0 := fun h =>
              hgbm (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
            rw [div_add_div _ _ hga0 hgb0, ← map_mul, ← map_mul, ← map_mul, ← map_add,
              mul_comm ga fb]
          · rintro r c₁ hc₁m ⟨fb, gb, hfb, hgb, hgbm, hb'⟩
            obtain ⟨fa, ga, hfa, hga, hgam, ha'⟩ := J_himg_A r
            refine ⟨fa * fb, ga * gb, EvenPoly.mul_mem hfa hfb, EvenPoly.mul_mem hga hgb,
              m₀_isPrime.mul_notMem hgam hgbm, ?_⟩
            rw [reesHomLocMk_smul1 tzJ0 r c₁ hc₁m (tzJ0_pow_mem_piece 1), map_mul, J_phi_degZero r,
              ha', hb']
            simp only [map_mul]
            rw [div_mul_div_comm]
        obtain ⟨f₂, g₂, hf₂, hg₂, hg₂m, h2'⟩ := h2
        refine ⟨f₁ * f₂, g₁ * g₂, EvenPoly.mul_mem hf₁ hf₂, EvenPoly.mul_mem hg₁ hg₂,
          m₀_isPrime.mul_notMem hg₁m hg₂m, ?_⟩
        rw [h1, h2']
        simp only [map_mul]
        rw [div_mul_div_comm]
      · rintro a₁ a₂ ⟨ha₁m, f₁, g₁, hf₁, hg₁, hg₁m, h1⟩ ⟨ha₂m, f₂, g₂, hf₂, hg₂, hg₂m, h2⟩
        refine ⟨Submodule.add_mem _ ha₁m ha₂m, f₁ * g₂ + f₂ * g₁, g₁ * g₂,
          EvenPoly.add_mem (EvenPoly.mul_mem hf₁ hg₂) (EvenPoly.mul_mem hf₂ hg₁),
          EvenPoly.mul_mem hg₁ hg₂, m₀_isPrime.mul_notMem hg₁m hg₂m, ?_⟩
        rw [reesHomLocMk_add tzJ0 (n + 1) a₁ a₂ ha₁m ha₂m (tzJ0_pow_mem_piece (n + 1)),
          map_add, h1, h2]
        have hg₁0 : algebraMap R₀ (FractionRing R₀) g₁ ≠ 0 := fun h =>
          hg₁m (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
        have hg₂0 : algebraMap R₀ (FractionRing R₀) g₂ ≠ 0 := fun h =>
          hg₂m (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
        rw [div_add_div _ _ hg₁0 hg₂0, ← map_mul, ← map_mul, ← map_mul, ← map_add,
          mul_comm g₁ f₂]
    obtain ⟨_, hres⟩ := hstep a (by rw [← pow_succ]; exact ha)
    exact hres

lemma J_even_img (z : HomogeneousLocalization.Away (reesPiece J₀) tzJ0) :
    ∃ f g : R₀, f ∈ EvenPoly ∧ g ∈ EvenPoly ∧ g ∉ m₀ ∧
      J_phi z = algebraMap R₀ (FractionRing R₀) f / algebraMap R₀ (FractionRing R₀) g := by
  have hpow_ne : ∀ d : ℕ, xA ^ d ≠ 0 := fun d => pow_ne_zero d (zA_ne_zero 0)
  obtain ⟨⟨deg, ⟨f, hf⟩, ⟨g, hg⟩, ⟨d, hd⟩⟩, hz⟩ := HomogeneousLocalization.mk_surjective z
  have hd_eq : d = deg := by
    by_contra hdn
    have h0 : g.val.coeff d = 0 := hg d hdn
    have hgd : (g : reesAlgebra J₀) = tzJ0 ^ d := hd.symm
    rw [hgd, tzJ0_pow_val, Polynomial.coeff_monomial, if_pos rfl] at h0
    exact hpow_ne d h0
  have hf_eq : f = ⟨Polynomial.monomial deg (f.val.coeff deg),
      reesAlgebra.monomial_mem.mpr (f.2 deg)⟩ := by
    apply Subtype.ext
    ext i
    rw [Polynomial.coeff_monomial]
    split_ifs with hin
    · subst hin; rfl
    · exact hf i (Ne.symm hin)
  have hg_eq : g = tzJ0 ^ deg := hd_eq ▸ hd.symm
  have heq_mk : z = reesHomLocMk tzJ0 deg (f.val.coeff deg) (f.2 deg) (tzJ0_pow_mem_piece deg) := by
    rw [← hz]
    apply HomogeneousLocalization.val_injective
    simp only [reesHomLocMk, HomogeneousLocalization.val_mk, Localization.mk_eq_mk',
      IsLocalization.mk'_eq_iff_eq]
    conv_lhs => rw [hf_eq]
    conv_rhs => rw [hg_eq]
  rw [heq_mk]
  exact J_hmk_even deg (f.val.coeff deg) (f.2 deg)

lemma J_img_loc (z : HomogeneousLocalization.Away (reesPiece J₀) tzJ0) :
    ∃ b : A₀, J_phi z = J_iotaFrac b := by
  obtain ⟨f, g, _, _, hg, hz⟩ := J_even_img z
  refine ⟨IsLocalization.mk' (M := m₀.primeCompl) A₀ f (⟨g, hg⟩ : m₀.primeCompl), ?_⟩
  rw [hz]
  have h1 : J_iotaFrac (IsLocalization.mk' (M := m₀.primeCompl) A₀ f (⟨g, hg⟩ : m₀.primeCompl)) *
      algebraMap R₀ (FractionRing R₀) g = algebraMap R₀ (FractionRing R₀) f := by
    rw [J_iotaFrac, ← IsLocalization.lift_eq (M := m₀.primeCompl) (S := A₀)
      (g := algebraMap R₀ (FractionRing R₀)) J_hm_unit g,
      ← map_mul, IsLocalization.mk'_spec]
    exact IsLocalization.lift_eq _ _
  have hg0 : algebraMap R₀ (FractionRing R₀) g ≠ 0 := fun h =>
    hg (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
  exact (eq_div_of_mul_eq hg0 h1).symm

def J_phi_loc : HomogeneousLocalization.Away (reesPiece J₀) tzJ0 →+* A₀ where
  toFun z := Classical.choose (J_img_loc z)
  map_one' := J_iotaFrac_inj (by
    have h1 := Classical.choose_spec (J_img_loc 1)
    rw [← h1, map_one, map_one])
  map_mul' x y := J_iotaFrac_inj (by
    have hxy := Classical.choose_spec (J_img_loc (x * y))
    have hx := Classical.choose_spec (J_img_loc x)
    have hy := Classical.choose_spec (J_img_loc y)
    rw [← hxy, map_mul, map_mul, ← hx, ← hy])
  map_zero' := J_iotaFrac_inj (by
    have h0 := Classical.choose_spec (J_img_loc 0)
    rw [← h0, map_zero, map_zero])
  map_add' x y := J_iotaFrac_inj (by
    have hxy := Classical.choose_spec (J_img_loc (x + y))
    have hx := Classical.choose_spec (J_img_loc x)
    have hy := Classical.choose_spec (J_img_loc y)
    rw [← hxy, map_add, map_add, ← hx, ← hy])

lemma J_phi_loc_spec (z : HomogeneousLocalization.Away (reesPiece J₀) tzJ0) :
    J_iotaFrac (J_phi_loc z) = J_phi z :=
  (Classical.choose_spec (J_img_loc z)).symm

local instance : IsLocalRing A₀ := isLocal_A₀

def J_q : Ideal (HomogeneousLocalization.Away (reesPiece J₀) tzJ0) :=
  Ideal.comap J_phi_loc (IsLocalRing.maximalIdeal A₀)

local instance : J_q.IsPrime := Ideal.IsPrime.comap J_phi_loc

def J_q_spec : PrimeSpectrum (HomogeneousLocalization.Away (reesPiece J₀) tzJ0) :=
  ⟨J_q, inferInstance⟩

lemma J_AtP_rep (AtP : Type) [CommRing AtP]
    [Algebra (HomogeneousLocalization.Away (reesPiece J₀) tzJ0) AtP]
    [IsLocalization J_q.primeCompl AtP]
    (φ_stalk : AtP →+* A₀)
    (hφ_stalk : ∀ z, φ_stalk (algebraMap _ AtP z) = J_phi_loc z)
    (w : AtP) :
    ∃ f g : R₀, f ∈ EvenPoly ∧ g ∈ EvenPoly ∧ g ∉ m₀ ∧
      J_iotaFrac (φ_stalk w) =
        algebraMap R₀ (FractionRing R₀) f / algebraMap R₀ (FractionRing R₀) g ∧
      (¬ IsUnit w → f ∈ m₀) := by
  obtain ⟨⟨nw, ⟨dw, hdw⟩⟩, hweq⟩ := IsLocalization.mk'_surjective J_q.primeCompl w
  obtain ⟨fn, gn, hfn, hgn, hgnm, hne⟩ := J_even_img nw
  obtain ⟨fd, gd, hfd, hgd, hgdm, hde⟩ := J_even_img dw
  have hfd_n0 : fd ∉ m₀ := by
    intro hfdm
    apply hdw
    change J_phi_loc dw ∈ IsLocalRing.maximalIdeal A₀
    have hι_fd : J_iotaFrac (J_phi_loc dw) = algebraMap R₀ (FractionRing R₀) fd /
        algebraMap R₀ (FractionRing R₀) gd := by rw [J_phi_loc_spec]; exact hde
    have hgd0 : algebraMap R₀ (FractionRing R₀) gd ≠ 0 := fun h =>
      hgdm (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
    have heq_A : J_phi_loc dw * algebraMap R₀ A₀ gd = algebraMap R₀ A₀ fd := by
      apply J_iotaFrac_inj
      simp only [map_mul, J_iotaFrac, IsLocalization.lift_eq]
      rw [← J_iotaFrac, hι_fd, div_mul_cancel₀ _ hgd0]
    have hmem_m : algebraMap R₀ A₀ fd ∈ IsLocalRing.maximalIdeal A₀ := by
      rw [← IsLocalization.AtPrime.under_maximalIdeal A₀ m₀] at hfdm
      exact hfdm
    rw [← heq_A] at hmem_m
    rcases Ideal.IsPrime.mem_or_mem inferInstance hmem_m with h | h
    · exact h
    · exfalso
      have : gd ∈ m₀ := by
        rw [← IsLocalization.AtPrime.under_maximalIdeal A₀ m₀]
        exact h
      exact hgdm this
  have hfrac : J_iotaFrac (φ_stalk w) =
      algebraMap R₀ (FractionRing R₀) (fn * gd) / algebraMap R₀ (FractionRing R₀) (gn * fd) := by
    have h1 : φ_stalk w * J_phi_loc dw = J_phi_loc nw := by
      rw [← hφ_stalk dw, ← hφ_stalk nw, ← map_mul, ← hweq, IsLocalization.mk'_spec]
    have h2 := congr_arg J_iotaFrac h1
    rw [map_mul, J_phi_loc_spec, J_phi_loc_spec, hne, hde] at h2
    have hfd0 : algebraMap R₀ (FractionRing R₀) fd ≠ 0 := fun h =>
      hfd_n0 (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
    have hgd0 : algebraMap R₀ (FractionRing R₀) gd ≠ 0 := fun h =>
      hgdm (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
    have hgn0 : algebraMap R₀ (FractionRing R₀) gn ≠ 0 := fun h =>
      hgnm (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
    simp only [map_mul]
    apply eq_div_of_mul_eq (mul_ne_zero hgn0 hfd0)
    have hmul := congr_arg
      (· * algebraMap R₀ (FractionRing R₀) gd * algebraMap R₀ (FractionRing R₀) gn) h2
    rw [mul_assoc (J_iotaFrac (φ_stalk w)), div_mul_cancel₀ _ hgd0,
      mul_assoc (algebraMap R₀ (FractionRing R₀) fn / algebraMap R₀ (FractionRing R₀) gn),
      mul_comm (algebraMap R₀ (FractionRing R₀) gd) (algebraMap R₀ (FractionRing R₀) gn),
      ← mul_assoc (algebraMap R₀ (FractionRing R₀) fn / algebraMap R₀ (FractionRing R₀) gn),
      div_mul_cancel₀ _ hgn0] at hmul
    calc J_iotaFrac (φ_stalk w) * (algebraMap R₀ (FractionRing R₀) gn * algebraMap R₀ (FractionRing R₀) fd)
        = J_iotaFrac (φ_stalk w) * algebraMap R₀ (FractionRing R₀) fd *
            algebraMap R₀ (FractionRing R₀) gn := by ring
      _ = algebraMap R₀ (FractionRing R₀) fn * algebraMap R₀ (FractionRing R₀) gd := hmul
  refine ⟨fn * gd, gn * fd, EvenPoly.mul_mem hfn hgd, EvenPoly.mul_mem hgn hfd,
    m₀_isPrime.mul_notMem hgnm hfd_n0, hfrac, fun hw => ?_⟩
  have hnw_q : nw ∈ J_q := by
    by_contra hnmem
    apply hw
    have hw_unit : IsUnit (w * algebraMap _ AtP dw) := by
      rw [← hweq, IsLocalization.mk'_spec]
      exact IsLocalization.map_units AtP (⟨nw, hnmem⟩ : J_q.primeCompl)
    exact isUnit_of_mul_isUnit_left hw_unit
  have hι_fn : J_iotaFrac (J_phi_loc nw) = algebraMap R₀ (FractionRing R₀) fn /
      algebraMap R₀ (FractionRing R₀) gn := by rw [J_phi_loc_spec]; exact hne
  have hgn0 : algebraMap R₀ (FractionRing R₀) gn ≠ 0 := fun h =>
    hgnm (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
  have heq_A : J_phi_loc nw * algebraMap R₀ A₀ gn = algebraMap R₀ A₀ fn := by
    apply J_iotaFrac_inj
    simp only [map_mul, J_iotaFrac, IsLocalization.lift_eq]
    rw [← J_iotaFrac, hι_fn, div_mul_cancel₀ _ hgn0]
  have hmem_m : algebraMap R₀ A₀ fn ∈ IsLocalRing.maximalIdeal A₀ := by
    rw [← heq_A]
    exact Ideal.mul_mem_right _ _ hnw_q
  have hfn_m : fn ∈ m₀ := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal A₀ m₀]
    exact hmem_m
  exact Ideal.mul_mem_right _ _ hfn_m

lemma J_non_ufm_from_AtP (AtP : Type) [CommRing AtP]
    [Algebra (HomogeneousLocalization.Away (reesPiece J₀) tzJ0) AtP]
    [IsLocalization J_q.primeCompl AtP]
    (φ_stalk : AtP →+* A₀)
    (hφ_stalk : ∀ z, φ_stalk (algebraMap _ AtP z) = J_phi_loc z) :
    ¬ UniqueFactorizationMonoid AtP := by
  let x_0 : HomogeneousLocalization.Away (reesPiece J₀) tzJ0 := degZeroToAway tzJ0 xA
  let y_0 : HomogeneousLocalization.Away (reesPiece J₀) tzJ0 := degZeroToAway tzJ0 yA
  let v_0 : HomogeneousLocalization.Away (reesPiece J₀) tzJ0 := J_v0
  let x_P : AtP := algebraMap _ AtP x_0
  let y_P : AtP := algebraMap _ AtP y_0
  let v_P : AtP := algebraMap _ AtP v_0
  have hx_loc : J_phi_loc x_0 = algebraMap R₀ A₀ (X₀ ^ 2) := by
    apply J_iotaFrac_inj
    rw [J_phi_loc_spec]
    dsimp only [x_0]
    rw [J_phi_degZero, xA, zA, z₀, J_sigmaA, IsLocalization.lift_eq, RingHom.coe_comp,
      Function.comp_apply, J_sigma₀, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, J_iotaFrac,
      IsLocalization.lift_eq, map_pow]
  have hy_loc : J_phi_loc y_0 = algebraMap R₀ A₀ (X₀ * Y₀) := by
    apply J_iotaFrac_inj
    rw [J_phi_loc_spec]
    dsimp only [y_0]
    rw [J_phi_degZero, yA, zA, z₀, J_sigmaA, IsLocalization.lift_eq, RingHom.coe_comp,
      Function.comp_apply, J_sigma₀, MvPolynomial.eval₂Hom_X', Matrix.cons_val_one,
      Matrix.cons_val_zero, J_iotaFrac, IsLocalization.lift_eq, map_mul]
  have hv_loc : J_phi_loc v_0 = algebraMap R₀ A₀ (Y₀ ^ 2) := by
    apply J_iotaFrac_inj
    rw [J_phi_loc_spec]
    dsimp only [v_0]
    rw [J_phi_v0, J_iotaFrac, IsLocalization.lift_eq]
  have hx_stalk : φ_stalk x_P = algebraMap R₀ A₀ (X₀ ^ 2) := by
    simpa [x_P, hφ_stalk x_0] using hx_loc
  have hy_stalk : φ_stalk y_P = algebraMap R₀ A₀ (X₀ * Y₀) := by
    simpa [y_P, hφ_stalk y_0] using hy_loc
  have hv_stalk : φ_stalk v_P = algebraMap R₀ A₀ (Y₀ ^ 2) := by
    simpa [v_P, hφ_stalk v_0] using hv_loc
  have hx_nu : ¬ IsUnit x_P := by
    intro h
    have hu : IsUnit (algebraMap R₀ A₀ (X₀ ^ 2)) := hx_stalk ▸ h.map φ_stalk
    have hm : X₀ ^ 2 ∈ m₀ := by simp [m₀, X₀]
    rw [← IsLocalization.AtPrime.under_maximalIdeal A₀ m₀] at hm
    exact (IsLocalRing.notMem_maximalIdeal.mpr hu) hm
  have hx_irr : Irreducible x_P := by
    refine ⟨hx_nu, fun a b hab => ?_⟩
    by_contra hnu
    rw [not_or] at hnu
    obtain ⟨fa, ga, hfa_e, _, hga_nm, ha_eq, ha_m⟩ :=
      J_AtP_rep AtP φ_stalk hφ_stalk a
    obtain ⟨fb, gb, hfb_e, _, hgb_nm, hb_eq, hb_m⟩ :=
      J_AtP_rep AtP φ_stalk hφ_stalk b
    have hfa_m : fa ∈ m₀ := ha_m hnu.1
    have hfb_m : fb ∈ m₀ := hb_m hnu.2
    have hprod : algebraMap R₀ (FractionRing R₀) (X₀ ^ 2 * ga * gb) =
        algebraMap R₀ (FractionRing R₀) (fa * fb) := by
      have h0 : J_iotaFrac (φ_stalk x_P) =
          J_iotaFrac (φ_stalk a) * J_iotaFrac (φ_stalk b) := by
        rw [hab, map_mul, map_mul]
      rw [hx_stalk, ha_eq, hb_eq] at h0
      simp only [J_iotaFrac, IsLocalization.lift_eq] at h0
      have hga0 : algebraMap R₀ (FractionRing R₀) ga ≠ 0 := fun h =>
        hga_nm (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
      have hgb0 : algebraMap R₀ (FractionRing R₀) gb ≠ 0 := fun h =>
        hgb_nm (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
      have hmul := congr_arg
        (· * algebraMap R₀ (FractionRing R₀) ga * algebraMap R₀ (FractionRing R₀) gb) h0
      simp only [map_mul, map_pow] at hmul ⊢
      calc algebraMap R₀ (FractionRing R₀) X₀ ^ 2 * algebraMap R₀ (FractionRing R₀) ga *
            algebraMap R₀ (FractionRing R₀) gb
          = (algebraMap R₀ (FractionRing R₀) fa / algebraMap R₀ (FractionRing R₀) ga *
              (algebraMap R₀ (FractionRing R₀) fb / algebraMap R₀ (FractionRing R₀) gb)) *
              algebraMap R₀ (FractionRing R₀) ga * algebraMap R₀ (FractionRing R₀) gb := hmul
        _ = (algebraMap R₀ (FractionRing R₀) fa / algebraMap R₀ (FractionRing R₀) ga *
              algebraMap R₀ (FractionRing R₀) ga) *
              (algebraMap R₀ (FractionRing R₀) fb / algebraMap R₀ (FractionRing R₀) gb *
              algebraMap R₀ (FractionRing R₀) gb) := by ring
        _ = algebraMap R₀ (FractionRing R₀) fa * algebraMap R₀ (FractionRing R₀) fb := by
              rw [div_mul_cancel₀ _ hga0, div_mul_cancel₀ _ hgb0]
    have hpoly : X₀ ^ 2 * ga * gb = fa * fb :=
      IsFractionRing.injective R₀ (FractionRing R₀) hprod
    have hc_lhs : (X₀ ^ 2 * ga * gb).coeff (Finsupp.single 0 2) = ga.coeff 0 * gb.coeff 0 := by
      have hX2 : X₀ ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℚ) := by
        simp [X₀, sq, MvPolynomial.monomial_eq]
      rw [← zero_add (Finsupp.single 0 2), mul_assoc, mul_comm (X₀ ^ 2), hX2,
        MvPolynomial.coeff_mul_monomial, mul_one, MvPolynomial.coeff_mul,
        Finset.sum_eq_single (0, 0)]
      · intro x hx hx0
        have hxe : x.1 + x.2 = 0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have h12 : x.1 = 0 ∧ x.2 = 0 := add_eq_zero.mp hxe
        exact absurd (Prod.ext h12.1 h12.2) hx0
      · intro h0
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add 0)) h0
    have hdeg_ge2 : ∀ f : R₀, f ∈ EvenPoly → f ∈ m₀ →
        ∀ d ∈ f.support, 2 ≤ d 0 + d 1 := by
      intro f hfe hfm d hd
      have hd0 : d ≠ 0 := fun h => MvPolynomial.mem_support_iff.mp hd (h ▸ (mem_m₀_iff f).mp hfm)
      obtain ⟨k, hk⟩ := hfe d hd
      have hpos : 0 < d 0 + d 1 := by
        by_contra h0
        have h0' : d 0 = 0 ∧ d 1 = 0 := by omega
        exact hd0 (Finsupp.ext fun i => by fin_cases i <;> [exact h0'.1; exact h0'.2])
      omega
    have hc_rhs : (fa * fb).coeff (Finsupp.single 0 2) = 0 := by
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' : x.1 + x.2 = Finsupp.single 0 2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases h1 : x.1 ∈ fa.support
      · by_cases h2 : x.2 ∈ fb.support
        · exfalso
          have ha2 := hdeg_ge2 fa hfa_e hfa_m x.1 h1
          have hb2 := hdeg_ge2 fb hfb_e hfb_m x.2 h2
          have hsum : (x.1 0 + x.1 1) + (x.2 0 + x.2 1) = 2 := by
            have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hx'
            have h1' := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hx'
            simp at h0 h1'
            omega
          omega
        · simp [MvPolynomial.notMem_support_iff.mp h2]
      · simp [MvPolynomial.notMem_support_iff.mp h1]
    have hga0 : ga.coeff 0 ≠ 0 := fun h => hga_nm ((mem_m₀_iff ga).mpr h)
    have hgb0 : gb.coeff 0 ≠ 0 := fun h => hgb_nm ((mem_m₀_iff gb).mpr h)
    have heq0 : ga.coeff 0 * gb.coeff 0 = 0 := by rw [← hc_lhs, hpoly, hc_rhs]
    exact mul_ne_zero hga0 hgb0 heq0
  have hx_not_prime : ¬ Prime x_P := by
    intro hp
    have hdvd : x_P ∣ y_P * y_P := by
      refine ⟨v_P, ?_⟩
      have h0 : x_0 * v_0 = y_0 * y_0 := by
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mul]
        dsimp only [x_0, y_0, v_0, degZeroToAway]
        rw [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, degZeroAway_val, degZeroAway_val]
        rw [J_v0, HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
        dsimp only
        have hmul_spec :
            (algebraMap (reesAlgebra J₀) (Localization (Submonoid.powers tzJ0)) (degZeroNum xA).1 *
              IsLocalization.mk' (Localization (Submonoid.powers tzJ0))
                tzJ1 (⟨tzJ0, ⟨1, pow_one _⟩⟩ : Submonoid.powers tzJ0)) *
              algebraMap (reesAlgebra J₀) (Localization (Submonoid.powers tzJ0)) tzJ0 =
            (algebraMap (reesAlgebra J₀) (Localization (Submonoid.powers tzJ0)) (degZeroNum yA).1 *
              algebraMap (reesAlgebra J₀) (Localization (Submonoid.powers tzJ0)) (degZeroNum yA).1) *
              algebraMap (reesAlgebra J₀) (Localization (Submonoid.powers tzJ0)) tzJ0 := by
          rw [mul_assoc, IsLocalization.mk'_spec, ← map_mul, ← map_mul, ← map_mul]
          congr 1; apply Subtype.ext
          change (degZeroNum xA).1.1 * tzJ1.1 = (degZeroNum yA).1.1 * (degZeroNum yA).1.1 * tzJ0.1
          simp only [degZeroNum, tzJ1, tzJ0, sq, ← Polynomial.C_mul, Polynomial.C_mul_monomial]
          rw [mul_comm xA (yA * yA)]
        obtain ⟨u_tz, hu_tz⟩ := IsLocalization.map_units
          (Localization (Submonoid.powers tzJ0)) (⟨tzJ0, ⟨1, pow_one _⟩⟩ : Submonoid.powers tzJ0)
        rw [← hu_tz] at hmul_spec
        exact (Units.mul_inv_cancel_right _ u_tz).symm.trans
          ((congr_arg (· * (u_tz⁻¹).val) hmul_spec).trans (Units.mul_inv_cancel_right _ u_tz))
      simpa [x_P, v_P, y_P, ← map_mul] using (congr_arg (algebraMap _ AtP) h0).symm
    have hxy_dvd : x_P ∣ y_P := (hp.dvd_or_dvd hdvd).elim id id
    obtain ⟨c, hc⟩ := hxy_dvd
    obtain ⟨fc, gc, _, _, hgc_nm, hc_frac, _⟩ := J_AtP_rep AtP φ_stalk hφ_stalk c
    have hprod : algebraMap R₀ (FractionRing R₀) (X₀ * Y₀ * gc) =
        algebraMap R₀ (FractionRing R₀) (X₀ ^ 2 * fc) := by
      have h0 : J_iotaFrac (φ_stalk y_P) =
          J_iotaFrac (φ_stalk x_P) * J_iotaFrac (φ_stalk c) := by
        rw [hc, map_mul, map_mul]
      rw [hy_stalk, hx_stalk, hc_frac] at h0
      simp only [J_iotaFrac, IsLocalization.lift_eq] at h0
      have hgc0 : algebraMap R₀ (FractionRing R₀) gc ≠ 0 := fun h =>
        hgc_nm (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
      have hmul := congr_arg (· * algebraMap R₀ (FractionRing R₀) gc) h0
      simp only [map_mul, map_pow] at hmul ⊢
      calc algebraMap R₀ (FractionRing R₀) X₀ * algebraMap R₀ (FractionRing R₀) Y₀ *
            algebraMap R₀ (FractionRing R₀) gc
          = algebraMap R₀ (FractionRing R₀) X₀ ^ 2 *
              (algebraMap R₀ (FractionRing R₀) fc / algebraMap R₀ (FractionRing R₀) gc) *
              algebraMap R₀ (FractionRing R₀) gc := hmul
        _ = algebraMap R₀ (FractionRing R₀) X₀ ^ 2 * algebraMap R₀ (FractionRing R₀) fc := by
            rw [mul_assoc, div_mul_cancel₀ _ hgc0]
    have hpoly : X₀ * Y₀ * gc = X₀ ^ 2 * fc :=
      IsFractionRing.injective R₀ (FractionRing R₀) hprod
    have hc_lhs : (X₀ * Y₀ * gc).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = gc.coeff 0 := by
      have hXY : X₀ * Y₀ = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℚ) := by
        simp [X₀, Y₀, MvPolynomial.monomial_eq]
      rw [← zero_add (Finsupp.single 0 1 + Finsupp.single 1 1), mul_comm (X₀ * Y₀), hXY,
        MvPolynomial.coeff_mul_monomial]
      simp
    have hc_rhs : (X₀ ^ 2 * fc).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' : x.1 + x.2 = Finsupp.single 0 1 + Finsupp.single 1 1 :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hX2 : X₀ ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℚ) := by
        simp [X₀, sq, MvPolynomial.monomial_eq]
      rw [hX2, MvPolynomial.coeff_monomial]
      split_ifs with h1
      · exfalso
        have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hx'
        rw [← h1] at h0
        simp at h0
        omega
      · simp
    have hgc0 : gc.coeff 0 ≠ 0 := fun h => hgc_nm ((mem_m₀_iff gc).mpr h)
    have heq0 : gc.coeff 0 = 0 := by rw [← hc_lhs, hpoly, hc_rhs]
    exact hgc0 heq0
  intro _
  exact hx_not_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hx_irr)

lemma exists_non_ufm_stalk_proj_J₀ :
    ∃ P : AlgebraicGeometry.Proj (reesPiece J₀),
      ¬ UniqueFactorizationMonoid ((AlgebraicGeometry.Proj (reesPiece J₀)).presheaf.stalk P) := by
  let P_sub : ProjectiveSpectrum.basicOpen (reesPiece J₀) tzJ0 :=
    ProjIsoSpecTopComponent.FromSpec.toFun tzJ0_mem_piece Nat.one_pos J_q_spec
  let P : AlgebraicGeometry.Proj (reesPiece J₀) := P_sub.1
  refine ⟨P, ?_⟩
  have htoSpec : (ProjectiveSpectrum.Proj.toSpec (reesPiece J₀) tzJ0).base P_sub = J_q_spec := by
    rw [ProjectiveSpectrum.Proj.toSpec_base_apply_eq]
    exact ProjIsoSpecTopComponent.toSpec_fromSpec (reesPiece J₀) tzJ0_mem_piece Nat.one_pos J_q_spec
  let AtP := HomogeneousLocalization.AtPrime (reesPiece J₀) P.asHomogeneousIdeal.toIdeal
  let : Algebra (HomogeneousLocalization.Away (reesPiece J₀) tzJ0) AtP :=
    (HomogeneousLocalization.mapId (reesPiece J₀) (Submonoid.powers_le.mpr P_sub.2)).toAlgebra
  have hloc := ProjectiveSpectrum.Proj.isLocalization_atPrime (reesPiece J₀) tzJ0 P_sub
    tzJ0_mem_piece Nat.one_pos
  rw [htoSpec] at hloc
  have : IsLocalization J_q.primeCompl AtP := hloc
  let φ_stalk : AtP →+* A₀ := IsLocalization.lift (M := J_q.primeCompl) (S := AtP)
    (g := J_phi_loc) fun s => by
      have hs : J_phi_loc s.1 ∉ IsLocalRing.maximalIdeal A₀ := s.2
      exact IsLocalRing.notMem_maximalIdeal.mp hs
  have hφ_stalk : ∀ z, φ_stalk (algebraMap _ AtP z) = J_phi_loc z := fun z =>
    IsLocalization.lift_eq _ z
  intro hufm
  exact J_non_ufm_from_AtP AtP φ_stalk hφ_stalk
    ((Proj.stalkIso' (reesPiece J₀) P).toMulEquiv.uniqueFactorizationMonoid hufm)

end

end OMA.P334735

open OMA.P334735 OMA.S_mo_334735 AlgebraicGeometry CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_334735.main := by
  intro h
  let _ : Algebra ℚ A₀ := Algebra.compHom A₀ (algebraMap ℚ R₀)
  have _ : IsNoetherianRing A₀ := isNoetherian_A₀
  have _ : IsLocalRing A₀ := isLocal_A₀
  obtain ⟨e⟩ := h ℚ A₀ I₀ J₀ I₀_sq_lt_J₀ J₀_lt_I₀
  obtain ⟨P, hP⟩ := exists_non_ufm_stalk_proj_J₀
  have hufmI : UniqueFactorizationMonoid ((Proj (reesPiece I₀)).presheaf.stalk (e.inv P)) :=
    all_stalks_proj_I₀_ufm (e.inv P)
  have hufmJ : UniqueFactorizationMonoid ((Proj (reesPiece J₀)).presheaf.stalk P) :=
    (asIso (e.inv.stalkMap P)).commRingCatIsoToRingEquiv.toMulEquiv.uniqueFactorizationMonoid hufmI
  exact hP hufmJ

