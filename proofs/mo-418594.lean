import OMAStatements.S_mo_418594

/-!
# Proof of MathOverflow 418594: Degree of a rational function field over a regular-sequence subfield

Given a field `K` and a homogeneous regular sequence `f₁, ..., fₙ ∈ K[x₁, ..., xₙ]` of degrees
`d₁, ..., dₙ ≥ 1` such that `K(x₁, ..., xₙ) / K(f₁, ..., fₙ)` is algebraic:
1. Transcendence degree gives algebraic independence of `f₁, ..., fₙ` over `K`.
2. Localizing at the irrelevant maximal ideal `m = (x₁, ..., xₙ)` shows `dim (Sₘ / Iₘ) = 0`, whence
   `S / (f₁, ..., fₙ)` is finite-dimensional over `K`.
3. Graded short exact sequences on weighted quotients yield `(∏ i, (1 - t^{dᵢ})) * H_R(t) = 1`,
   `(1 - t)^n * H_S(t) = 1`, and `H_{S/I}(t) = ∏ i, (1 + t + ... + t^{dᵢ - 1})`, giving
   `dim_K (S / I) = ∏ i, dᵢ`.
4. Graded Nakayama gives surjectivity of a free `K[f₁, ..., fₙ]`-module map of rank `∏ i, dᵢ`
   onto `S` in every degree, and comparing weighted Hilbert series proves bijectivity in each
   degree, giving `[K(x₁, ..., xₙ) : K(f₁, ..., fₙ)] = ∏ i, dᵢ`.
-/

namespace OMA.P418594

open MvPolynomial Ideal RingTheory.Sequence

section AlgebraicIndep

lemma intermediate_mem_div {K : Type} [Field K] {L : Type} [Field L]
    [Algebra K L] {ι : Type} (x : ι → L)
    (y : IntermediateField.adjoin K (Set.range x)) :
    ∃ a b : Algebra.adjoin K (Set.range x), b ≠ 0 ∧ (y : L) = (a : L) / (b : L) := by
  let A₀ := Algebra.adjoin K (Set.range x)
  let F := IntermediateField.adjoin K (Set.range x)
  let F₀ : Subfield L :=
    { carrier := {z : L | ∃ a b : A₀, b ≠ 0 ∧ z = (a : L) / (b : L)}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        have hb₁' : (b₁ : L) ≠ 0 := by exact_mod_cast hb₁
        have hb₂' : (b₂ : L) ≠ 0 := by exact_mod_cast hb₂
        push_cast
        field_simp [hb₁', hb₂']
      neg_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        refine ⟨-a, b, hb, ?_⟩
        push_cast
        ring
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        push_cast
        ring
      inv_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        by_cases ha : a = 0
        · refine ⟨0, 1, one_ne_zero, ?_⟩
          simp [ha]
        · refine ⟨b, a, ha, ?_⟩
          rw [inv_div] }
  let IF₀ : IntermediateField K L :=
    { F₀ with
      algebraMap_mem' := fun c => ⟨algebraMap K A₀ c, 1, one_ne_zero, by simp⟩ }
  have hle : F ≤ IF₀ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, 1, one_ne_zero, by simp⟩
  exact hle y.2

lemma isAlgebraic_adjoin_of_intermediate {K : Type} [Field K] {L : Type} [Field L]
    [Algebra K L] {ι : Type} (x : ι → L)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range x)) L] :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) L := by
  let A₀ := Algebra.adjoin K (Set.range x)
  let F := IntermediateField.adjoin K (Set.range x)
  have hle : A₀ ≤ F.toSubalgebra :=
    Algebra.adjoin_le fun _ ⟨i, hi⟩ =>
      hi ▸ IntermediateField.subset_adjoin K (Set.range x) ⟨i, rfl⟩
  let : Algebra A₀ F := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower A₀ F L := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic A₀ F := by
    constructor
    intro y
    obtain ⟨a, b, hb, hy⟩ := intermediate_mem_div x y
    have hb' : (b : L) ≠ 0 := by exact_mod_cast hb
    let P : Polynomial A₀ := Polynomial.C b * Polynomial.X - Polynomial.C a
    refine ⟨P, ?_, ?_⟩
    · intro hP
      have hcoeff := congrArg (fun p : Polynomial A₀ => p.coeff 1) hP
      simp [P] at hcoeff
      exact hb hcoeff
    · apply Subtype.ext
      simp only [P, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ZeroMemClass.coe_zero]
      push_cast
      change (b : L) * (y : L) - (a : L) = 0
      rw [hy, mul_div_cancel₀ _ hb', sub_self]
  exact Algebra.IsAlgebraic.trans A₀ F L

lemma algebraicIndependent_of_isAlgebraic {K : Type} [Field K] (n : ℕ)
    (f : Fin n → MvPolynomial (Fin n) K)
    (halg : Algebra.IsAlgebraic
      (IntermediateField.adjoin K
        (Set.range (fun i : Fin n =>
          algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (f i))))
      (FractionRing (MvPolynomial (Fin n) K))) :
    AlgebraicIndependent K f := by
  let S := MvPolynomial (Fin n) K
  let L := FractionRing S
  let x : Fin n → L := fun i => algebraMap S L (f i)
  let A₀ := Algebra.adjoin K (Set.range x)
  let F := IntermediateField.adjoin K (Set.range x)
  have : Algebra.IsAlgebraic F L := halg
  have : Algebra.IsAlgebraic A₀ L := isAlgebraic_adjoin_of_intermediate x
  have htrdeg : Algebra.trdeg K L = (n : Cardinal) := by
    have h1 : Algebra.trdeg K S + Algebra.trdeg S L = Algebra.trdeg K L :=
      trdeg_add_eq K S (A := L)
    have : Algebra.IsAlgebraic S L :=
      IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic L L)
    have h2 : Algebra.trdeg S L = 0 :=
      trdeg_eq_zero_iff.mpr this
    rw [h2, add_zero] at h1
    rw [← h1]
    simp [S, MvPolynomial.trdeg_of_isDomain]
  have hle : Cardinal.mk (Fin n) ≤ Algebra.trdeg K L := by
    rw [htrdeg]
    simp
  have htb : IsTranscendenceBasis K x :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K x hle
  have hind : AlgebraicIndependent K x := htb.1
  rw [algebraicIndependent_iff_injective_aeval] at hind ⊢
  intro p q hpq
  apply hind
  have hmap : MvPolynomial.aeval x = (IsScalarTower.toAlgHom K S L).comp (MvPolynomial.aeval f) := by
    ext i
    simp [x]
  rw [hmap]
  change algebraMap S L (MvPolynomial.aeval f p) = algebraMap S L (MvPolynomial.aeval f q)
  rw [hpq]

end AlgebraicIndep

section FiniteQuotient

lemma isRegular_X (K : Type) [Field K] (n : ℕ) :
    IsRegular (MvPolynomial (Fin n) K)
      (List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) := by
  let S := MvPolynomial (Fin n) K
  let eval0 : S →ₐ[K] K := MvPolynomial.aeval 0
  have htop : (⊤ : Submodule S S) ≠
      Ideal.ofList (List.ofFn (MvPolynomial.X : Fin n → S)) • ⊤ := by
    intro heq
    have h1 : (1 : S) ∈ Ideal.ofList (List.ofFn (MvPolynomial.X : Fin n → S)) := by
      rw [← Ideal.mul_top (Ideal.ofList _), ← smul_eq_mul, ← heq]
      trivial
    have hev : eval0 (1 : S) = 0 := by
      have : Ideal.ofList (List.ofFn (MvPolynomial.X : Fin n → S)) ≤
          RingHom.ker eval0.toRingHom := by
        rw [Ideal.span_le]
        intro r hr
        rw [Set.mem_ofPred_eq, List.mem_ofFn] at hr
        obtain ⟨i, rfl⟩ := hr
        change eval0 (MvPolynomial.X i) = 0
        rw [MvPolynomial.aeval_X, Pi.zero_apply]
      exact this h1
    simp at hev
  refine ⟨⟨fun i hi => ?_⟩, htop⟩
  rw [List.length_ofFn] at hi
  let k : Fin n := ⟨i, hi⟩
  have hget : (List.ofFn (MvPolynomial.X : Fin n → S))[i] = MvPolynomial.X k := by simp [k]
  rw [hget]
  let kill : S →ₐ[K] S :=
    MvPolynomial.aeval fun j : Fin n => if (j : ℕ) < i then 0 else MvPolynomial.X j
  have hkill_ker : ∀ p : S,
      p ∈ (Ideal.ofList ((List.ofFn (MvPolynomial.X : Fin n → S)).take i) •
        (⊤ : Submodule S S)) ↔ kill p = 0 := by
    intro p
    rw [smul_eq_mul, Ideal.mul_top]
    constructor
    · intro hp
      have hle : Ideal.ofList ((List.ofFn (MvPolynomial.X : Fin n → S)).take i) ≤
          RingHom.ker kill.toRingHom := by
        rw [Ideal.span_le]
        intro r hr
        rw [Set.mem_ofPred_eq, List.mem_take_iff_getElem] at hr
        obtain ⟨j, hj, hjr⟩ := hr
        simp only [List.length_ofFn, lt_min_iff] at hj
        rw [List.getElem_ofFn] at hjr
        change kill r = 0
        rw [← hjr, MvPolynomial.aeval_X, if_pos hj.1]
      exact hle hp
    · intro hkp
      have hsub : ∀ q : S, q - kill q ∈
          Ideal.ofList ((List.ofFn (MvPolynomial.X : Fin n → S)).take i) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c =>
          rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, sub_self]
          exact Ideal.zero_mem _
        | add p q hp hq =>
          have : (p + q) - kill (p + q) = (p - kill p) + (q - kill q) := by
            rw [map_add]; ring
          rw [this]
          exact Ideal.add_mem _ hp hq
        | mul_X p j hp =>
          by_cases hj : (j : ℕ) < i
          · have hXj : MvPolynomial.X j ∈
                Ideal.ofList ((List.ofFn (MvPolynomial.X : Fin n → S)).take i) := by
              apply Ideal.subset_span
              rw [Set.mem_ofPred_eq]
              refine List.mem_take_iff_getElem.mpr ⟨(j : ℕ), ?_, by simp⟩
              simp only [List.length_ofFn, lt_min_iff]
              exact ⟨hj, j.2⟩
            have hkillX : kill (p * MvPolynomial.X j) = 0 := by
              rw [map_mul, MvPolynomial.aeval_X, if_pos hj, mul_zero]
            rw [hkillX, sub_zero]
            exact Ideal.mul_mem_left _ p hXj
          · have hkillX : kill (p * MvPolynomial.X j) = kill p * MvPolynomial.X j := by
              rw [map_mul, MvPolynomial.aeval_X, if_neg hj]
            rw [hkillX, ← sub_mul]
            exact Ideal.mul_mem_right _ _ hp
      have hsubp := hsub p
      rw [hkp, sub_zero] at hsubp
      exact hsubp
  intro a b hab
  obtain ⟨pa, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨pb, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Submodule.Quotient.eq]
  dsimp only at hab
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hab
  have hk0 : kill (MvPolynomial.X k * (pa - pb)) = 0 := (hkill_ker _).mp (by
    simpa [smul_eq_mul, mul_sub] using hab)
  rw [map_mul] at hk0
  have hkX : kill (MvPolynomial.X k) = MvPolynomial.X k := by
    rw [MvPolynomial.aeval_X, if_neg (lt_irrefl i)]
  rw [hkX] at hk0
  have hpa_pb : kill (pa - pb) = 0 :=
    (mul_eq_zero.mp hk0).resolve_left (MvPolynomial.X_ne_zero k)
  exact (hkill_ker _).mpr hpa_pb

lemma ideal_isHomogeneous_of_weighted {K : Type} [Field K] {n : ℕ}
    (w : Fin n → ℕ) [GradedRing (weightedHomogeneousSubmodule K w)]
    (g : Fin n → MvPolynomial (Fin n) K) (deg : Fin n → ℕ)
    (hg : ∀ i, (g i).IsWeightedHomogeneous w (deg i)) (T : Set (Fin n)) :
    (Ideal.span (g '' T)).IsHomogeneous (weightedHomogeneousSubmodule K w) := by
  let 𝒜 := weightedHomogeneousSubmodule K w
  rw [Ideal.IsHomogeneous.iff_exists]
  refine ⟨Set.range (fun j : T =>
      (⟨g j.1, deg j.1, hg j.1⟩ : Subtype (SetLike.IsHomogeneousElem 𝒜))), ?_⟩
  congr 1
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨g j, deg j, hg j⟩, ⟨⟨j, hj⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨j, hj⟩, rfl⟩, rfl⟩
    exact ⟨j, hj, rfl⟩

lemma evalZero_eq_coeff_zero {K : Type} [Field K] {n : ℕ} (p : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval (0 : Fin n → K) p = MvPolynomial.coeff 0 p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [MvPolynomial.coeff_mul]

lemma weightedHomogeneousComponent_mul_of_isWeightedHomogeneous {K : Type} [Field K] {n : ℕ}
    (w : Fin n → ℕ) {f v : MvPolynomial (Fin n) K} {δ m : ℕ}
    (hf : f.IsWeightedHomogeneous w δ) :
    weightedHomogeneousComponent w m (f * v) =
      if δ ≤ m then f * weightedHomogeneousComponent w (m - δ) v else 0 := by
  classical
  have hv_sum : v = ∑ j ∈ v.support.image (Finsupp.weight w), weightedHomogeneousComponent w j v := by
    have hsupp : Function.support (fun j => weightedHomogeneousComponent w j v) ⊆
        ↑(v.support.image (Finsupp.weight w)) := by
      intro j hj
      by_contra hnot
      exact hj (weightedHomogeneousComponent_eq_zero_of_notMem w v j (by simpa using hnot))
    conv_lhs => rw [← sum_weightedHomogeneousComponent w v]
    exact finsum_eq_sum_of_support_subset _ hsupp
  conv_lhs => rw [hv_sum, Finset.mul_sum, map_sum]
  have hterm : ∀ j : ℕ,
      weightedHomogeneousComponent w m (f * weightedHomogeneousComponent w j v) =
        if δ + j = m then f * weightedHomogeneousComponent w j v else 0 := by
    intro j
    have hmul : (f * weightedHomogeneousComponent w j v).IsWeightedHomogeneous w (δ + j) :=
      hf.mul (weightedHomogeneousComponent_isWeightedHomogeneous j v)
    split_ifs with h
    · subst h
      exact hmul.weightedHomogeneousComponent_same
    · exact hmul.weightedHomogeneousComponent_ne m (Ne.symm h)
  simp_rw [hterm]
  split_ifs with hδm
  · have hsum_ne : ∀ j ∈ v.support.image (Finsupp.weight w),
        (if δ + j = m then f * weightedHomogeneousComponent w j v else 0) =
          if j = m - δ then f * weightedHomogeneousComponent w j v else 0 := by
      intro j _
      have hiff : δ + j = m ↔ j = m - δ := by omega
      simp [hiff]
    rw [Finset.sum_congr rfl hsum_ne, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [weightedHomogeneousComponent_eq_zero_of_notMem w v (m - δ) hmem, mul_zero]
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hne : δ + j ≠ m := by omega
    simp [hne]

lemma weightedHomogeneousComponent_one {K : Type} [Field K] {n : ℕ} (m : ℕ)
    (p : MvPolynomial (Fin n) K) :
    weightedHomogeneousComponent (1 : Fin n → ℕ) m p = homogeneousComponent m p := rfl

lemma finite_quotient_bound {K : Type} [Field K] (n : ℕ)
    (f : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ)
    (hf_hom : ∀ i, (f i).IsHomogeneous (d i))
    (hd_pos : ∀ i, 0 < d i)
    (hreg : IsRegular (MvPolynomial (Fin n) K) (List.ofFn f)) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      homogeneousSubmodule (Fin n) K m ≤ (Ideal.span (Set.range f)).restrictScalars K := by
  let S := MvPolynomial (Fin n) K
  let I : Ideal S := Ideal.span (Set.range f)
  let eval0 : S →ₐ[K] K := MvPolynomial.aeval 0
  let m : Ideal S := RingHom.ker eval0.toRingHom
  have hm_surj : Function.Surjective eval0.toRingHom := fun c => ⟨MvPolynomial.C c, by
    change (MvPolynomial.aeval 0) (MvPolynomial.C c) = c
    simp⟩
  have hm_max : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hm_surj
  have hm_prime : m.IsPrime := hm_max.isPrime
  have hf_mem : ∀ i : Fin n, f i ∈ m := by
    intro i
    change eval0 (f i) = 0
    rw [evalZero_eq_coeff_zero]
    exact (hf_hom i).coeff_eq_zero (by simp [(hd_pos i).ne])
  let Rₘ := Localization.AtPrime m
  have : IsLocalRing Rₘ := Localization.AtPrime.isLocalRing m
  have : IsNoetherianRing Rₘ := IsLocalization.isNoetherianRing m.primeCompl Rₘ inferInstance
  have hreg_m : IsRegular Rₘ ((List.ofFn f).map (algebraMap S Rₘ)) := by
    apply IsWeaklyRegular.isRegular_of_isLocalization_of_mem Rₘ m hreg.toIsWeaklyRegular
    intro r hr
    rw [List.mem_ofFn] at hr
    obtain ⟨i, rfl⟩ := hr
    exact hf_mem i
  have hlen : ((List.ofFn f).map (algebraMap S Rₘ)).length = n := by simp
  have hdim_eq :
      ringKrullDim (Rₘ ⧸ Ideal.ofList ((List.ofFn f).map (algebraMap S Rₘ))) + n =
        ringKrullDim Rₘ := by
    have := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular
      ((List.ofFn f).map (algebraMap S Rₘ)) hreg_m
    rwa [hlen] at this
  have hdim_Rm_le : ringKrullDim Rₘ ≤ (n : WithBot ℕ∞) := by
    have hle_S : ringKrullDim Rₘ ≤ ringKrullDim S := by
      let iso := IsLocalization.AtPrime.orderIsoOfPrime Rₘ m
      let emb : PrimeSpectrum Rₘ → PrimeSpectrum S := fun p =>
        ⟨(iso ⟨p.asIdeal, p.isPrime⟩ : Ideal S), (iso ⟨p.asIdeal, p.isPrime⟩).2.1⟩
      refine Order.krullDim_le_of_strictMono emb fun a b hab => ?_
      change (iso ⟨a.asIdeal, a.isPrime⟩ : Ideal S) < (iso ⟨b.asIdeal, b.isPrime⟩ : Ideal S)
      exact iso.lt_iff_lt.mpr hab
    have hdim_S : ringKrullDim S = (n : WithBot ℕ∞) := by
      simp [S, MvPolynomial.ringKrullDim_of_isNoetherianRing]
    exact hle_S.trans_eq hdim_S
  let Iₘ : Ideal Rₘ := Ideal.ofList ((List.ofFn f).map (algebraMap S Rₘ))
  have : Nontrivial (Rₘ ⧸ Iₘ) := by
    rw [Ideal.Quotient.nontrivial_iff]
    intro htop
    exact hreg_m.top_ne_smul (by rw [show Ideal.ofList ((List.ofFn f).map (algebraMap S Rₘ)) = Iₘ from rfl, htop]; simp)
  have hlocal : IsLocalRing (Rₘ ⧸ Iₘ) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk Iₘ) Ideal.Quotient.mk_surjective
  have hdim_quot : ringKrullDim (Rₘ ⧸ Iₘ) = 0 := by
    have hnonneg : (0 : WithBot ℕ∞) ≤ ringKrullDim (Rₘ ⧸ Iₘ) := ringKrullDim_nonneg_of_nontrivial
    have hle_n : ringKrullDim (Rₘ ⧸ Iₘ) + (n : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) :=
      hdim_eq.le.trans hdim_Rm_le
    rcases hx : ringKrullDim (Rₘ ⧸ Iₘ) with _ | v
    · rw [hx] at hnonneg
      exact absurd (le_bot_iff.mp hnonneg) WithBot.coe_ne_bot
    · rw [hx] at hle_n
      change ((v : ℕ∞) : WithBot ℕ∞) + ((n : ℕ∞) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) at hle_n
      rw [← WithBot.coe_add, WithBot.coe_le_coe] at hle_n
      cases v with
      | top =>
        rw [top_add, top_le_iff] at hle_n
        exact absurd hle_n (WithTop.natCast_ne_top n)
      | coe k =>
        norm_cast at hle_n
        have hk0 : k = 0 := by omega
        rw [hk0]
        rfl
  have hle_zero : Ring.KrullDimLE 0 (Rₘ ⧸ Iₘ) :=
    (ringKrullDimZero_iff_ringKrullDim_eq_zero).mpr hdim_quot
  have hnil : ∀ x : Rₘ ⧸ Iₘ, IsNilpotent x ↔ ¬ IsUnit x := by
    have htfae : (Ring.KrullDimLE 0 (Rₘ ⧸ Iₘ) ∧ IsLocalRing (Rₘ ⧸ Iₘ)) ↔
        (∀ x : Rₘ ⧸ Iₘ, IsNilpotent x ↔ ¬ IsUnit x) :=
      (Ring.krullDimLE_zero_and_isLocalRing_tfae (Rₘ ⧸ Iₘ)).out 0 2
    exact htfae.mp ⟨hle_zero, hlocal⟩
  have hIₘ_eq : Iₘ = I.map (algebraMap S Rₘ) := by
    have hspan_eq : Iₘ = Ideal.span ((algebraMap S Rₘ) '' Set.range f) := by
      dsimp only [Iₘ]
      rw [show Ideal.ofList ((List.ofFn f).map (algebraMap S Rₘ)) =
        Ideal.span {x | x ∈ (List.ofFn f).map (algebraMap S Rₘ)} from rfl]
      congr 1
      ext z
      simp [List.mem_ofFn]
    rw [hspan_eq, Ideal.map_span]
  let := MvPolynomial.weightedGradedAlgebra K (1 : Fin n → ℕ)
  have hhom_I : I.IsHomogeneous (weightedHomogeneousSubmodule K (1 : Fin n → ℕ)) := by
    have h := ideal_isHomogeneous_of_weighted (1 : Fin n → ℕ) f d hf_hom Set.univ
    simpa [I] using h
  have hX_pow_mem : ∀ j : Fin n, ∃ k : ℕ, (MvPolynomial.X j : S) ^ k ∈ I := by
    intro j
    have hXj_mem : MvPolynomial.X j ∈ m := by
      change (MvPolynomial.aeval (0 : Fin n → K)) (MvPolynomial.X j) = 0
      simp
    have hXj_loc : algebraMap S Rₘ (MvPolynomial.X j) ∈ IsLocalRing.maximalIdeal Rₘ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff Rₘ m _).mpr hXj_mem
    have hXj_nonunit : ¬ IsUnit (Ideal.Quotient.mk Iₘ (algebraMap S Rₘ (MvPolynomial.X j))) := by
      intro hu
      have : IsLocalHom (Ideal.Quotient.mk Iₘ) :=
        IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
      have hunit_loc : IsUnit (algebraMap S Rₘ (MvPolynomial.X j)) :=
        (isUnit_map_iff (Ideal.Quotient.mk Iₘ) _).mp hu
      exact (IsLocalRing.maximalIdeal.isMaximal Rₘ).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hXj_loc hunit_loc)
    obtain ⟨k, hk⟩ := (hnil _).mpr hXj_nonunit
    have hmem_Iₘ : algebraMap S Rₘ ((MvPolynomial.X j : S) ^ k) ∈ I.map (algebraMap S Rₘ) := by
      rw [← hIₘ_eq, map_pow]
      exact (Ideal.Quotient.eq_zero_iff_mem).mp hk
    obtain ⟨ts, hts_notMem, hts_mem⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl Rₘ I
        ((MvPolynomial.X j : S) ^ k)).mp hmem_Iₘ
    have hprod_mem : ((MvPolynomial.X j : S) ^ k) * ts ∈ I := by
      rwa [mul_comm]
    have hc0 : MvPolynomial.coeff 0 ts ≠ 0 := by
      intro h0
      apply hts_notMem
      change eval0 ts = 0
      rw [evalZero_eq_coeff_zero, h0]
    have hcomp := weightedHomogeneousComponent_mem_of_mem K (1 : Fin n → ℕ) hhom_I hprod_mem k
    have hcomp_eq : weightedHomogeneousComponent (1 : Fin n → ℕ) k (((MvPolynomial.X j : S) ^ k) * ts) =
        MvPolynomial.coeff 0 ts • (MvPolynomial.X j : S) ^ k := by
      have hXk : ((MvPolynomial.X j : S) ^ k).IsHomogeneous k :=
        MvPolynomial.isHomogeneous_X_pow j k
      rw [weightedHomogeneousComponent_mul_of_isWeightedHomogeneous (1 : Fin n → ℕ) hXk,
        if_pos le_rfl, Nat.sub_self, weightedHomogeneousComponent_one,
        homogeneousComponent_zero, MvPolynomial.C_eq_smul_one, mul_smul_comm, mul_one]
    rw [hcomp_eq] at hcomp
    refine ⟨k, ?_⟩
    have hmem_k := I.mul_mem_left (MvPolynomial.C (MvPolynomial.coeff (0 : Fin n →₀ ℕ) ts)⁻¹) hcomp
    rw [← MvPolynomial.smul_eq_C_mul, smul_smul, inv_mul_cancel₀ hc0, one_smul] at hmem_k
    exact hmem_k
  choose k_fn hk_fn using hX_pow_mem
  refine ⟨(∑ j : Fin n, k_fn j) + 1, fun m_deg hm_deg g hg => ?_⟩
  rw [MvPolynomial.as_sum g]
  refine I.sum_mem fun e he => ?_
  have he_deg : e.degree = m_deg := by
    rw [Finsupp.degree_eq_weight_one]
    exact ((mem_homogeneousSubmodule m_deg g).mp hg) (MvPolynomial.mem_support_iff.mp he)
  have hex : ∃ j : Fin n, k_fn j ≤ e j := by
    by_contra hnone
    push Not at hnone
    have hlt : e.degree < (∑ j : Fin n, k_fn j) + 1 := by
      have hsum_le : e.degree ≤ ∑ j : Fin n, e j := by
        rw [Finsupp.degree]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hlt' : ∑ j : Fin n, e j < (∑ j : Fin n, k_fn j) + 1 := by
        calc
          ∑ j : Fin n, e j ≤ ∑ j : Fin n, k_fn j :=
            Finset.sum_le_sum fun j _ => (hnone j).le
          _ < (∑ j : Fin n, k_fn j) + 1 := Nat.lt_succ_self _
      exact hsum_le.trans_lt hlt'
    omega
  obtain ⟨j, hj⟩ := hex
  have hdvd : (MvPolynomial.X j : S) ^ k_fn j ∣ MvPolynomial.monomial e (MvPolynomial.coeff e g) := by
    refine ⟨MvPolynomial.monomial (e - Finsupp.single j (k_fn j)) (MvPolynomial.coeff e g), ?_⟩
    have hXk : (MvPolynomial.X j : S) ^ k_fn j = MvPolynomial.monomial (Finsupp.single j (k_fn j)) 1 := by
      simp [MvPolynomial.monomial_eq]
    rw [hXk, MvPolynomial.monomial_mul, one_mul, add_comm,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hj)]
  rcases hdvd with ⟨q, hq⟩
  rw [hq]
  exact I.mul_mem_right q (hk_fn j)

end FiniteQuotient

section GradedHilbert

noncomputable abbrev gradedPiece {K : Type} [Field K] {n : ℕ}
    (w : Fin n → ℕ) (g : Fin n → MvPolynomial (Fin n) K) (k m : ℕ) : Type :=
  (weightedHomogeneousSubmodule K w m) ⧸
    (((Ideal.span (g '' {j : Fin n | (j : ℕ) < k})).restrictScalars K ⊓
      weightedHomogeneousSubmodule K w m).comap
        (weightedHomogeneousSubmodule K w m).subtype)

lemma gradedPiece_finite {K : Type} [Field K] {n : ℕ}
    (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (g : Fin n → MvPolynomial (Fin n) K) (k m : ℕ) :
    Module.Finite K (gradedPiece w g k m) := by
  have : Module.Finite K (weightedHomogeneousSubmodule K w m) :=
    Module.Finite.iff_fg.mpr (weightedHomogeneousSubmodule_fg K w (fun i => (hw i).ne') m)
  exact Module.Finite.quotient K _

noncomputable def hilbSeries {K : Type} [Field K] {n : ℕ}
    (w : Fin n → ℕ) (g : Fin n → MvPolynomial (Fin n) K) (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => (Module.finrank K (gradedPiece w g k m) : ℚ)

lemma hilbSeries_step {K : Type} [Field K] {n : ℕ}
    (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (g : Fin n → MvPolynomial (Fin n) K) (deg : Fin n → ℕ)
    (hg_hom : ∀ i, (g i).IsWeightedHomogeneous w (deg i))
    (hreg : IsRegular (MvPolynomial (Fin n) K) (List.ofFn g))
    (k : ℕ) (hk : k < n) :
    (1 - PowerSeries.X ^ deg ⟨k, hk⟩) * hilbSeries w g k = hilbSeries w g (k + 1) := by
  let S := MvPolynomial (Fin n) K
  let k' : Fin n := ⟨k, hk⟩
  let δ := deg k'
  let fk := g k'
  let Ik : Ideal S := Ideal.span (g '' {j : Fin n | (j : ℕ) < k})
  let Ik1 : Ideal S := Ideal.span (g '' {j : Fin n | (j : ℕ) < k + 1})
  let := MvPolynomial.weightedGradedAlgebra K w
  have hIk_hom : Ik.IsHomogeneous (weightedHomogeneousSubmodule K w) :=
    ideal_isHomogeneous_of_weighted w g deg hg_hom {j : Fin n | (j : ℕ) < k}
  have hIk1_eq : Ik1 = Ik ⊔ Ideal.span {fk} := by
    have hset : g '' {j : Fin n | (j : ℕ) < k + 1} =
        insert fk (g '' {j : Fin n | (j : ℕ) < k}) := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, fk, k']
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | hj'
        · exact Or.inr ⟨j, hj', rfl⟩
        · exact Or.inl (by rw [show j = ⟨k, hk⟩ from Fin.ext hj'])
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
        · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    rw [show Ik1 = Ideal.span (g '' {j : Fin n | (j : ℕ) < k + 1}) from rfl, hset,
      ← Set.singleton_union, Ideal.span_union, sup_comm]
  have hIk_ofList : Ik = Ideal.ofList ((List.ofFn g).take k) := by
    dsimp only [Ik]
    rw [show Ideal.ofList ((List.ofFn g).take k) =
      Ideal.span {x | x ∈ (List.ofFn g).take k} from rfl]
    congr 1
    ext x
    rw [Set.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine List.mem_take_iff_getElem.mpr ⟨j.1, ?_, by simp⟩
      simp only [List.length_ofFn, lt_min_iff]
      exact ⟨hj, j.2⟩
    · intro hx
      obtain ⟨i, hi, hix⟩ := List.mem_take_iff_getElem.mp hx
      have hik : i < k := by
        simp only [List.length_ofFn] at hi
        omega
      refine ⟨⟨i, hik.trans hk⟩, hik, ?_⟩
      simpa using hix
  have hfk_reg : IsSMulRegular (S ⧸ Ik) fk := by
    have hlen : k < (List.ofFn g).length := by simp [hk]
    have hr := hreg.regular_mod_prev k hlen
    have hget : (List.ofFn g)[k] = fk := by simp [fk, k']
    rw [hget] at hr
    have hsub_eq : (Ideal.ofList ((List.ofFn g).take k) • (⊤ : Submodule S S)) = Ik := by
      rw [smul_eq_mul, Ideal.mul_top, hIk_ofList]
    exact (Submodule.quotEquivOfEq _ _ hsub_eq).isSMulRegular_congr fk |>.mp hr
  have hfin_eq : ∀ m : ℕ,
      (if δ ≤ m then (Module.finrank K (gradedPiece w g k m) : ℚ) -
          (Module.finrank K (gradedPiece w g k (m - δ)) : ℚ)
        else (Module.finrank K (gradedPiece w g k m) : ℚ)) =
      (Module.finrank K (gradedPiece w g (k + 1) m) : ℚ) := by
    intro m
    let 𝒜 := weightedHomogeneousSubmodule K w
    let sub_k := (Ik.restrictScalars K ⊓ 𝒜 m).comap (𝒜 m).subtype
    let sub_k1 := (Ik1.restrictScalars K ⊓ 𝒜 m).comap (𝒜 m).subtype
    have hle_sub : sub_k ≤ sub_k1 := by
      intro x hx
      simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
        Submodule.restrictScalars_mem, sub_k, sub_k1] at hx ⊢
      refine ⟨?_, hx.2⟩
      rw [hIk1_eq]
      exact Ideal.mem_sup_left hx.1
    let proj : gradedPiece w g k m →ₗ[K] gradedPiece w g (k + 1) m :=
      Submodule.mapQ sub_k sub_k1 LinearMap.id hle_sub
    have hproj_surj : Function.Surjective proj := by
      intro y
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact ⟨Submodule.Quotient.mk x, by dsimp only [proj]; rw [Submodule.mapQ_apply]; rfl⟩
    have hker_proj : LinearMap.ker proj = Submodule.map (Submodule.mkQ sub_k) sub_k1 := by
      rw [Submodule.ker_mapQ]
      simp
    by_cases hδm : δ ≤ m
    · rw [if_pos hδm]
      let mul_sub : 𝒜 (m - δ) →ₗ[K] 𝒜 m :=
        { toFun := fun x => ⟨fk * x.1, by
            have hm_eq : δ + (m - δ) = m := Nat.add_sub_cancel' hδm
            intro d' hd'
            rw [← hm_eq]
            exact ((hg_hom k').mul x.2) hd'⟩
          map_add' := fun x y => by ext; simp [mul_add]
          map_smul' := fun c x => by ext; simp }
      let mulMap : gradedPiece w g k (m - δ) →ₗ[K] gradedPiece w g k m :=
        Submodule.mapQ ((Ik.restrictScalars K ⊓ 𝒜 (m - δ)).comap (𝒜 (m - δ)).subtype) sub_k
          mul_sub (by
            intro x hx
            simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
              Submodule.restrictScalars_mem, sub_k] at hx ⊢
            exact ⟨Ik.mul_mem_left fk hx.1, (mul_sub x).2⟩)
      have hmul_inj : Function.Injective mulMap := by
        rw [injective_iff_map_eq_zero]
        intro a ha
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        dsimp only [mulMap] at ha
        rw [Submodule.mapQ_apply] at ha
        rw [Submodule.Quotient.mk_eq_zero] at ha ⊢
        simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
          Submodule.restrictScalars_mem, sub_k] at ha ⊢
        have hx_Ik : x.1 ∈ Ik := by
          have hq : fk • Submodule.Quotient.mk (p := (Ik : Submodule S S)) x.1 = 0 := by
            rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
            exact ha.1
          exact (Submodule.Quotient.mk_eq_zero _).mp (hfk_reg (hq.trans (smul_zero fk).symm))
        exact ⟨hx_Ik, x.2⟩
      have hrange_eq_ker : LinearMap.range mulMap = LinearMap.ker proj := by
        rw [hker_proj]
        apply le_antisymm
        · rintro _ ⟨a, rfl⟩
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
          refine ⟨mul_sub x, ?_, ?_⟩
          · change mul_sub x ∈ sub_k1
            dsimp only [sub_k1]
            rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
              Submodule.restrictScalars_mem]
            refine ⟨?_, (mul_sub x).2⟩
            rw [hIk1_eq]
            exact Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨x.1, rfl⟩)
          · dsimp only [mulMap]
            rw [Submodule.mapQ_apply, Submodule.mkQ_apply]
        · rintro _ ⟨x, hx, rfl⟩
          change x ∈ sub_k1 at hx
          dsimp only [sub_k1] at hx
          rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
            Submodule.restrictScalars_mem] at hx
          rw [hIk1_eq, Submodule.mem_sup] at hx
          obtain ⟨u, hu, z, hz, huz⟩ := hx.1
          obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hz
          have hx_comp : x.1 = weightedHomogeneousComponent w m u +
              fk * weightedHomogeneousComponent w (m - δ) v := by
            have hx_same : weightedHomogeneousComponent w m x.1 = x.1 :=
              (mem_weightedHomogeneousSubmodule K w m x.1 |>.mp x.2).weightedHomogeneousComponent_same
            rw [← hx_same, ← huz, map_add,
              weightedHomogeneousComponent_mul_of_isWeightedHomogeneous w (hg_hom k'),
              if_pos hδm]
          let v' : 𝒜 (m - δ) :=
            ⟨weightedHomogeneousComponent w (m - δ) v,
              weightedHomogeneousComponent_mem w v (m - δ)⟩
          refine ⟨Submodule.Quotient.mk v', ?_⟩
          dsimp only [mulMap]
          rw [Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
          dsimp only [sub_k]
          rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
            Submodule.restrictScalars_mem]
          simp only [AddSubgroupClass.coe_sub]
          refine ⟨?_, (sub_mem (mul_sub v').2 x.2)⟩
          have hdiff : (mul_sub v').1 - x.1 = -weightedHomogeneousComponent w m u := by
            change fk * weightedHomogeneousComponent w (m - δ) v - x.1 =
              -weightedHomogeneousComponent w m u
            rw [hx_comp]
            ring
          rw [hdiff]
          exact Ik.neg_mem (weightedHomogeneousComponent_mem_of_mem K w hIk_hom hu m)
      have := gradedPiece_finite w hw g k m
      have := gradedPiece_finite w hw g k (m - δ)
      have := gradedPiece_finite w hw g (k + 1) m
      have hdim_sum := LinearMap.finrank_range_add_finrank_ker proj
      rw [LinearMap.range_eq_top.mpr hproj_surj, finrank_top, ← hrange_eq_ker,
        mulMap.finrank_range_of_inj hmul_inj] at hdim_sum
      have hsub_nat : Module.finrank K (gradedPiece w g (k + 1) m) =
          Module.finrank K (gradedPiece w g k m) -
            Module.finrank K (gradedPiece w g k (m - δ)) := by omega
      have hle_fin : Module.finrank K (gradedPiece w g k (m - δ)) ≤
          Module.finrank K (gradedPiece w g k m) := by omega
      rw [hsub_nat, Nat.cast_sub hle_fin]
    · rw [if_neg hδm]
      have hker_bot : LinearMap.ker proj = ⊥ := by
        rw [hker_proj, Submodule.eq_bot_iff]
        rintro _ ⟨x, hx, rfl⟩
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        change x ∈ sub_k1 at hx
        dsimp only [sub_k1, sub_k] at hx ⊢
        rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
          Submodule.restrictScalars_mem] at hx ⊢
        rw [hIk1_eq, Submodule.mem_sup] at hx
        obtain ⟨u, hu, z, hz, huz⟩ := hx.1
        obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hz
        have hx_same : weightedHomogeneousComponent w m x.1 = x.1 :=
          (mem_weightedHomogeneousSubmodule K w m x.1 |>.mp x.2).weightedHomogeneousComponent_same
        rw [← hx_same, ← huz, map_add,
          weightedHomogeneousComponent_mul_of_isWeightedHomogeneous w (hg_hom k'),
          if_neg hδm, add_zero]
        exact ⟨weightedHomogeneousComponent_mem_of_mem K w hIk_hom hu m,
          weightedHomogeneousComponent_mem w u m⟩
      let e := LinearEquiv.ofBijective proj ⟨LinearMap.ker_eq_bot.mp hker_bot, hproj_surj⟩
      rw [e.finrank_eq]
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  by_cases hδm : δ ≤ m
  · have h1 := hfin_eq m
    rw [if_pos hδm] at h1
    simpa [hilbSeries, PowerSeries.coeff_mk, δ, k', if_pos hδm] using h1
  · have h1 := hfin_eq m
    rw [if_neg hδm] at h1
    simpa [hilbSeries, PowerSeries.coeff_mk, δ, k', if_neg hδm] using h1

lemma hilbSeries_prod {K : Type} [Field K] {n : ℕ}
    (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (g : Fin n → MvPolynomial (Fin n) K) (deg : Fin n → ℕ)
    (hg_hom : ∀ i, (g i).IsWeightedHomogeneous w (deg i))
    (hreg : IsRegular (MvPolynomial (Fin n) K) (List.ofFn g)) :
    (∏ j : Fin n, (1 - PowerSeries.X ^ deg j)) * hilbSeries w g 0 = hilbSeries w g n := by
  have hrec : ∀ k : ℕ, k ≤ n →
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < k), (1 - PowerSeries.X ^ deg j)) *
        hilbSeries w g 0 = hilbSeries w g k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < n := hk
      have hset : Finset.univ.filter (fun j : Fin n => (j : ℕ) < k + 1) =
          insert ⟨k, hk'⟩ (Finset.univ.filter (fun j : Fin n => (j : ℕ) < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨k, hk'⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => (j : ℕ) < k) := by
        simp
      rw [hset, Finset.prod_insert hnot, mul_assoc, ih hk'.le,
        hilbSeries_step w hw g deg hg_hom hreg k hk']
  have hfin := hrec n le_rfl
  have huniv : Finset.univ.filter (fun j : Fin n => (j : ℕ) < n) = Finset.univ := by
    ext j; simp
  rwa [huniv] at hfin

lemma hilbSeries_X_end {K : Type} [Field K] (n : ℕ) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) :
    hilbSeries w (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) n = 1 := by
  let S := MvPolynomial (Fin n) K
  let I_n : Ideal S := Ideal.span (MvPolynomial.X '' {j : Fin n | (j : ℕ) < n})
  have hI_eq : I_n = Ideal.span (Set.range (MvPolynomial.X : Fin n → S)) := by
    change Ideal.span (MvPolynomial.X '' {j : Fin n | (j : ℕ) < n}) =
      Ideal.span (Set.range (MvPolynomial.X : Fin n → S))
    congr 1
    ext x
    simp
  ext m
  simp only [hilbSeries, PowerSeries.coeff_mk]
  cases m with
  | zero =>
    rw [PowerSeries.coeff_one, if_pos rfl]
    have hbot : (I_n.restrictScalars K ⊓ weightedHomogeneousSubmodule K w 0).comap
        (weightedHomogeneousSubmodule K w 0).subtype = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
        Submodule.restrictScalars_mem, Submodule.mem_bot] at hx ⊢
      have hx_mem : x.1 ∈ I_n := hx.1
      have hev : MvPolynomial.aeval (0 : Fin n → K) x.1 = 0 := by
        have hle : I_n ≤ RingHom.ker (MvPolynomial.aeval (0 : Fin n → K)).toRingHom := by
          rw [hI_eq, Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          simp
        exact hle hx_mem
      rw [evalZero_eq_coeff_zero] at hev
      have hx0 : x.1 = MvPolynomial.C (MvPolynomial.coeff 0 x.1) := by
        ext e
        rw [MvPolynomial.coeff_C]
        split_ifs with he
        · subst he; rfl
        · exact (mem_weightedHomogeneousSubmodule K w 0 x.1 |>.mp x.2).coeff_eq_zero e (by
            intro hwt
            apply he
            ext i
            by_contra hi0
            have hne0 : e i ≠ 0 := fun h => hi0 h.symm
            have hpos : 0 < Finsupp.weight w e := by
              have h1 : 0 < e i * w i := Nat.mul_pos (Nat.pos_of_ne_zero hne0) (hw i)
              have h2 : e i * w i ≤ Finsupp.weight w e := by
                simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
                exact Finset.single_le_sum (fun x _ => Nat.zero_le (e x * w x))
                  (Finsupp.mem_support_iff.mpr hne0)
              omega
            omega)
      ext
      rw [hx0, hev, map_zero]
      rfl
    let e0 : gradedPiece w (MvPolynomial.X : Fin n → S) n 0 ≃ₗ[K] K :=
      (Submodule.quotEquivOfEqBot _ hbot).trans
        { toFun := fun x => MvPolynomial.coeff 0 x.1
          invFun := fun c => ⟨MvPolynomial.C c, by
            rw [mem_weightedHomogeneousSubmodule]
            exact isWeightedHomogeneous_C w c⟩
          map_add' := fun x y => by simp
          map_smul' := fun r x => by simp [smul_eq_mul]
          left_inv := fun x => by
            ext e
            simp only [MvPolynomial.coeff_C]
            split_ifs with he
            · subst he; rfl
            · symm
              exact (mem_weightedHomogeneousSubmodule K w 0 x.1 |>.mp x.2).coeff_eq_zero e (by
                intro hwt
                apply he
                ext i
                by_contra hi0
                have hne0 : e i ≠ 0 := fun h => hi0 h.symm
                have hpos : 0 < Finsupp.weight w e := by
                  have h1 : 0 < e i * w i := Nat.mul_pos (Nat.pos_of_ne_zero hne0) (hw i)
                  have h2 : e i * w i ≤ Finsupp.weight w e := by
                    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
                    exact Finset.single_le_sum (fun x _ => Nat.zero_le (e x * w x))
                      (Finsupp.mem_support_iff.mpr hne0)
                  omega
                omega)
          right_inv := fun c => by simp }
    rw [e0.finrank_eq, Module.finrank_self]
    norm_num
  | succ m =>
    rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m)]
    have hsub : Subsingleton (gradedPiece w (MvPolynomial.X : Fin n → S) n (m + 1)) := by
      unfold gradedPiece
      rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
      intro x _
      simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
        Submodule.restrictScalars_mem]
      refine ⟨?_, x.2⟩
      rw [← show I_n = Ideal.span (MvPolynomial.X '' {j : Fin n | (j : ℕ) < n}) from rfl,
        hI_eq, MvPolynomial.as_sum x.1]
      refine Ideal.sum_mem _ fun e he => ?_
      have hwt : Finsupp.weight w e = m + 1 :=
        (mem_weightedHomogeneousSubmodule K w (m + 1) x.1 |>.mp x.2)
          (MvPolynomial.mem_support_iff.mp he)
      have hex : ∃ i : Fin n, 0 < e i := by
        by_contra hnone
        push Not at hnone
        have he0 : e = 0 := Finsupp.ext fun i => Nat.eq_zero_of_le_zero (hnone i)
        rw [he0, map_zero] at hwt
        omega
      obtain ⟨i, hi⟩ := hex
      have hsplit : MvPolynomial.monomial e (MvPolynomial.coeff e x.1) =
          MvPolynomial.monomial (e - Finsupp.single i 1) (MvPolynomial.coeff e x.1) *
            MvPolynomial.X i := by
        rw [show (MvPolynomial.X i : S) = MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl,
          MvPolynomial.monomial_mul, mul_one,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)]
      rw [hsplit]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    rw [Module.finrank_zero_of_subsingleton]
    simp

lemma hilbSeries_eq_hilbSeries_X_zero {K : Type} [Field K] {n : ℕ}
    (w : Fin n → ℕ) (g : Fin n → MvPolynomial (Fin n) K) :
    hilbSeries w g 0 = hilbSeries w (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) 0 := by
  have hg0 : g '' {j : Fin n | (j : ℕ) < 0} =
      (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) '' {j : Fin n | (j : ℕ) < 0} := by
    simp
  ext m
  simp only [hilbSeries, PowerSeries.coeff_mk]
  congr 1
  unfold gradedPiece
  have hsub_eq :
      ((Ideal.span (g '' {j : Fin n | (j : ℕ) < 0})).restrictScalars K ⊓
        weightedHomogeneousSubmodule K w m).comap (weightedHomogeneousSubmodule K w m).subtype =
      ((Ideal.span ((MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) ''
        {j : Fin n | (j : ℕ) < 0})).restrictScalars K ⊓
        weightedHomogeneousSubmodule K w m).comap (weightedHomogeneousSubmodule K w m).subtype := by
    rw [hg0]
  exact (Submodule.quotEquivOfEq _ _ hsub_eq).finrank_eq

lemma hilbSeries_f_eq_geom {K : Type} [Field K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ)
    (hf_hom : ∀ i, (f i).IsHomogeneous (d i))
    (hreg : IsRegular (MvPolynomial (Fin n) K) (List.ofFn f)) :
    hilbSeries (1 : Fin n → ℕ) f n =
      ∏ j : Fin n, ∑ t ∈ Finset.range (d j), (PowerSeries.X : PowerSeries ℚ) ^ t := by
  have hX := hilbSeries_prod (1 : Fin n → ℕ) (fun _ => zero_lt_one)
    MvPolynomial.X (fun _ => 1) (fun i => MvPolynomial.isHomogeneous_X K i) (isRegular_X K n)
  rw [hilbSeries_X_end n (1 : Fin n → ℕ) (fun _ => zero_lt_one)] at hX
  have hf := hilbSeries_prod (1 : Fin n → ℕ) (fun _ => zero_lt_one) f d hf_hom hreg
  have h1 : (∏ _j : Fin n, (1 - (PowerSeries.X : PowerSeries ℚ) ^ 1)) *
      hilbSeries (1 : Fin n → ℕ) f 0 = 1 := by
    rwa [hilbSeries_eq_hilbSeries_X_zero (1 : Fin n → ℕ) f]
  have hprod_eq : (1 - (PowerSeries.X : PowerSeries ℚ)) ^ n * hilbSeries (1 : Fin n → ℕ) f n =
      (1 - (PowerSeries.X : PowerSeries ℚ)) ^ n *
        ∏ j : Fin n, ∑ t ∈ Finset.range (d j), (PowerSeries.X : PowerSeries ℚ) ^ t := by
    have hpow_n : (1 - (PowerSeries.X : PowerSeries ℚ)) ^ n =
        ∏ _j : Fin n, (1 - (PowerSeries.X : PowerSeries ℚ) ^ 1) := by
      simp [Finset.prod_const, Finset.card_univ]
    calc
      (1 - (PowerSeries.X : PowerSeries ℚ)) ^ n * hilbSeries (1 : Fin n → ℕ) f n
        = (∏ j : Fin n, (1 - (PowerSeries.X : PowerSeries ℚ) ^ d j)) *
            ((1 - (PowerSeries.X : PowerSeries ℚ)) ^ n * hilbSeries (1 : Fin n → ℕ) f 0) := by
          rw [← hf]; ring
      _ = ∏ j : Fin n, (1 - (PowerSeries.X : PowerSeries ℚ) ^ d j) := by
          rw [hpow_n, h1, mul_one]
      _ = ∏ j : Fin n, ((1 - (PowerSeries.X : PowerSeries ℚ)) *
            ∑ t ∈ Finset.range (d j), (PowerSeries.X : PowerSeries ℚ) ^ t) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← geom_sum_mul_neg (PowerSeries.X : PowerSeries ℚ) (d j)]
          ring
      _ = (1 - (PowerSeries.X : PowerSeries ℚ)) ^ n *
            ∏ j : Fin n, ∑ t ∈ Finset.range (d j), (PowerSeries.X : PowerSeries ℚ) ^ t := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hne : (1 - (PowerSeries.X : PowerSeries ℚ)) ^ n ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have hcoeff := congrArg (PowerSeries.coeff 0) h0
    simp at hcoeff
  exact mul_left_cancel₀ hne hprod_eq

end GradedHilbert

section FreeAndDegree

lemma aeval_isWeightedHomogeneous {K : Type} [Field K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ)
    (hf_hom : ∀ i, (f i).IsHomogeneous (d i))
    {p : MvPolynomial (Fin n) K} {m : ℕ} (hp : p.IsWeightedHomogeneous d m) :
    (MvPolynomial.aeval f p).IsHomogeneous m := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero =>
    exact MvPolynomial.isHomogeneous_zero (Fin n) K m
  | add p q _ _ hp hq =>
    simpa [map_add] using hp.add hq
  | monomial e r hr =>
    have hprod : (∏ i ∈ e.support, (f i) ^ e i).IsHomogeneous m := by
      have hsum : ∑ i ∈ e.support, e i * d i = m := by
        simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using hr
      rw [← hsum]
      refine IsHomogeneous.prod e.support (fun i => f i ^ e i) (fun i => e i * d i) fun i _ => ?_
      rw [mul_comm]
      exact (hf_hom i).pow (e i)
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    simp only [Finsupp.prod, map_prod, map_pow, MvPolynomial.aeval_X]
    exact hprod.C_mul r

lemma homogeneousComponent_aeval {K : Type} [Field K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ)
    (hf_hom : ∀ i, (f i).IsHomogeneous (d i)) (p : MvPolynomial (Fin n) K) (m : ℕ) :
    homogeneousComponent m (MvPolynomial.aeval f p) =
      MvPolynomial.aeval f (weightedHomogeneousComponent d m p) := by
  have hp_sum : p = ∑ j ∈ p.support.image (Finsupp.weight d), weightedHomogeneousComponent d j p := by
    have hsupp : Function.support (fun j => weightedHomogeneousComponent d j p) ⊆
        ↑(p.support.image (Finsupp.weight d)) := by
      intro j hj
      by_contra hnot
      exact hj (weightedHomogeneousComponent_eq_zero_of_notMem d p j (by simpa using hnot))
    conv_lhs => rw [← sum_weightedHomogeneousComponent d p]
    exact finsum_eq_sum_of_support_subset _ hsupp
  conv_lhs => rw [hp_sum, map_sum, map_sum]
  have hterm : ∀ j : ℕ,
      homogeneousComponent m (MvPolynomial.aeval f (weightedHomogeneousComponent d j p)) =
        if j = m then MvPolynomial.aeval f (weightedHomogeneousComponent d j p) else 0 := by
    intro j
    have hj : (MvPolynomial.aeval f (weightedHomogeneousComponent d j p)).IsHomogeneous j :=
      aeval_isWeightedHomogeneous f d hf_hom (weightedHomogeneousComponent_isWeightedHomogeneous j p)
    split_ifs with h
    · subst h; exact IsWeightedHomogeneous.weightedHomogeneousComponent_same hj
    · exact IsWeightedHomogeneous.weightedHomogeneousComponent_ne m hj (Ne.symm h)
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [weightedHomogeneousComponent_eq_zero_of_notMem d p m hmem, map_zero]

lemma finrank_gradedPiece_X_zero {K : Type} [Field K] {n : ℕ}
    (w : Fin n → ℕ) (m : ℕ) :
    Module.finrank K (gradedPiece w (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) 0 m) =
      Module.finrank K (weightedHomogeneousSubmodule K w m) := by
  have h0 : ((Ideal.span ((MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) ''
      {j : Fin n | (j : ℕ) < 0})).restrictScalars K ⊓
        weightedHomogeneousSubmodule K w m).comap
      (weightedHomogeneousSubmodule K w m).subtype = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
      Submodule.restrictScalars_mem, Submodule.mem_bot] at hx ⊢
    have hmem0 : x.1 ∈ (⊥ : Ideal (MvPolynomial (Fin n) K)) := by
      simpa using hx.1
    exact Subtype.ext (Ideal.mem_bot.mp hmem0)
  unfold gradedPiece
  exact (Submodule.quotEquivOfEqBot _ h0).finrank_eq

lemma finrank_eq_of_hilbSeries_eq {K : Type} [Field K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ)
    (hf_hom : ∀ i, (f i).IsHomogeneous (d i))
    (hd_pos : ∀ i, 0 < d i)
    (hreg : IsRegular (MvPolynomial (Fin n) K) (List.ofFn f))
    (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        Module.finrank K (gradedPiece (1 : Fin n → ℕ) f n k) *
          Module.finrank K (weightedHomogeneousSubmodule K d (m - k)) =
      Module.finrank K (homogeneousSubmodule (Fin n) K m) := by
  have hfg : hilbSeries (1 : Fin n → ℕ) f n *
      hilbSeries d (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) 0 =
      hilbSeries (1 : Fin n → ℕ) (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) 0 := by
    have hX1 := hilbSeries_prod (1 : Fin n → ℕ) (fun _ => zero_lt_one)
      MvPolynomial.X (fun _ => 1) (fun i => MvPolynomial.isHomogeneous_X K i) (isRegular_X K n)
    rw [hilbSeries_X_end n (1 : Fin n → ℕ) (fun _ => zero_lt_one)] at hX1
    have hXd := hilbSeries_prod d hd_pos
      MvPolynomial.X d (fun i => isWeightedHomogeneous_X K d i)
      (isRegular_X K n)
    rw [hilbSeries_X_end n d hd_pos] at hXd
    have hfn := hilbSeries_prod (1 : Fin n → ℕ) (fun _ => zero_lt_one) f d hf_hom hreg
    have hne : (∏ j : Fin n, (1 - (PowerSeries.X : PowerSeries ℚ) ^ d j)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      intro h0
      have hc := congrArg (PowerSeries.coeff 0) h0
      simp [(hd_pos j).ne'] at hc
    apply mul_left_cancel₀ hne
    calc
      (∏ j : Fin n, (1 - (PowerSeries.X : PowerSeries ℚ) ^ d j)) *
          (hilbSeries (1 : Fin n → ℕ) f n * hilbSeries d MvPolynomial.X 0)
        = hilbSeries (1 : Fin n → ℕ) f n *
            ((∏ j : Fin n, (1 - (PowerSeries.X : PowerSeries ℚ) ^ d j)) *
              hilbSeries d MvPolynomial.X 0) := by
          ring
      _ = hilbSeries (1 : Fin n → ℕ) f n := by rw [hXd, mul_one]
      _ = (∏ j : Fin n, (1 - (PowerSeries.X : PowerSeries ℚ) ^ d j)) *
            hilbSeries (1 : Fin n → ℕ) (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) 0 := by
          rw [← hfn, hilbSeries_eq_hilbSeries_X_zero]
  have hcoeff := congrArg (PowerSeries.coeff m) hfg
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  simp only [hilbSeries, PowerSeries.coeff_mk, finrank_gradedPiece_X_zero,
    weightedHomogeneousSubmodule_one] at hcoeff
  have hq : ((∑ k ∈ Finset.range (m + 1),
      Module.finrank K (gradedPiece (1 : Fin n → ℕ) f n k) *
        Module.finrank K (weightedHomogeneousSubmodule K d (m - k)) : ℕ) : ℚ) =
      ((Module.finrank K (homogeneousSubmodule (Fin n) K m) : ℕ) : ℚ) := by
    push_cast
    exact hcoeff
  exact Nat.cast_injective hq

lemma inv_mem_of_isAlgebraic_submodule {F L : Type} [Field F] [Field L] [Algebra F L]
    (halg : Algebra.IsAlgebraic F L) (A : Submodule F L)
    (hone : (1 : L) ∈ A) (hmul : ∀ {u v : L}, u ∈ A → v ∈ A → u * v ∈ A)
    {y : L} (hy0 : y ≠ 0) (hyA : y ∈ A) : y⁻¹ ∈ A := by
  have hpow : ∀ j : ℕ, y ^ j ∈ A := by
    intro j
    induction j with
    | zero => simpa using hone
    | succ j ih =>
      rw [pow_succ]
      exact hmul ih hyA
  obtain ⟨p₀, hp₀_ne, hp₀_ev⟩ := halg.1 y
  have hex_c0 : ∃ p : Polynomial F, p.coeff 0 ≠ 0 ∧ Polynomial.aeval y p = 0 := by
    induction hdeg : p₀.natDegree using Nat.strong_induction_on generalizing p₀ with
    | h deg ih =>
      by_cases hc0 : p₀.coeff 0 = 0
      · obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc0
        have hq_ne : q ≠ 0 := by
          rintro rfl
          simp at hq
          exact hp₀_ne hq
        have hq_ev : Polynomial.aeval y q = 0 := by
          have hmul_ev : Polynomial.aeval y (Polynomial.X * q) = 0 := by rwa [← hq]
          rw [map_mul, Polynomial.aeval_X, mul_eq_zero] at hmul_ev
          exact hmul_ev.resolve_left hy0
        have hq_deg : q.natDegree < deg := by
          rw [← hdeg, hq, Polynomial.natDegree_X_mul hq_ne]
          exact Nat.lt_succ_self _
        exact ih q.natDegree hq_deg q hq_ne hq_ev rfl
      · exact ⟨p₀, hc0, hp₀_ev⟩
  obtain ⟨p, hp_c0, hp_ev⟩ := hex_c0
  let q_elt : L := ∑ j ∈ Finset.range p.natDegree, p.coeff (j + 1) • y ^ j
  have hq_mem : q_elt ∈ A :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hpow j)
  have hyq : y * q_elt = -(algebraMap F L (p.coeff 0)) := by
    have hsum_split : Polynomial.aeval y p = algebraMap F L (p.coeff 0) + y * q_elt := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ', add_comm]
      simp only [q_elt, Finset.mul_sum, Algebra.smul_def, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
      ring
    rw [hsum_split] at hp_ev
    exact eq_neg_of_add_eq_zero_right hp_ev
  have hinv_eq : y⁻¹ = (-(p.coeff 0)⁻¹) • q_elt := by
    apply mul_left_cancel₀ hy0
    have hc0_L : algebraMap F L (p.coeff 0) ≠ 0 :=
      (map_ne_zero (algebraMap F L)).mpr hp_c0
    rw [mul_inv_cancel₀ hy0, Algebra.smul_def, mul_left_comm, hyq, map_neg, map_inv₀,
      neg_mul_neg, inv_mul_cancel₀ hc0_L]
  rw [hinv_eq]
  exact Submodule.smul_mem _ _ hq_mem

end FreeAndDegree

end OMA.P418594

open MvPolynomial Ideal RingTheory.Sequence OMA.P418594 in
theorem OMA.solution : type_of% @OMA.S_mo_418594.main := by
  intro K _ n f d hf_hom hd_pos hreg halg
  let S := MvPolynomial (Fin n) K
  let L := FractionRing S
  let x : Fin n → L := fun i => algebraMap S L (f i)
  let F := IntermediateField.adjoin K (Set.range x)
  have hind_f : AlgebraicIndependent K f := algebraicIndependent_of_isAlgebraic n f halg
  have hφ_inj : Function.Injective (MvPolynomial.aeval f) :=
    algebraicIndependent_iff_injective_aeval.mp hind_f
  obtain ⟨N, hN⟩ := finite_quotient_bound n f d hf_hom hd_pos hreg
  let Q (m : ℕ) := gradedPiece (1 : Fin n → ℕ) f n m
  have : ∀ m : ℕ, Module.Finite K (Q m) :=
    fun m => gradedPiece_finite (1 : Fin n → ℕ) (fun _ => zero_lt_one) f n m
  let I : Ideal S := Ideal.span (Set.range f)
  have hQ_zero : ∀ m : ℕ, N ≤ m → Module.finrank K (Q m) = 0 := by
    intro m hm
    have hsub : Subsingleton (Q m) := by
      unfold Q gradedPiece
      rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
      intro y _
      simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
        Submodule.restrictScalars_mem]
      refine ⟨?_, y.2⟩
      have hI_eq : Ideal.span (f '' {j : Fin n | (j : ℕ) < n}) = I := by
        change Ideal.span (f '' {j : Fin n | (j : ℕ) < n}) = Ideal.span (Set.range f)
        congr 1; ext z; simp [Fin.is_lt]
      rw [hI_eq]
      exact hN m hm y.2
    exact Module.finrank_zero_of_subsingleton
  have hsum_Q : ∑ m : Fin N, Module.finrank K (Q m.1) = ∏ i : Fin n, d i := by
    let H := hilbSeries (1 : Fin n → ℕ) f n
    have hH_geom : H = ∏ j : Fin n, ∑ t ∈ Finset.range (d j), (PowerSeries.X : PowerSeries ℚ) ^ t :=
      hilbSeries_f_eq_geom f d hf_hom hreg
    let M := N + (∑ j : Fin n, d j) + 1
    let P₁ : Polynomial ℚ :=
      ∑ m ∈ Finset.range M, Polynomial.C (PowerSeries.coeff m H) * Polynomial.X ^ m
    let P₂ : Polynomial ℚ :=
      ∏ j : Fin n, ∑ t ∈ Finset.range (d j), (Polynomial.X : Polynomial ℚ) ^ t
    have hP₂_deg : P₂.natDegree < M := by
      have h1 : P₂.natDegree ≤
          ∑ j : Fin n, (∑ t ∈ Finset.range (d j), (Polynomial.X : Polynomial ℚ) ^ t).natDegree :=
        Polynomial.natDegree_prod_le _ _
      have h2 : ∀ j : Fin n,
          (∑ t ∈ Finset.range (d j), (Polynomial.X : Polynomial ℚ) ^ t).natDegree ≤ d j := by
        intro j
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N' hN'
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
        refine Finset.sum_eq_zero fun t ht => ?_
        rw [if_neg (by have := Finset.mem_range.mp ht; omega)]
      have h3 : P₂.natDegree ≤ ∑ j : Fin n, d j := h1.trans (Finset.sum_le_sum fun j _ => h2 j)
      omega
    have hP_eq : P₁ = P₂ := by
      have hP₂_ps : (P₂ : PowerSeries ℚ) = H := by
        rw [hH_geom]
        change Polynomial.coeToPowerSeries.ringHom P₂ = _
        simp only [P₂, map_prod, map_sum, map_pow,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
      ext k
      simp only [P₁, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      by_cases hk : k < M
      · rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hk), ← hP₂_ps, Polynomial.coeff_coe]
      · have hkM : M ≤ k := not_lt.mp hk
        have h1 : (∑ x ∈ Finset.range M, if k = x then PowerSeries.coeff x H else 0) = 0 := by
          rw [Finset.sum_ite_eq, if_neg (by simpa using hk)]
        have h2 : P₂.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hP₂_deg.trans_le hkM)
        rw [h1, h2]
    have hev := congrArg (Polynomial.eval 1) hP_eq
    have hev₁ : Polynomial.eval 1 P₁ = ∑ m ∈ Finset.range M, PowerSeries.coeff m H := by
      simp [P₁, Polynomial.eval_finsetSum]
    have hev₂ : Polynomial.eval 1 P₂ = ∏ j : Fin n, (d j : ℚ) := by
      simp [P₂, Polynomial.eval_prod, Polynomial.eval_finsetSum]
    rw [hev₁, hev₂] at hev
    have htrunc : ∑ m ∈ Finset.range M, PowerSeries.coeff m H =
        ∑ m : Fin N, (Module.finrank K (Q m.1) : ℚ) := by
      have hsplit : Finset.range M = Finset.range N ∪ (Finset.range M \ Finset.range N) :=
        (Finset.union_sdiff_of_subset (Finset.range_mono (by omega : N ≤ M))).symm
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun _ hx h =>
        (Finset.mem_sdiff.mp h).2 hx)]
      have hzero : ∑ m ∈ Finset.range M \ Finset.range N, PowerSeries.coeff m H = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hge : N ≤ m := not_lt.mp (by simpa using (Finset.mem_sdiff.mp hm).2)
        simpa [H, hilbSeries, Q] using hQ_zero m hge
      rw [hzero, add_zero, Finset.sum_range]
      simp [H, hilbSeries, Q]
    rw [htrunc] at hev
    have hnat : ((∑ m : Fin N, Module.finrank K (Q m.1) : ℕ) : ℚ) =
        ((∏ i : Fin n, d i : ℕ) : ℚ) := by
      push_cast
      exact hev
    exact Nat.cast_injective hnat
  let ι := Σ m : Fin N, Fin (Module.finrank K (Q m.1))
  have hcard : Fintype.card ι = ∏ i : Fin n, d i := by
    rw [Fintype.card_sigma]
    simpa [Fintype.card_fin] using hsum_Q
  let bm (m : Fin N) : Module.Basis (Fin (Module.finrank K (Q m.1))) K (Q m.1) :=
    Module.finBasis K (Q m.1)
  let sub_f (m : ℕ) := ((Ideal.span (f '' {j : Fin n | (j : ℕ) < n})).restrictScalars K ⊓
    weightedHomogeneousSubmodule K (1 : Fin n → ℕ) m).comap
      (weightedHomogeneousSubmodule K (1 : Fin n → ℕ) m).subtype
  let e_sub (r : ι) : weightedHomogeneousSubmodule K (1 : Fin n → ℕ) r.1.1 :=
    Classical.choose (Submodule.Quotient.mk_surjective (sub_f r.1.1) (bm r.1 r.2))
  have he_spec : ∀ r : ι, Submodule.Quotient.mk (e_sub r) = bm r.1 r.2 := fun r =>
    Classical.choose_spec (Submodule.Quotient.mk_surjective (sub_f r.1.1) (bm r.1 r.2))
  let e : ι → S := fun r => (e_sub r).1
  have he_hom : ∀ r : ι, (e r).IsHomogeneous r.1.1 := fun r => (e_sub r).2
  let Ψ : (ι → S) →ₗ[K] S :=
    { toFun := fun c => ∑ r : ι, MvPolynomial.aeval f (c r) * e r
      map_add' := fun c₁ c₂ => by
        simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun k c => by
        simp [map_smul, Finset.smul_sum] }
  have hspan_hom : ∀ (m : ℕ) (s : S), s.IsHomogeneous m →
      ∃ c : ι → S,
        (∀ r : ι, (c r).IsWeightedHomogeneous d (m - r.1.1) ∧ (m < r.1.1 → c r = 0)) ∧
        s = Ψ c := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro s hs
      have hI_hom : ∀ (s' : S), s' ∈ I → s'.IsHomogeneous m →
          ∃ c : ι → S,
            (∀ r : ι, (c r).IsWeightedHomogeneous d (m - r.1.1) ∧ (m < r.1.1 → c r = 0)) ∧
            s' = Ψ c := by
        intro s' hs' hs'_hom
        obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hs'
        have hs'_comp : s' = ∑ i : Fin n,
            if d i ≤ m then f i * homogeneousComponent (m - d i) (g i) else 0 := by
          have hs_same : homogeneousComponent m s' = s' :=
            IsWeightedHomogeneous.weightedHomogeneousComponent_same hs'_hom
          rw [← hs_same, ← hg]
          simp_rw [smul_eq_mul, map_sum, ← weightedHomogeneousComponent_one]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm (g i) (f i),
            weightedHomogeneousComponent_mul_of_isWeightedHomogeneous (1 : Fin n → ℕ) (hf_hom i)]
        have hex_i : ∀ i : Fin n, ∃ ci : ι → S,
            (∀ r : ι, (ci r).IsWeightedHomogeneous d ((m - d i) - r.1.1) ∧
              (m - d i < r.1.1 → ci r = 0)) ∧
            (if d i ≤ m then homogeneousComponent (m - d i) (g i) else 0) = Ψ ci := by
          intro i
          by_cases hdm : d i ≤ m
          · rw [if_pos hdm]
            have hlt : m - d i < m := Nat.sub_lt_self (hd_pos i) hdm
            exact ih (m - d i) hlt _ (homogeneousComponent_isHomogeneous (m - d i) (g i))
          · rw [if_neg hdm]
            exact ⟨0, fun r => ⟨isWeightedHomogeneous_zero K d _, fun _ => rfl⟩, (map_zero Ψ).symm⟩
        choose ci hci_wt hci_eq using hex_i
        refine ⟨fun r => ∑ i : Fin n, if d i ≤ m then MvPolynomial.X i * ci i r else 0,
          fun r => ⟨?_, ?_⟩, ?_⟩
        · refine IsWeightedHomogeneous.sum _ _ (m - r.1.1) fun i _ => ?_
          split_ifs with hdm
          · by_cases hrm : r.1.1 ≤ m - d i
            · have hadd : d i + ((m - d i) - r.1.1) = m - r.1.1 := by omega
              rw [← hadd]
              have hXi : (MvPolynomial.X i : S).IsWeightedHomogeneous d (d i) :=
                isWeightedHomogeneous_X K d i
              exact hXi.mul (hci_wt i r).1
            · rw [(hci_wt i r).2 (not_le.mp hrm), mul_zero]
              exact isWeightedHomogeneous_zero K d _
          · exact isWeightedHomogeneous_zero K d _
        · intro hmr
          refine Finset.sum_eq_zero fun i _ => ?_
          split_ifs with hdm
          · rw [(hci_wt i r).2 (by omega), mul_zero]
          · rfl
        · rw [hs'_comp]
          have hsum_swap : Ψ (fun r => ∑ i : Fin n, if d i ≤ m then MvPolynomial.X i * ci i r else 0) =
              ∑ i : Fin n, if d i ≤ m then f i * Ψ (ci i) else 0 := by
            have hΨ_app : ∀ v : ι → S, Ψ v = ∑ r : ι, MvPolynomial.aeval f (v r) * e r :=
              fun _ => rfl
            rw [hΨ_app]
            simp_rw [map_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs with hdm
            · rw [hΨ_app, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              simp [map_mul, mul_assoc]
            · simp
          rw [hsum_swap]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with hdm
          · rw [← hci_eq i, if_pos hdm]
          · rfl
      by_cases hmN : N ≤ m
      · exact hI_hom s (hN m hmN hs) hs
      · have hm_lt : m < N := not_le.mp hmN
        let m₀ : Fin N := ⟨m, hm_lt⟩
        let q : Q m := Submodule.Quotient.mk ⟨s, hs⟩
        have hq_exp : q = ∑ idx : Fin (Module.finrank K (Q m)), (bm m₀).repr q idx • bm m₀ idx :=
          ((bm m₀).sum_repr q).symm
        let diff : S := s - ∑ idx : Fin (Module.finrank K (Q m)),
          (bm m₀).repr q idx • e ⟨m₀, idx⟩
        have hdiff_hom : diff.IsHomogeneous m := by
          refine hs.sub (IsHomogeneous.sum _ _ m fun idx _ => ?_)
          rw [MvPolynomial.smul_eq_C_mul]
          exact (he_hom ⟨m₀, idx⟩).C_mul _
        have hdiff_I : diff ∈ I := by
          have h1 : (⟨diff, hdiff_hom⟩ : weightedHomogeneousSubmodule K (1 : Fin n → ℕ) m) =
              ⟨s, hs⟩ - ∑ idx, (bm m₀).repr q idx • e_sub ⟨m₀, idx⟩ := by
            ext1
            dsimp only [diff, e]
            simp only [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum,
              SetLike.val_smul]
            rfl
          have hmk0 : (sub_f m).mkQ ⟨diff, hdiff_hom⟩ = 0 := by
            rw [h1, map_sub, map_sum]
            simp_rw [map_smul]
            have hmk_s : (sub_f m).mkQ ⟨s, hs⟩ = q := rfl
            have hmk_e : ∀ idx, (sub_f m).mkQ (e_sub ⟨m₀, idx⟩) = bm m₀ idx :=
              fun idx => he_spec ⟨m₀, idx⟩
            simp_rw [hmk_s, hmk_e]
            exact sub_eq_zero.mpr hq_exp
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk0
          simp only [sub_f, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
            Submodule.restrictScalars_mem] at hmk0
          have hmem := hmk0.1
          have hI_eq : I = Ideal.span (f '' {j : Fin n | (j : ℕ) < n}) := by
            change Ideal.span (Set.range f) = Ideal.span (f '' {j : Fin n | (j : ℕ) < n})
            congr 1; ext z; simp [Fin.is_lt]
          rwa [hI_eq]
        obtain ⟨c', hc'_wt, hdiff_eq⟩ := hI_hom diff hdiff_I hdiff_hom
        refine ⟨fun r => (if h : r.1 = m₀ then MvPolynomial.C ((bm m₀).repr q (h ▸ r.2)) else 0) + c' r,
          fun r => ⟨?_, ?_⟩, ?_⟩
        · refine IsWeightedHomogeneous.add ?_ (hc'_wt r).1
          split_ifs with hr
          · have hr1 : r.1.1 = m := congrArg Fin.val hr
            rw [hr1, Nat.sub_self]
            exact isWeightedHomogeneous_C d _
          · exact isWeightedHomogeneous_zero K d _
        · intro hmr
          dsimp only
          split_ifs with hr
          · have hr1 : r.1.1 = m := congrArg Fin.val hr
            omega
          · rw [zero_add]
            exact (hc'_wt r).2 hmr
        · have hs_eq : s = diff + ∑ idx, (bm m₀).repr q idx • e ⟨m₀, idx⟩ := by
            dsimp only [diff]
            ring
          have hΨ_apply : ∀ v : ι → S, Ψ v = ∑ r : ι, MvPolynomial.aeval f (v r) * e r :=
            fun _ => rfl
          have hfun_eq : (fun r => (if h : r.1 = m₀ then
              MvPolynomial.C ((bm m₀).repr q (h ▸ r.2)) else 0) + c' r) =
              (fun r => if h : r.1 = m₀ then
                MvPolynomial.C ((bm m₀).repr q (h ▸ r.2)) else 0) + c' := rfl
          rw [hfun_eq, hs_eq, hdiff_eq, map_add, add_comm (Ψ c')]
          congr 1
          rw [hΨ_apply]
          have hsum_delta : ∑ r : ι, MvPolynomial.aeval f
              (if h : r.1 = m₀ then MvPolynomial.C ((bm m₀).repr q (h ▸ r.2)) else 0) * e r =
              ∑ idx : Fin (Module.finrank K (Q m₀.1)), (bm m₀).repr q idx • e ⟨m₀, idx⟩ := by
            rw [Fintype.sum_sigma]
            have hterm : ∀ k : Fin N,
                ∑ idx : Fin (Module.finrank K (Q k.1)),
                  MvPolynomial.aeval f (if h : k = m₀ then
                    MvPolynomial.C ((bm m₀).repr q (h ▸ idx)) else 0) * e ⟨k, idx⟩ =
                if k = m₀ then ∑ idx, (bm m₀).repr q idx • e ⟨m₀, idx⟩ else 0 := by
              intro k
              split_ifs with hk
              · subst hk
                refine Finset.sum_congr rfl fun idx _ => ?_
                rw [MvPolynomial.aeval_C, Algebra.smul_def]
              · simp
            simp_rw [hterm]
            simp
          exact hsum_delta.symm
  have hΨ_surj : Function.Surjective Ψ := by
    intro s
    have hex : ∀ m : ℕ, ∃ c : ι → S, homogeneousComponent m s = Ψ c := by
      intro m
      obtain ⟨c, _, hc⟩ := hspan_hom m _ (homogeneousComponent_isHomogeneous m s)
      exact ⟨c, hc⟩
    choose cm hcm using hex
    refine ⟨∑ m ∈ Finset.range (s.totalDegree + 1), cm m, ?_⟩
    rw [map_sum]
    simp_rw [← hcm]
    exact sum_homogeneousComponent s
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hcomp_zero : ∀ (m : ℕ) (r : ι), r.1.1 ≤ m →
        weightedHomogeneousComponent d (m - r.1.1) (c r) = 0 := by
      intro m
      let sub_ι := {r : ι // r.1.1 ≤ m}
      let W := (r : sub_ι) → weightedHomogeneousSubmodule K d (m - (r.1.1 : ℕ))
      let compMap (r : sub_ι) :
          weightedHomogeneousSubmodule K d (m - (r.1.1 : ℕ)) →ₗ[K]
            homogeneousSubmodule (Fin n) K m :=
        { toFun := fun v => ⟨MvPolynomial.aeval f v.1 * e r.1, by
            have hadd : (m - (r.1.1 : ℕ)) + (r.1.1 : ℕ) = m := Nat.sub_add_cancel r.2
            intro d' hd'
            rw [← hadd]
            exact ((aeval_isWeightedHomogeneous f d hf_hom v.2).mul (he_hom r.1)) hd'⟩
          map_add' := fun v₁ v₂ => by ext; simp [map_add, add_mul]
          map_smul' := fun k v => by ext; simp [map_smul] }
      let Ψm : W →ₗ[K] homogeneousSubmodule (Fin n) K m :=
        ∑ r : sub_ι, (compMap r).comp (LinearMap.proj r)
      have hΨm_apply : ∀ u : W, (Ψm u).1 = ∑ r : sub_ι, MvPolynomial.aeval f (u r).1 * e r.1 := by
        intro u
        simp [Ψm, compMap]
        rfl
      have hΨm_surj : Function.Surjective Ψm := by
        rintro ⟨s, hs⟩
        obtain ⟨c₀, hc₀_wt, hs_eq⟩ := hspan_hom m s hs
        refine ⟨fun r => ⟨c₀ r.1, (hc₀_wt r.1).1⟩, ?_⟩
        ext1
        rw [hΨm_apply]
        change ∑ r : sub_ι, MvPolynomial.aeval f (c₀ r.1) * e r.1 = s
        rw [hs_eq]
        simp only [Ψ, LinearMap.coe_mk]
        have hsub_sum : (∑ r : sub_ι, MvPolynomial.aeval f (c₀ r.1) * e r.1) =
            ∑ r ∈ Finset.univ.filter (fun r : ι => r.1.1 ≤ m),
              MvPolynomial.aeval f (c₀ r) * e r :=
          (Finset.sum_subtype (Finset.univ.filter fun r : ι => r.1.1 ≤ m)
            (fun r => by simp) (fun r => MvPolynomial.aeval f (c₀ r) * e r)).symm
        rw [hsub_sum]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
        have hlt : m < r.1.1 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hr
          exact hr
        rw [(hc₀_wt r).2 hlt, map_zero, zero_mul]
      have : ∀ r : sub_ι, Module.Finite K (weightedHomogeneousSubmodule K d (m - (r.1.1 : ℕ))) :=
        fun r => Module.Finite.iff_fg.mpr (weightedHomogeneousSubmodule_fg K d (fun i => (hd_pos i).ne') _)
      have hfin_W : Module.finrank K W = Module.finrank K (homogeneousSubmodule (Fin n) K m) := by
        have hW_dim : Module.finrank K W =
            ∑ r : sub_ι, Module.finrank K (weightedHomogeneousSubmodule K d (m - (r.1.1 : ℕ))) :=
          Module.finrank_pi_fintype K
        rw [hW_dim, ← finrank_eq_of_hilbSeries_eq f d hf_hom hd_pos hreg m]
        have h1 : ∑ r : sub_ι, Module.finrank K (weightedHomogeneousSubmodule K d (m - (r.1.1 : ℕ))) =
            ∑ k : Fin N, if k.1 ≤ m then
              Module.finrank K (Q k.1) * Module.finrank K (weightedHomogeneousSubmodule K d (m - k.1))
            else 0 := by
          have hsub_dim : (∑ r : sub_ι, Module.finrank K (weightedHomogeneousSubmodule K d (m - (r.1.1 : ℕ)))) =
              ∑ r ∈ Finset.univ.filter (fun r : ι => r.1.1 ≤ m),
                Module.finrank K (weightedHomogeneousSubmodule K d (m - r.1.1)) :=
            (Finset.sum_subtype (Finset.univ.filter fun r : ι => r.1.1 ≤ m) (fun r => by simp)
              (fun r => Module.finrank K (weightedHomogeneousSubmodule K d (m - r.1.1)))).symm
          rw [hsub_dim, Finset.sum_filter, Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs with hkm
          · simp only
            rw [Finset.sum_const (Module.finrank K (weightedHomogeneousSubmodule K d (m - k.1))),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          · simp
        rw [h1]
        have hsplit : Finset.range (m + 1) =
            (Finset.range (min N (m + 1))) ∪ (Finset.range (m + 1) \ Finset.range (min N (m + 1))) :=
          (Finset.union_sdiff_of_subset (Finset.range_mono (min_le_right _ _))).symm
        rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun _ hx h =>
          (Finset.mem_sdiff.mp h).2 hx)]
        have hzero : ∑ k ∈ Finset.range (m + 1) \ Finset.range (min N (m + 1)),
            Module.finrank K (Q k) * Module.finrank K (weightedHomogeneousSubmodule K d (m - k)) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hge : N ≤ k := by
            have hk1 := (Finset.mem_sdiff.mp hk).1
            have hk2 := (Finset.mem_sdiff.mp hk).2
            rw [Finset.mem_range] at hk1 hk2
            omega
          simp [hQ_zero k hge]
        rw [hzero, add_zero, Finset.sum_range]
        have hsub_fin : Finset.univ.filter (fun k : Fin N => k.1 ≤ m) =
            Finset.univ.filter (fun k : Fin N => k.1 < min N (m + 1)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_min_iff]; omega
        rw [← Finset.sum_filter, hsub_fin]
        refine Finset.sum_bij
          (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ hab => Fin.ext (congrArg (Fin.val : Fin (min N (m + 1)) → ℕ) hab))
          (fun k _ => ⟨(⟨k.1, lt_of_lt_of_le k.2 (min_le_left _ _)⟩ : Fin N),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
          (fun _ _ => rfl)
      have : Module.Finite K (homogeneousSubmodule (Fin n) K m) :=
        Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin n) K m)
      have : Module.Finite K W := Module.Finite.pi
      have hΨm_inj : Function.Injective Ψm :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_W).mpr hΨm_surj
      let u : W := fun r => ⟨weightedHomogeneousComponent d (m - (r.1.1 : ℕ)) (c r.1),
        weightedHomogeneousComponent_mem d (c r.1) (m - (r.1.1 : ℕ))⟩
      have hu0 : Ψm u = 0 := by
        ext1
        have hcomp_hc : homogeneousComponent m (Ψ c) = 0 := by rw [hc, map_zero]
        rw [ZeroMemClass.coe_zero, ← hcomp_hc, hΨm_apply]
        change ∑ r : sub_ι, MvPolynomial.aeval f
            (weightedHomogeneousComponent d (m - (r.1.1 : ℕ)) (c r.1)) * e r.1 =
          homogeneousComponent m (∑ r : ι, MvPolynomial.aeval f (c r) * e r)
        rw [map_sum]
        have hterm : ∀ r : ι,
            homogeneousComponent m (MvPolynomial.aeval f (c r) * e r) =
              if r.1.1 ≤ m then
                MvPolynomial.aeval f (weightedHomogeneousComponent d (m - r.1.1) (c r)) * e r
              else 0 := by
          intro r
          rw [mul_comm (MvPolynomial.aeval f (c r)) (e r), ← weightedHomogeneousComponent_one,
            weightedHomogeneousComponent_mul_of_isWeightedHomogeneous (1 : Fin n → ℕ) (he_hom r)]
          split_ifs with hrm
          · rw [weightedHomogeneousComponent_one,
              homogeneousComponent_aeval f d hf_hom (c r) (m - r.1.1), mul_comm]
          · rfl
        simp_rw [hterm]
        symm
        rw [← Finset.sum_subtype (Finset.univ.filter fun r : ι => r.1.1 ≤ m) (by intro r; simp)
          (fun r => MvPolynomial.aeval f (weightedHomogeneousComponent d (m - r.1.1) (c r)) * e r)]
        exact (Finset.sum_filter _ _).symm
      have hu_eq : u = 0 := hΨm_inj (hu0.trans (map_zero Ψm).symm)
      intro r hr
      exact congrArg Subtype.val (congrFun hu_eq ⟨r, hr⟩)
    funext r
    rw [← sum_weightedHomogeneousComponent d (c r)]
    exact finsum_eq_zero_of_forall_eq_zero fun k => by
      have hk := hcomp_zero (k + r.1.1) r (Nat.le_add_left _ _)
      simpa [Nat.add_sub_cancel] using hk
  have hF_mem : ∀ p : S, algebraMap S L (MvPolynomial.aeval f p) ∈ (F : Set L) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C k =>
      rw [MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply K S L]
      exact F.algebraMap_mem k
    | add p q hp hq =>
      simpa [map_add] using F.add_mem hp hq
    | mul_X p i hp =>
      have hxi : algebraMap S L (f i) ∈ (F : Set L) :=
        IntermediateField.subset_adjoin K (Set.range x) ⟨i, rfl⟩
      rw [map_mul, MvPolynomial.aeval_X, map_mul]
      exact F.mul_mem hp hxi
  have hadj_eq : ∀ z : Algebra.adjoin K (Set.range x),
      ∃ p : S, (z : L) = algebraMap S L (MvPolynomial.aeval f p) := by
    intro z
    refine Algebra.adjoin_induction (fun y hy => ?_) (fun k => ?_)
      (fun u v _ _ hu hv => ?_) (fun u v _ _ hu hv => ?_) z.2
    · rcases hy with ⟨i, rfl⟩
      exact ⟨MvPolynomial.X i, by simp [x]⟩
    · exact ⟨MvPolynomial.C k, by
        rw [IsScalarTower.algebraMap_apply K S L, MvPolynomial.aeval_C]⟩
    · obtain ⟨p, hp⟩ := hu
      obtain ⟨q, hq⟩ := hv
      exact ⟨p + q, by simp [map_add, hp, hq]⟩
    · obtain ⟨p, hp⟩ := hu
      obtain ⟨q, hq⟩ := hv
      exact ⟨p * q, by simp [map_mul, hp, hq]⟩
  let b : ι → L := fun r => algebraMap S L (e r)
  have hb_ind : LinearIndependent F b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    have hcoeff_div : ∀ r' : ι, ∃ a q : S, q ≠ 0 ∧
        (c r' : L) = algebraMap S L (MvPolynomial.aeval f a) /
          algebraMap S L (MvPolynomial.aeval f q) := by
      intro r'
      obtain ⟨a₀, q₀, hq₀, hdiv⟩ := intermediate_mem_div x (c r')
      obtain ⟨a, ha⟩ := hadj_eq a₀
      obtain ⟨q, hq⟩ := hadj_eq q₀
      have hq_ne : q ≠ 0 := by
        intro hq0
        apply hq₀
        ext
        rw [hq, hq0, map_zero, map_zero]
        rfl
      refine ⟨a, q, hq_ne, ?_⟩
      rw [hdiv, ha, hq]
    choose aP qP hqP_ne hc_div using hcoeff_div
    let Q : S := ∏ r' : ι, qP r'
    have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r' _ => hqP_ne r'
    let u : ι → S := fun r' => aP r' * ∏ s ∈ Finset.univ.erase r', qP s
    have hmul_Q : ∀ r' : ι,
        (c r' : L) * algebraMap S L (MvPolynomial.aeval f Q) =
          algebraMap S L (MvPolynomial.aeval f (u r')) := by
      intro r'
      have hq_map_ne : algebraMap S L (MvPolynomial.aeval f (qP r')) ≠ 0 := by
        intro h0
        have h1 : MvPolynomial.aeval f (qP r') = 0 :=
          (injective_iff_map_eq_zero _).mp (IsFractionRing.injective S L) _ h0
        have h2 : qP r' = 0 := (injective_iff_map_eq_zero _).mp hφ_inj _ h1
        exact hqP_ne r' h2
      have hQ_split : Q = qP r' * ∏ s ∈ Finset.univ.erase r', qP s :=
        (Finset.mul_prod_erase Finset.univ qP (Finset.mem_univ r')).symm
      rw [hc_div r', hQ_split, map_mul, map_mul, map_mul, map_mul,
        div_eq_mul_inv, mul_assoc, ← mul_assoc (algebraMap S L (MvPolynomial.aeval f (qP r')))⁻¹,
        inv_mul_cancel₀ hq_map_ne, one_mul]
    have hΨ_apply : ∀ v : ι → S, Ψ v = ∑ r' : ι, MvPolynomial.aeval f (v r') * e r' := fun _ => rfl
    have hΨ_zero_L : algebraMap S L (Ψ u) = 0 := by
      have hsum_L : algebraMap S L (Ψ u) =
          algebraMap S L (MvPolynomial.aeval f Q) * ∑ r' : ι, c r' • b r' := by
        rw [hΨ_apply, map_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [map_mul, ← hmul_Q r', Algebra.smul_def]
        change (c r' : L) * algebraMap S L (MvPolynomial.aeval f Q) * b r' =
          algebraMap S L (MvPolynomial.aeval f Q) * ((c r' : L) * b r')
        ring
      rw [hsum_L, hc, mul_zero]
    have hΨ_zero : Ψ u = 0 :=
      (injective_iff_map_eq_zero _).mp (IsFractionRing.injective S L) _ hΨ_zero_L
    have hu_zero : u = 0 := hΨ_inj ((hΨ_zero).trans (map_zero Ψ).symm)
    have hur : aP r * ∏ s ∈ Finset.univ.erase r, qP s = 0 := congrFun hu_zero r
    have hprod_ne : (∏ s ∈ Finset.univ.erase r, qP s) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ => hqP_ne s
    have ha_zero : aP r = 0 := (mul_eq_zero.mp hur).resolve_right hprod_ne
    have hcr_L : (c r : L) = 0 := by
      rw [hc_div r, ha_zero, map_zero, map_zero, zero_div]
    exact Subtype.ext hcr_L
  have hb_span : Submodule.span F (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have himg : ∀ s : S, algebraMap S L s ∈ Submodule.span F (Set.range b) := by
      intro s
      obtain ⟨c, hc⟩ := hΨ_surj s
      have hΨ_apply : Ψ c = ∑ r : ι, MvPolynomial.aeval f (c r) * e r := rfl
      rw [← hc, hΨ_apply, map_sum]
      refine Submodule.sum_mem _ fun r _ => ?_
      rw [map_mul]
      have hcoef : (⟨algebraMap S L (MvPolynomial.aeval f (c r)), hF_mem (c r)⟩ : F) • b r =
          algebraMap S L (MvPolynomial.aeval f (c r)) * algebraMap S L (e r) := rfl
      rw [← hcoef]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    let spanB : Submodule F L := Submodule.span F (Set.range b)
    have hmul_span : ∀ {u v : L}, u ∈ spanB → v ∈ spanB → u * v ∈ spanB := by
      intro u v hu hv
      induction hu using Submodule.span_induction with
      | mem _ hru =>
        rcases hru with ⟨r₁, rfl⟩
        induction hv using Submodule.span_induction with
        | mem _ hrv =>
          rcases hrv with ⟨r₂, rfl⟩
          change algebraMap S L (e r₁) * algebraMap S L (e r₂) ∈ spanB
          rw [← map_mul]
          exact himg (e r₁ * e r₂)
        | zero => simp
        | add x₁ x₂ _ _ hx₁ hx₂ =>
          rw [mul_add]
          exact Submodule.add_mem _ hx₁ hx₂
        | smul k x₁ _ hx₁ =>
          rw [mul_smul_comm]
          exact Submodule.smul_mem _ k hx₁
      | zero => simp
      | add x₁ x₂ _ _ hx₁ hx₂ =>
        rw [add_mul]
        exact Submodule.add_mem _ hx₁ hx₂
      | smul k x₁ _ hx₁ =>
        rw [smul_mul_assoc]
        exact Submodule.smul_mem _ k hx₁
    have hone_span : (1 : L) ∈ spanB := by
      rw [← map_one (algebraMap S L)]
      exact himg 1
    obtain ⟨⟨s, t, ht⟩, hst⟩ := IsLocalization.surj (nonZeroDivisors S) z
    have ht0 : algebraMap S L t ≠ 0 := by
      intro h0
      have ht_zero : t = 0 :=
        (injective_iff_map_eq_zero _).mp (IsFractionRing.injective S L) _ h0
      exact mem_nonZeroDivisors_iff_ne_zero.mp ht ht_zero
    have hz_eq : z = algebraMap S L s * (algebraMap S L t)⁻¹ := by
      apply mul_right_cancel₀ ht0
      rw [mul_assoc, inv_mul_cancel₀ ht0, mul_one, hst]
    rw [hz_eq]
    exact hmul_span (himg s)
      (inv_mem_of_isAlgebraic_submodule halg spanB hone_span (fun hu hv => hmul_span hu hv) ht0
        (himg t))
  let B : Module.Basis ι F L := Module.Basis.mk hb_ind hb_span.ge
  rw [Module.finrank_eq_card_basis B, hcard]
