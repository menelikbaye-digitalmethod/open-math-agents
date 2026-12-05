import OMAStatements.S_mo_481491

namespace OMA.Mo481491

open MvPolynomial

/-! ### Step 1: Multiaffine polynomials, reversal `rev`, and affine involution `substT` -/

section Multiaffine

variable {ι : Type*}

/-- Monomial exponent vector with `1` on `S` and `0` outside `S`. -/
noncomputable def monOfSet (S : Finset ι) : ι →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

lemma monOfSet_apply [DecidableEq ι] (S : Finset ι) (i : ι) :
    monOfSet S i = if i ∈ S then 1 else 0 := by
  classical
  simp [monOfSet, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma monOfSet_empty : monOfSet (∅ : Finset ι) = 0 := by
  simp [monOfSet]

lemma monOfSet_insert [DecidableEq ι] {a : ι} {S : Finset ι} (ha : a ∉ S) :
    monOfSet (insert a S) = Finsupp.single a 1 + monOfSet S := by
  simp [monOfSet, Finset.sum_insert ha]

lemma monOfSet_union_of_disjoint [DecidableEq ι] {S T : Finset ι} (h : Disjoint S T) :
    monOfSet (S ∪ T) = monOfSet S + monOfSet T := by
  simp [monOfSet, Finset.sum_union h]

lemma monOfSet_sum [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    (monOfSet S).sum (fun _ e => e) = S.card := by
  classical
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [monOfSet_apply]

lemma monOfSet_support [DecidableEq ι] (S : Finset ι) : (monOfSet S).support = S := by
  ext i
  simp [Finsupp.mem_support_iff, monOfSet_apply]

lemma monOfSet_injective [DecidableEq ι] : Function.Injective (monOfSet (ι := ι)) := by
  intro S T h
  have := congrArg Finsupp.support h
  simpa [monOfSet_support] using this

lemma eq_monOfSet_of_le_one [DecidableEq ι] {d : ι →₀ ℕ} (hd : ∀ i, d i ≤ 1) :
    d = monOfSet d.support := by
  ext i
  rw [monOfSet_apply]
  have := hd i
  by_cases h : d i = 0
  · have hnot : i ∉ d.support := by simp [Finsupp.mem_support_iff, h]
    simp [h, hnot]
  · have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr h
    have h1 : d i = 1 := by omega
    simp [h1, hmem]

lemma monomial_monOfSet [DecidableEq ι] (S : Finset ι) :
    (monomial (monOfSet S) (1 : ℝ)) = ∏ i ∈ S, X i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [monOfSet_empty]
  | @insert a s ha ih =>
    rw [monOfSet_insert ha, Finset.prod_insert ha, ← ih, X, MvPolynomial.monomial_mul, mul_one]

/-- A polynomial is multiaffine if every variable appears with degree at most `1`. -/
def IsMultiaffine (p : MvPolynomial ι ℝ) : Prop :=
  ∀ d ∈ p.support, ∀ i, d i ≤ 1

/-- A polynomial is supported on `U` if every monomial in its support uses only variables in `U`. -/
def SupportedOn (U : Finset ι) (p : MvPolynomial ι ℝ) : Prop :=
  ∀ d ∈ p.support, d.support ⊆ U

lemma isMultiaffine_zero : IsMultiaffine (0 : MvPolynomial ι ℝ) := by
  intro d hd; simp at hd

lemma isMultiaffine_add {p q : MvPolynomial ι ℝ}
    (hp : IsMultiaffine p) (hq : IsMultiaffine q) : IsMultiaffine (p + q) := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
  · exact hp d h
  · exact hq d h

lemma isMultiaffine_smul (c : ℝ) {p : MvPolynomial ι ℝ} (hp : IsMultiaffine p) :
    IsMultiaffine (c • p) := by
  intro d hd
  exact hp d (MvPolynomial.support_smul hd)

lemma isMultiaffine_sub {p q : MvPolynomial ι ℝ}
    (hp : IsMultiaffine p) (hq : IsMultiaffine q) : IsMultiaffine (p - q) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ q]
  exact isMultiaffine_add hp (isMultiaffine_smul (-1) hq)

lemma isMultiaffine_sum {α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℝ)
    (hf : ∀ a ∈ s, IsMultiaffine (f a)) : IsMultiaffine (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMultiaffine_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isMultiaffine_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma isMultiaffine_C (c : ℝ) : IsMultiaffine (C c : MvPolynomial ι ℝ) := by
  classical
  intro d hd i
  have h0 : d = 0 := by
    by_contra hne
    have hmem := MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)] at hmem
    exact hmem rfl
  simp [h0]

lemma isMultiaffine_monomial_monOfSet [DecidableEq ι] (S : Finset ι) (c : ℝ) :
    IsMultiaffine (monomial (monOfSet S) c : MvPolynomial ι ℝ) := by
  intro d hd i
  have h0 : d = monOfSet S := by
    have := MvPolynomial.support_monomial_subset hd
    simpa using this
  subst h0
  rw [monOfSet_apply]
  split_ifs <;> omega

lemma isMultiaffine_X [DecidableEq ι] (a : ι) : IsMultiaffine (X a : MvPolynomial ι ℝ) := by
  simpa [X, monOfSet] using isMultiaffine_monomial_monOfSet {a} 1

lemma supportedOn_zero (U : Finset ι) : SupportedOn U (0 : MvPolynomial ι ℝ) := by
  intro d hd; simp at hd

lemma supportedOn_add {U : Finset ι} {p q : MvPolynomial ι ℝ}
    (hp : SupportedOn U p) (hq : SupportedOn U q) : SupportedOn U (p + q) := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
  · exact hp d h
  · exact hq d h

lemma supportedOn_smul {U : Finset ι} (c : ℝ) {p : MvPolynomial ι ℝ}
    (hp : SupportedOn U p) : SupportedOn U (c • p) := by
  intro d hd
  exact hp d (MvPolynomial.support_smul hd)

lemma supportedOn_sub {U : Finset ι} {p q : MvPolynomial ι ℝ}
    (hp : SupportedOn U p) (hq : SupportedOn U q) : SupportedOn U (p - q) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ q]
  exact supportedOn_add hp (supportedOn_smul (-1) hq)

lemma supportedOn_C (U : Finset ι) (c : ℝ) : SupportedOn U (C c : MvPolynomial ι ℝ) := by
  classical
  intro d hd
  have h0 : d = 0 := by
    by_contra hne
    have hmem := MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)] at hmem
    exact hmem rfl
  simp [h0]

lemma supportedOn_X [DecidableEq ι] {U : Finset ι} {a : ι} (ha : a ∈ U) :
    SupportedOn U (X a : MvPolynomial ι ℝ) := by
  intro d hd
  have h0 : d = Finsupp.single a 1 := by
    have := MvPolynomial.support_X (R := ℝ) (n := a)
    simpa [this] using hd
  subst h0
  intro i hi
  simp only [Finsupp.mem_support_iff, Finsupp.single_apply] at hi
  split_ifs at hi with h
  · simpa [h] using ha
  · exact absurd rfl hi

lemma isMultiaffine_mul_of_disjoint [DecidableEq ι] {U V : Finset ι} (hUV : Disjoint U V)
    {p q : MvPolynomial ι ℝ} (hpM : IsMultiaffine p) (hpU : SupportedOn U p)
    (hqM : IsMultiaffine q) (hqV : SupportedOn V q) :
    IsMultiaffine (p * q) ∧ SupportedOn (U ∪ V) (p * q) := by
  constructor
  · intro d hd i
    have hmem := MvPolynomial.support_mul p q hd
    rw [Finset.mem_add] at hmem
    rcases hmem with ⟨a, ha, b, hb, rfl⟩
    simp only [Finsupp.coe_add, Pi.add_apply]
    by_cases hai : a i = 0
    · rw [hai, zero_add]; exact hqM b hb i
    · have hiU : i ∈ U := hpU a ha (Finsupp.mem_support_iff.mpr hai)
      have hbi : b i = 0 := by
        by_contra hbi
        have hiV : i ∈ V := hqV b hb (Finsupp.mem_support_iff.mpr hbi)
        exact Finset.disjoint_left.mp hUV hiU hiV
      rw [hbi, add_zero]; exact hpM a ha i
  · intro d hd i hi
    have hmem := MvPolynomial.support_mul p q hd
    rw [Finset.mem_add] at hmem
    rcases hmem with ⟨a, ha, b, hb, rfl⟩
    rw [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply] at hi
    by_cases hai : a i = 0
    · have hbi : b i ≠ 0 := by omega
      exact Finset.mem_union_right U (hqV b hb (Finsupp.mem_support_iff.mpr hbi))
    · exact Finset.mem_union_left V (hpU a ha (Finsupp.mem_support_iff.mpr hai))

lemma isMultiaffine_eq_sum_powerset [DecidableEq ι] {U : Finset ι} {p : MvPolynomial ι ℝ}
    (hpM : IsMultiaffine p) (hpU : SupportedOn U p) :
    p = ∑ S ∈ U.powerset, monomial (monOfSet S) (p.coeff (monOfSet S)) := by
  classical
  ext d
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ p.support
  · have hsub : d.support ⊆ U := hpU d hd
    have hdeq : d = monOfSet d.support := eq_monOfSet_of_le_one (hpM d hd)
    rw [Finset.sum_eq_single d.support]
    · simp [← hdeq]
    · intro S _ hS
      rw [if_neg]
      intro heq
      apply hS
      exact monOfSet_injective (heq.trans hdeq)
    · intro hnot
      exact absurd (Finset.mem_powerset.mpr hsub) hnot
  · rw [MvPolynomial.notMem_support_iff.mp hd]
    symm
    apply Finset.sum_eq_zero
    intro S _
    split_ifs with h
    · rw [h]
      exact MvPolynomial.notMem_support_iff.mp hd
    · rfl

lemma isMultiaffine_eq_sum [Fintype ι] [DecidableEq ι] {p : MvPolynomial ι ℝ}
    (hp : IsMultiaffine p) :
    p = ∑ S : Finset ι, monomial (monOfSet S) (p.coeff (monOfSet S)) := by
  have h := isMultiaffine_eq_sum_powerset (U := Finset.univ) hp (fun _ _ => Finset.subset_univ _)
  simpa using h

/-- Reversal linear map relative to a variable set `U`, sending `∏_{i ∈ S} X i` (`S ⊆ U`)
to `∏_{i ∈ U \ S} X i`. -/
noncomputable def revOn [DecidableEq ι] (U : Finset ι) :
    MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ where
  toFun p := ∑ S ∈ U.powerset, monomial (monOfSet (U \ S)) (p.coeff (monOfSet S))
  map_add' p q := by
    simp only [MvPolynomial.coeff_add, map_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← smul_eq_mul, MvPolynomial.smul_monomial]

/-- Full reversal map on all variables `Finset.univ`. -/
noncomputable def rev [Fintype ι] [DecidableEq ι] :
    MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ :=
  revOn Finset.univ

lemma revOn_monomial_monOfSet [DecidableEq ι] {U S : Finset ι} (hSU : S ⊆ U) (c : ℝ) :
    revOn U (monomial (monOfSet S) c) = monomial (monOfSet (U \ S)) c := by
  classical
  simp only [revOn, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hT
    rw [if_neg (fun h => hT (monOfSet_injective h).symm)]
    simp
  · intro hnot
    exact absurd (Finset.mem_powerset.mpr hSU) hnot

lemma revOn_mul_of_disjoint [DecidableEq ι] {U V : Finset ι} (hUV : Disjoint U V)
    {p q : MvPolynomial ι ℝ} (hpM : IsMultiaffine p) (hpU : SupportedOn U p)
    (hqM : IsMultiaffine q) (hqV : SupportedOn V q) :
    revOn (U ∪ V) (p * q) = revOn U p * revOn V q := by
  classical
  conv_lhs => rw [isMultiaffine_eq_sum_powerset hpM hpU, isMultiaffine_eq_sum_powerset hqM hqV]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum, MvPolynomial.monomial_mul]
  conv_rhs => simp only [revOn, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hSU : S ⊆ U := Finset.mem_powerset.mp hS
  have hTV : T ⊆ V := Finset.mem_powerset.mp hT
  have hST : Disjoint S T := Disjoint.mono hSU hTV hUV
  rw [← monOfSet_union_of_disjoint hST,
    revOn_monomial_monOfSet (Finset.union_subset_union hSU hTV), MvPolynomial.monomial_mul]
  have hUSVT : Disjoint (U \ S) (V \ T) :=
    Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hUV
  rw [← monOfSet_union_of_disjoint hUSVT]
  have hset : (U ∪ V) \ (S ∪ T) = (U \ S) ∪ (V \ T) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hiU | hiV, hnot⟩
      · left; exact ⟨hiU, fun h => hnot (Or.inl h)⟩
      · right; exact ⟨hiV, fun h => hnot (Or.inr h)⟩
    · rintro (⟨hiU, hiS⟩ | ⟨hiV, hiT⟩)
      · refine ⟨Or.inl hiU, ?_⟩
        rintro (h | h)
        · exact hiS h
        · exact Finset.disjoint_left.mp hUV hiU (hTV h)
      · refine ⟨Or.inr hiV, ?_⟩
        rintro (h | h)
        · exact Finset.disjoint_left.mp hUV (hSU h) hiV
        · exact hiT h
  rw [hset]

lemma revOn_prod_of_disjoint [DecidableEq ι] {α : Type*} [DecidableEq α] (s : Finset α)
    (U : α → Finset ι) (p : α → MvPolynomial ι ℝ)
    (hdisj : Set.PairwiseDisjoint (s : Set α) U)
    (hM : ∀ a ∈ s, IsMultiaffine (p a))
    (hU : ∀ a ∈ s, SupportedOn (U a) (p a)) :
    IsMultiaffine (∏ a ∈ s, p a) ∧ SupportedOn (s.biUnion U) (∏ a ∈ s, p a) ∧
      revOn (s.biUnion U) (∏ a ∈ s, p a) = ∏ a ∈ s, revOn (U a) (p a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_, ?_⟩
    · simpa using isMultiaffine_C (1 : ℝ)
    · simpa using supportedOn_C ∅ (1 : ℝ)
    · simp only [Finset.biUnion_empty, Finset.prod_empty]
      have h1 : (1 : MvPolynomial ι ℝ) = monomial (monOfSet ∅) 1 := by simp [monOfSet_empty]
      rw [h1, revOn_monomial_monOfSet (Finset.Subset.refl ∅)]
      simp [monOfSet_empty]
  | @insert a s ha ih =>
    have hdisj_s : Set.PairwiseDisjoint (s : Set α) U :=
      hdisj.subset (Finset.subset_insert a s)
    obtain ⟨ihM, ihU, ihRev⟩ := ih hdisj_s
      (fun b hb => hM b (Finset.mem_insert_of_mem hb))
      (fun b hb => hU b (Finset.mem_insert_of_mem hb))
    have hda : Disjoint (U a) (s.biUnion U) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    have haM := hM a (Finset.mem_insert_self a s)
    have haU := hU a (Finset.mem_insert_self a s)
    rw [Finset.biUnion_insert, Finset.prod_insert ha, Finset.prod_insert ha]
    have hmul := isMultiaffine_mul_of_disjoint hda haM haU ihM ihU
    refine ⟨hmul.1, hmul.2, ?_⟩
    rw [revOn_mul_of_disjoint hda haM haU ihM ihU, ihRev]

lemma rev_coeff_monOfSet [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι ℝ) (S : Finset ι) :
    (rev p).coeff (monOfSet S) = p.coeff (monOfSet Sᶜ) := by
  classical
  simp only [rev, revOn, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single Sᶜ]
  · simp
  · intro T _ hT
    rw [if_neg]
    intro heq
    apply hT
    have hset : Finset.univ \ T = S := monOfSet_injective heq
    have : Tᶜ = S := by simpa [Finset.sdiff_eq_inter_compl] using hset
    rw [← this, compl_compl]
  · intro hnot
    exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) hnot

lemma isMultiaffine_rev [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι ℝ) :
    IsMultiaffine (rev p) := by
  classical
  simp only [rev, revOn, LinearMap.coe_mk, AddHom.coe_mk]
  exact isMultiaffine_sum _ _ fun S _ => isMultiaffine_monomial_monOfSet _ _

/-- The affine involution `X i ↦ C (t i) - X i`. -/
noncomputable def substT (t : ι → ℝ) : MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial ι ℝ :=
  MvPolynomial.aeval (fun i => C (t i) - X i)

lemma substT_X (t : ι → ℝ) (i : ι) : substT t (X i) = C (t i) - X i := by
  simp [substT]

lemma substT_C (t : ι → ℝ) (c : ℝ) : substT t (C c) = C c := by
  simp [substT]

lemma substT_involutive (t : ι → ℝ) (p : MvPolynomial ι ℝ) :
    substT t (substT t p) = p := by
  have h : (substT t).comp (substT t) = AlgHom.id ℝ (MvPolynomial ι ℝ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [substT]
  exact AlgHom.congr_fun h p

lemma isMultiaffine_prod_linear [DecidableEq ι] (t : ι → ℝ) (S : Finset ι) :
    IsMultiaffine (∏ i ∈ S, (C (t i) - X i)) ∧
      SupportedOn S (∏ i ∈ S, (C (t i) - X i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨by simpa using isMultiaffine_C (1 : ℝ), by simpa using supportedOn_C ∅ (1 : ℝ)⟩
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ← Finset.singleton_union]
    have hdisj : Disjoint {a} s := Finset.disjoint_singleton_left.mpr ha
    have haM : IsMultiaffine (C (t a) - X a) :=
      isMultiaffine_sub (isMultiaffine_C _) (isMultiaffine_X a)
    have haU : SupportedOn {a} (C (t a) - X a) :=
      supportedOn_sub (supportedOn_C _ _) (supportedOn_X (Finset.mem_singleton_self a))
    exact isMultiaffine_mul_of_disjoint hdisj haM haU ih.1 ih.2

lemma isMultiaffine_substT [Fintype ι] [DecidableEq ι] (t : ι → ℝ)
    {p : MvPolynomial ι ℝ} (hp : IsMultiaffine p) :
    IsMultiaffine (substT t p) := by
  classical
  rw [isMultiaffine_eq_sum hp]
  rw [map_sum]
  refine isMultiaffine_sum _ _ fun S _ => ?_
  have hmon : monomial (monOfSet S) (p.coeff (monOfSet S)) =
      C (p.coeff (monOfSet S)) * ∏ i ∈ S, X i := by
    rw [← monomial_monOfSet, C_mul_monomial, mul_one]
  rw [hmon, map_mul, substT_C, map_prod]
  simp_rw [substT_X]
  rw [← smul_eq_C_mul]
  exact isMultiaffine_smul _ (isMultiaffine_prod_linear t S).1

lemma revOn_pair_linear [DecidableEq ι] {a b : ι} (hab : a ≠ b) (c : ℝ) :
    revOn {a, b} (C c - X a + X b) = C c * X a * X b + X a - X b := by
  have hC : C c = monomial (monOfSet (∅ : Finset ι)) c := by
    rw [monOfSet_empty, C_apply]
  have hXa : (X a : MvPolynomial ι ℝ) = monomial (monOfSet {a}) 1 := by simp [monOfSet, X]
  have hXb : (X b : MvPolynomial ι ℝ) = monomial (monOfSet {b}) 1 := by simp [monOfSet, X]
  rw [map_add, map_sub]
  conv_lhs => rw [hC, hXa, hXb]
  rw [revOn_monomial_monOfSet (Finset.empty_subset _),
    revOn_monomial_monOfSet (by simp),
    revOn_monomial_monOfSet (by simp)]
  have h1 : ({a, b} : Finset ι) \ ∅ = {a, b} := by simp
  have h2 : ({a, b} : Finset ι) \ {a} = {b} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · exact absurd rfl h
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, hab.symm⟩
  have h3 : ({a, b} : Finset ι) \ {b} = {a} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · exact absurd rfl h
    · rintro rfl
      exact ⟨Or.inl rfl, hab⟩
  rw [h1, h2, h3]
  have h12 : monomial (monOfSet ({a, b} : Finset ι)) c = C c * X a * X b := by
    rw [← mul_one c, ← C_mul_monomial, monomial_monOfSet, Finset.prod_pair hab, mul_one, mul_assoc]
  rw [h12, ← hXa, ← hXb]
  ring

end Multiaffine

/-! ### Step 2: Explicit interleaved determinant `D ∈ W_n` and its properties -/

section MainProof

variable (n : ℕ)

/-- Even index `2 * k` in `Fin (2 * n)`. -/
def evenIdx (k : Fin n) : Fin (2 * n) := ⟨2 * k.val, by omega⟩

/-- Odd index `2 * k + 1` in `Fin (2 * n)`. -/
def oddIdx (k : Fin n) : Fin (2 * n) := ⟨2 * k.val + 1, by omega⟩

lemma evenIdx_ne_oddIdx (k : Fin n) : evenIdx n k ≠ oddIdx n k := by
  intro h
  have := congrArg Fin.val h
  simp [evenIdx, oddIdx] at this

/-- Equivalence `Fin n × Fin 2 ≃ Fin (2 * n)` sending `(k, 0) ↦ 2k`, `(k, 1) ↦ 2k + 1`. -/
def pairEquiv : Fin n × Fin 2 ≃ Fin (2 * n) where
  toFun p := if p.2 = 0 then evenIdx n p.1 else oddIdx n p.1
  invFun j := (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩)
  left_inv := by
    rintro ⟨k, b⟩
    fin_cases b
    · ext <;> simp [evenIdx]
    · ext
      · simp [oddIdx]; omega
      · simp [oddIdx]
  right_inv := by
    intro j
    ext
    dsimp only
    by_cases h : j.val % 2 = 0
    · have h0 : (⟨j.val % 2, by omega⟩ : Fin 2) = 0 := by ext; exact h
      simp [h0, evenIdx]; omega
    · have h1 : (⟨j.val % 2, by omega⟩ : Fin 2) ≠ 0 := by
        intro heq; exact h (congrArg Fin.val heq)
      simp [h1, oddIdx]; omega

lemma pairEquiv_zero (k : Fin n) : pairEquiv n (k, 0) = evenIdx n k := by
  simp [pairEquiv]

lemma pairEquiv_one (k : Fin n) : pairEquiv n (k, 1) = oddIdx n k := by
  simp [pairEquiv]

/-- Matching generator `∏ k, (X (σ (2k)) - X (σ (2k+1)))` in the `u`-variables. -/
noncomputable def mGen (σ : Equiv.Perm (Fin (2 * n))) : MvPolynomial (Fin (2 * n)) ℝ :=
  ∏ k : Fin n, (X (σ (evenIdx n k)) - X (σ (oddIdx n k)))

/-- The subspace `W_n` spanned by matching products in the `u`-variables. -/
noncomputable def WSub : Submodule ℝ (MvPolynomial (Fin (2 * n)) ℝ) :=
  Submodule.span ℝ {q | ∃ σ : Equiv.Perm (Fin (2 * n)), q = mGen n σ}

/-- The composite linear map `Φ = rev ∘ substT t` taking `u`-polynomials to `x`-polynomials. -/
noncomputable def phiMap (t : Fin (2 * n) → ℝ) :
    MvPolynomial (Fin (2 * n)) ℝ →ₗ[ℝ] MvPolynomial (Fin (2 * n)) ℝ :=
  rev.comp (substT t).toLinearMap

lemma substT_mGen (t : Fin (2 * n) → ℝ) (σ : Equiv.Perm (Fin (2 * n))) :
    substT t (mGen n σ) =
      ∏ k : Fin n, (C (t (σ (evenIdx n k)) - t (σ (oddIdx n k))) -
        X (σ (evenIdx n k)) + X (σ (oddIdx n k))) := by
  simp only [mGen, map_prod, map_sub, substT_X]
  refine Finset.prod_congr rfl fun k _ => ?_
  ring

lemma phiMap_mGen (t : Fin (2 * n) → ℝ) (σ : Equiv.Perm (Fin (2 * n))) :
    phiMap n t (mGen n σ) =
      ∏ k : Fin n, (C (t (σ (evenIdx n k)) - t (σ (oddIdx n k))) *
        X (σ (evenIdx n k)) * X (σ (oddIdx n k)) +
        X (σ (evenIdx n k)) - X (σ (oddIdx n k))) := by
  simp only [phiMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply, substT_mGen]
  let U : Fin n → Finset (Fin (2 * n)) := fun k => {σ (evenIdx n k), σ (oddIdx n k)}
  let p : Fin n → MvPolynomial (Fin (2 * n)) ℝ := fun k =>
    C (t (σ (evenIdx n k)) - t (σ (oddIdx n k))) - X (σ (evenIdx n k)) + X (σ (oddIdx n k))
  have hbi : (Finset.univ : Finset (Fin n)).biUnion U = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, U,
      Finset.mem_insert, Finset.mem_singleton]
    let j := σ.symm i
    refine ⟨⟨j.val / 2, by omega⟩, ?_⟩
    by_cases h : j.val % 2 = 0
    · left
      have hj : evenIdx n ⟨j.val / 2, by omega⟩ = j := by ext; simp [evenIdx]; omega
      rw [hj, Equiv.apply_symm_apply]
    · right
      have hj : oddIdx n ⟨j.val / 2, by omega⟩ = j := by ext; simp [oddIdx]; omega
      rw [hj, Equiv.apply_symm_apply]
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n)) U := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hi₁ hi₂
    apply hne
    ext
    rcases hi₁ with rfl | rfl <;> rcases hi₂ with h | h
    · have := congrArg Fin.val (σ.injective h); simp [evenIdx] at this; omega
    · have := congrArg Fin.val (σ.injective h); simp [evenIdx, oddIdx] at this; omega
    · have := congrArg Fin.val (σ.injective h); simp [evenIdx, oddIdx] at this; omega
    · have := congrArg Fin.val (σ.injective h); simp [oddIdx] at this; omega
  have hM : ∀ k ∈ (Finset.univ : Finset (Fin n)), IsMultiaffine (p k) := fun k _ =>
    isMultiaffine_add (isMultiaffine_sub (isMultiaffine_C _) (isMultiaffine_X _))
      (isMultiaffine_X _)
  have hU : ∀ k ∈ (Finset.univ : Finset (Fin n)), SupportedOn (U k) (p k) := fun k _ =>
    supportedOn_add
      (supportedOn_sub (supportedOn_C _ _) (supportedOn_X (by simp [U])))
      (supportedOn_X (by simp [U]))
  have hrev := (revOn_prod_of_disjoint Finset.univ U p hdisj hM hU).2.2
  rw [hbi] at hrev
  change rev (∏ k : Fin n, p k) = _
  rw [rev, hrev]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hab : σ (evenIdx n k) ≠ σ (oddIdx n k) := fun h =>
    evenIdx_ne_oddIdx n k (σ.injective h)
  exact revOn_pair_linear hab _

lemma isMultiaffine_mGen (σ : Equiv.Perm (Fin (2 * n))) : IsMultiaffine (mGen n σ) := by
  let U : Fin n → Finset (Fin (2 * n)) := fun k => {σ (evenIdx n k), σ (oddIdx n k)}
  let p : Fin n → MvPolynomial (Fin (2 * n)) ℝ := fun k =>
    X (σ (evenIdx n k)) - X (σ (oddIdx n k))
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n)) U := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hi₁ hi₂
    apply hne; ext
    rcases hi₁ with rfl | rfl <;> rcases hi₂ with h | h
    · have := congrArg Fin.val (σ.injective h); simp [evenIdx] at this; omega
    · have := congrArg Fin.val (σ.injective h); simp [evenIdx, oddIdx] at this; omega
    · have := congrArg Fin.val (σ.injective h); simp [evenIdx, oddIdx] at this; omega
    · have := congrArg Fin.val (σ.injective h); simp [oddIdx] at this; omega
  exact (revOn_prod_of_disjoint Finset.univ U p hdisj
    (fun k _ => isMultiaffine_sub (isMultiaffine_X _) (isMultiaffine_X _))
    (fun k _ => supportedOn_sub (supportedOn_X (by simp [U]))
      (supportedOn_X (by simp [U])))).1

lemma isMultiaffine_of_mem_WSub {q : MvPolynomial (Fin (2 * n)) ℝ} (hq : q ∈ WSub n) :
    IsMultiaffine q := by
  refine Submodule.span_induction ?_ isMultiaffine_zero
    (fun _ _ _ _ ha hb => isMultiaffine_add ha hb)
    (fun c _ _ ha => isMultiaffine_smul c ha) hq
  rintro _ ⟨σ, rfl⟩
  exact isMultiaffine_mGen n σ

lemma totalDegree_substT_mGen_le (t : Fin (2 * n) → ℝ) (σ : Equiv.Perm (Fin (2 * n))) :
    (substT t (mGen n σ)).totalDegree ≤ n := by
  rw [substT_mGen]
  calc (∏ k : Fin n, (C (t (σ (evenIdx n k)) - t (σ (oddIdx n k))) -
          X (σ (evenIdx n k)) + X (σ (oddIdx n k)))).totalDegree
      ≤ ∑ k : Fin n, (C (t (σ (evenIdx n k)) - t (σ (oddIdx n k))) -
          X (σ (evenIdx n k)) + X (σ (oddIdx n k))).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _k : Fin n, 1 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : (C (t (σ (evenIdx n k)) - t (σ (oddIdx n k))) :
            MvPolynomial (Fin (2 * n)) ℝ).totalDegree ≤ 1 := by
          rw [MvPolynomial.totalDegree_C]; omega
        have h2 : (X (σ (evenIdx n k)) : MvPolynomial (Fin (2 * n)) ℝ).totalDegree ≤ 1 := by
          rw [MvPolynomial.totalDegree_X]
        have h3 : (X (σ (oddIdx n k)) : MvPolynomial (Fin (2 * n)) ℝ).totalDegree ≤ 1 := by
          rw [MvPolynomial.totalDegree_X]
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le ((MvPolynomial.totalDegree_sub _ _).trans (max_le h1 h2)) h3)
    _ = n := by simp

lemma totalDegree_substT_le_of_mem_WSub (t : Fin (2 * n) → ℝ)
    {q : MvPolynomial (Fin (2 * n)) ℝ} (hq : q ∈ WSub n) :
    (substT t q).totalDegree ≤ n := by
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hq
  · rintro _ ⟨σ, rfl⟩
    exact totalDegree_substT_mGen_le n t σ
  · intro x y _ _ hx hy
    rw [map_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le hx hy)
  · intro c x _ hx
    rw [map_smul]
    exact (MvPolynomial.totalDegree_smul_le c _).trans hx

/-- The `2n × 2n` matrix `M_u` with even columns `t_i^k` and odd columns `u_i t_i^k`. -/
noncomputable def matrixU (t : Fin (2 * n) → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) (MvPolynomial (Fin (2 * n)) ℝ) :=
  fun i j =>
    if j.val % 2 = 0 then C (t i ^ (j.val / 2)) else X i * C (t i ^ (j.val / 2))

/-- The explicit determinant `D = det M_u`. -/
noncomputable def detPoly (t : Fin (2 * n) → ℝ) : MvPolynomial (Fin (2 * n)) ℝ :=
  (matrixU n t).det

/-- Swap `0` and `1` in `Fin 2` if `b = true`. -/
def swapBit (b : Bool) : Equiv.Perm (Fin 2) :=
  if b then Equiv.swap 0 1 else 1

/-- Involution on `Fin n × Fin 2` flipping the second bit at `k` when `ε k = true`. -/
def swapProd (ε : Fin n → Bool) : Equiv.Perm (Fin n × Fin 2) where
  toFun p := (p.1, swapBit (ε p.1) p.2)
  invFun p := (p.1, swapBit (ε p.1) p.2)
  left_inv := by
    rintro ⟨k, b⟩
    ext
    · rfl
    · dsimp only
      by_cases h : ε k <;> simp [h, swapBit]
  right_inv := by
    rintro ⟨k, b⟩
    ext
    · rfl
    · dsimp only
      by_cases h : ε k <;> simp [h, swapBit]

/-- Involution on `Fin (2 * n)` swapping `2k` and `2k+1` wherever `ε k = true`. -/
def swapPerm (ε : Fin n → Bool) : Equiv.Perm (Fin (2 * n)) :=
  (pairEquiv n).symm.trans ((swapProd n ε).trans (pairEquiv n))

lemma swapPerm_evenIdx (ε : Fin n → Bool) (k : Fin n) :
    swapPerm n ε (evenIdx n k) = if ε k then oddIdx n k else evenIdx n k := by
  have h0 : (pairEquiv n).symm (evenIdx n k) = (k, 0) := by
    rw [← pairEquiv_zero n k, Equiv.symm_apply_apply]
  simp only [swapPerm, Equiv.trans_apply, h0, swapProd, Equiv.coe_fn_mk]
  by_cases h : ε k
  · simp [h, swapBit, pairEquiv_one]
  · simp [h, swapBit, pairEquiv_zero]

lemma swapPerm_oddIdx (ε : Fin n → Bool) (k : Fin n) :
    swapPerm n ε (oddIdx n k) = if ε k then evenIdx n k else oddIdx n k := by
  have h1 : (pairEquiv n).symm (oddIdx n k) = (k, 1) := by
    rw [← pairEquiv_one n k, Equiv.symm_apply_apply]
  simp only [swapPerm, Equiv.trans_apply, h1, swapProd, Equiv.coe_fn_mk]
  by_cases h : ε k
  · simp [h, swapBit, pairEquiv_zero]
  · simp [h, swapBit, pairEquiv_one]

lemma swapPerm_sign (ε : Fin n → Bool) :
    (Equiv.Perm.sign (swapPerm n ε) : ℤ) = ∏ k : Fin n, if ε k then (-1 : ℤ) else 1 := by
  classical
  have key : ∀ m (ε : Fin n → Bool),
      (Finset.univ.filter (fun k => ε k = true)).card = m →
      (Equiv.Perm.sign (swapPerm n ε) : ℤ) = ∏ k : Fin n, if ε k then (-1 : ℤ) else 1 := by
    intro m
    induction m with
    | zero =>
      intro ε hcard
      have hall : ∀ k, ε k = false := by
        intro k
        by_contra h
        have htrue : ε k = true := by cases h' : ε k <;> simp_all
        have hmem : k ∈ Finset.univ.filter (fun k => ε k = true) := by simp [htrue]
        have hpos := Finset.card_pos.mpr ⟨k, hmem⟩
        omega
      have h1 : swapPerm n ε = 1 := by
        apply Equiv.ext
        intro j
        obtain ⟨⟨k, b⟩, rfl⟩ := (pairEquiv n).surjective j
        fin_cases b
        · simp only [Fin.zero_eta, pairEquiv_zero, Equiv.Perm.coe_one, id_eq]
          simp [swapPerm_evenIdx, hall k]
        · simp only [Fin.mk_one, pairEquiv_one, Equiv.Perm.coe_one, id_eq]
          simp [swapPerm_oddIdx, hall k]
      simp [h1, hall]
    | succ m ih =>
      intro ε hcard
      have hne : (Finset.univ.filter (fun k => ε k = true)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨k₀, hk₀⟩ := hne
      have hk₀_true : ε k₀ = true := (Finset.mem_filter.mp hk₀).2
      let ε' := Function.update ε k₀ false
      have hcard' : (Finset.univ.filter (fun k => ε' k = true)).card = m := by
        have hfilt : Finset.univ.filter (fun k => ε' k = true) =
            (Finset.univ.filter (fun k => ε k = true)).erase k₀ := by
          ext k
          by_cases hk : k = k₀
          · subst hk; simp [ε']
          · simp [ε', hk]
        rw [hfilt, Finset.card_erase_of_mem hk₀, hcard]
        omega
      have hmul : swapPerm n ε = Equiv.swap (evenIdx n k₀) (oddIdx n k₀) * swapPerm n ε' := by
        apply Equiv.ext
        intro j
        obtain ⟨⟨k, b⟩, rfl⟩ := (pairEquiv n).surjective j
        by_cases hk : k = k₀
        · subst hk
          fin_cases b
          · simp only [Fin.zero_eta, pairEquiv_zero, Equiv.Perm.coe_mul, Function.comp_apply]
            simp [swapPerm_evenIdx, hk₀_true, ε']
          · simp only [Fin.mk_one, pairEquiv_one, Equiv.Perm.coe_mul, Function.comp_apply]
            simp [swapPerm_oddIdx, hk₀_true, ε']
        · have heq : ε' k = ε k := Function.update_of_ne hk false ε
          have hneE1 : evenIdx n k ≠ evenIdx n k₀ := by
            intro h; apply hk; ext; have := congrArg Fin.val h; simp [evenIdx] at this; omega
          have hneE2 : evenIdx n k ≠ oddIdx n k₀ := by
            intro h; have := congrArg Fin.val h; simp [evenIdx, oddIdx] at this; omega
          have hneO1 : oddIdx n k ≠ evenIdx n k₀ := by
            intro h; have := congrArg Fin.val h; simp [evenIdx, oddIdx] at this; omega
          have hneO2 : oddIdx n k ≠ oddIdx n k₀ := by
            intro h; apply hk; ext; have := congrArg Fin.val h; simp [oddIdx] at this; omega
          fin_cases b
          · simp only [Fin.zero_eta, pairEquiv_zero, Equiv.Perm.coe_mul, Function.comp_apply]
            rw [swapPerm_evenIdx, swapPerm_evenIdx, heq]
            by_cases hε : ε k
            · simp [hε, Equiv.swap_apply_of_ne_of_ne hneO1 hneO2]
            · simp [hε, Equiv.swap_apply_of_ne_of_ne hneE1 hneE2]
          · simp only [Fin.mk_one, pairEquiv_one, Equiv.Perm.coe_mul, Function.comp_apply]
            rw [swapPerm_oddIdx, swapPerm_oddIdx, heq]
            by_cases hε : ε k
            · simp [hε, Equiv.swap_apply_of_ne_of_ne hneE1 hneE2]
            · simp [hε, Equiv.swap_apply_of_ne_of_ne hneO1 hneO2]
      rw [hmul, map_mul, Equiv.Perm.sign_swap (evenIdx_ne_oddIdx n k₀)]
      simp only [Units.val_mul, Units.val_neg, Units.val_one, ih ε' hcard']
      rw [← Finset.mul_prod_erase Finset.univ (fun k => if ε' k then (-1 : ℤ) else 1)
          (Finset.mem_univ k₀),
        ← Finset.mul_prod_erase Finset.univ (fun k => if ε k then (-1 : ℤ) else 1)
          (Finset.mem_univ k₀)]
      simp only [hk₀_true, ↓reduceIte, ε', Function.update_self, Bool.false_eq_true, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ k₀ := Finset.ne_of_mem_erase hk
      simp [Function.update_of_ne hne]
  exact key _ ε rfl

lemma detPoly_term_eq (t : Fin (2 * n) → ℝ)
    (σ : Equiv.Perm (Fin (2 * n))) (ε : Fin n → Bool) :
    Equiv.Perm.sign (σ * swapPerm n ε) •
      ∏ j : Fin (2 * n), matrixU n t ((σ * swapPerm n ε) j) j =
    (((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ k : Fin n, (t (σ (evenIdx n k)) ^ k.val * t (σ (oddIdx n k)) ^ k.val)) •
      ∏ k : Fin n,
        (if ε k then - X (σ (evenIdx n k)) else (X (σ (oddIdx n k)) :
          MvPolynomial (Fin (2 * n)) ℝ)) := by
  have hpair : ∏ j : Fin (2 * n), matrixU n t ((σ * swapPerm n ε) j) j =
      ∏ k : Fin n,
        (matrixU n t (σ (swapPerm n ε (evenIdx n k))) (evenIdx n k) *
         matrixU n t (σ (swapPerm n ε (oddIdx n k))) (oddIdx n k)) := by
    rw [← (pairEquiv n).prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fin.prod_univ_two]
    simp [pairEquiv_zero, pairEquiv_one]
  rw [hpair, map_mul, Units.smul_def, Units.val_mul, mul_smul, swapPerm_sign]
  have hfactor : ∀ k : Fin n,
      matrixU n t (σ (swapPerm n ε (evenIdx n k))) (evenIdx n k) *
        matrixU n t (σ (swapPerm n ε (oddIdx n k))) (oddIdx n k) =
      C (t (σ (evenIdx n k)) ^ k.val * t (σ (oddIdx n k)) ^ k.val) *
        (if ε k then X (σ (evenIdx n k)) else X (σ (oddIdx n k))) := by
    intro k
    have he : (evenIdx n k).val % 2 = 0 := by simp [evenIdx]
    have hed : (evenIdx n k).val / 2 = k.val := by simp [evenIdx]
    have ho : (oddIdx n k).val % 2 ≠ 0 := by simp [oddIdx]
    have hod : (oddIdx n k).val / 2 = k.val := by simp [oddIdx]; omega
    rw [swapPerm_evenIdx, swapPerm_oddIdx]
    by_cases hε : ε k = true
    · simp only [hε, ↓reduceIte, matrixU, he, hed, ho, hod, map_mul]
      ring
    · have hεf : ε k = false := Bool.eq_false_iff.mpr hε
      simp only [hεf, Bool.false_eq_true, ↓reduceIte, matrixU, he, hed, ho, hod,
        map_mul]
      ring
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, ← map_prod]
  rw [zsmul_eq_mul, zsmul_eq_mul, smul_eq_C_mul, map_mul, Int.cast_prod]
  have hcast_sign : (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin (2 * n)) ℝ)) =
      C ((Equiv.Perm.sign σ : ℤ) : ℝ) := by simp
  rw [hcast_sign]
  have hsign_prod :
      (∏ k : Fin n, Int.cast (R := MvPolynomial (Fin (2 * n)) ℝ)
          (if ε k then (-1 : ℤ) else 1)) *
        ∏ k : Fin n, (if ε k then X (σ (evenIdx n k)) else X (σ (oddIdx n k))) =
      ∏ k : Fin n,
        (if ε k then - X (σ (evenIdx n k)) else X (σ (oddIdx n k))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hε : ε k <;> simp [hε]
  have hrearr : ∀ x y z w : MvPolynomial (Fin (2 * n)) ℝ,
      x * (y * (z * w)) = (x * z) * (y * w) := fun _ _ _ _ => by ring
  rw [hrearr, hsign_prod]

lemma sum_bool_prod_eq {R : Type*} [CommRing R] (f g : Fin n → R) :
    ∑ ε : Fin n → Bool, ∏ k : Fin n, (if ε k = true then f k else g k) =
      ∏ k : Fin n, (f k + g k) := by
  have h1 : ∏ k : Fin n, ∑ b : Bool, (if b = true then f k else g k) =
      ∑ ε : Fin n → Bool, ∏ k : Fin n, (if ε k = true then f k else g k) :=
    Fintype.prod_sum (fun k b => if b = true then f k else g k)
  rw [← h1]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp

lemma detPoly_mem_WSub (t : Fin (2 * n) → ℝ) : detPoly n t ∈ WSub n := by
  have hsum : ((2 : ℝ) ^ n) • detPoly n t ∈ WSub n := by
    have hcard : ((2 : ℝ) ^ n) • detPoly n t = ∑ _ε : Fin n → Bool, detPoly n t := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat]
    rw [hcard]
    have hstep : ∑ _ε : Fin n → Bool, detPoly n t =
        ∑ σ : Equiv.Perm (Fin (2 * n)),
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ n *
            ∏ k : Fin n, (t (σ (evenIdx n k)) ^ k.val * t (σ (oddIdx n k)) ^ k.val)) •
            mGen n σ := by
      calc ∑ _ε : Fin n → Bool, detPoly n t
          = ∑ ε : Fin n → Bool, ∑ σ : Equiv.Perm (Fin (2 * n)),
              Equiv.Perm.sign (σ * swapPerm n ε) •
                ∏ j : Fin (2 * n), matrixU n t ((σ * swapPerm n ε) j) j := by
            refine Finset.sum_congr rfl fun ε _ => ?_
            rw [detPoly, Matrix.det_apply]
            exact (Fintype.sum_equiv (Equiv.mulRight (swapPerm n ε)) _ _ (fun _ => rfl)).symm
        _ = ∑ σ : Equiv.Perm (Fin (2 * n)), ∑ ε : Fin n → Bool,
              Equiv.Perm.sign (σ * swapPerm n ε) •
                ∏ j : Fin (2 * n), matrixU n t ((σ * swapPerm n ε) j) j :=
            Finset.sum_comm
        _ = ∑ σ : Equiv.Perm (Fin (2 * n)),
              (((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ n *
                ∏ k : Fin n, (t (σ (evenIdx n k)) ^ k.val * t (σ (oddIdx n k)) ^ k.val)) •
                mGen n σ := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            simp_rw [detPoly_term_eq, ← Finset.smul_sum]
            rw [sum_bool_prod_eq n (fun k => - X (σ (evenIdx n k)))
              (fun k => (X (σ (oddIdx n k)) : MvPolynomial (Fin (2 * n)) ℝ))]
            have hneg : ∏ k : Fin n, (- X (σ (evenIdx n k)) +
                (X (σ (oddIdx n k)) : MvPolynomial (Fin (2 * n)) ℝ)) =
                ((-1 : ℝ) ^ n) • mGen n σ := by
              have h2 : ∀ k : Fin n,
                  - X (σ (evenIdx n k)) + (X (σ (oddIdx n k)) : MvPolynomial (Fin (2 * n)) ℝ) =
                    (-1 : MvPolynomial (Fin (2 * n)) ℝ) *
                      (X (σ (evenIdx n k)) - X (σ (oddIdx n k))) := fun k => by ring
              simp_rw [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin]
              rw [smul_eq_C_mul]
              simp [mGen]
            rw [hneg, smul_smul]
            congr 1
            rw [mul_right_comm]
    rw [hstep]
    refine Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨σ, rfl⟩
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h := Submodule.smul_mem (WSub n) (((2 : ℝ) ^ n)⁻¹) hsum
  rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at h

/-! ### Step 2.2 & 2.3: Column operations, degree lower bound, and Vandermonde coefficient -/

/-- Lower-triangular unipotent matrix encoding column subtractions
`col (2k + 1) ← col (2k + 1) - col (2k + 2)` for `0 ≤ k < n - 1`. -/
noncomputable def transvU :
    Matrix (Fin (2 * n)) (Fin (2 * n)) (MvPolynomial (Fin (2 * n)) ℝ) :=
  fun l j =>
    if l = j then 1
    else if j.val % 2 = 1 ∧ l.val = j.val + 1 then -1
    else 0

/-- The `y`-matrix with last column taking only its constant part `t_i^n`. -/
noncomputable def matrixY0 (t : Fin (2 * n) → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) (MvPolynomial (Fin (2 * n)) ℝ) :=
  fun i j =>
    if j.val % 2 = 0 then C (t i ^ (j.val / 2))
    else if j.val + 1 < 2 * n then - X i * C (t i ^ (j.val / 2))
    else C (t i ^ n)

/-- The `y`-matrix with all odd columns pure degree `1`. -/
noncomputable def matrixY1 (t : Fin (2 * n) → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) (MvPolynomial (Fin (2 * n)) ℝ) :=
  fun i j =>
    if j.val % 2 = 0 then C (t i ^ (j.val / 2))
    else - X i * C (t i ^ (j.val / 2))

lemma substT_detPoly_eq_add (hn : 1 ≤ n) (t : Fin (2 * n) → ℝ) :
    substT t (detPoly n t) = (matrixY0 n t).det + (matrixY1 n t).det := by
  have hdet_tri : (transvU n).det = 1 := by
    have hlow : (transvU n).BlockTriangular OrderDual.toDual := by
      intro l j hlj
      have hlt : l.val < j.val := hlj
      have hne : l ≠ j := ne_of_lt hlj
      simp only [transvU, hne, ↓reduceIte]
      rw [if_neg]
      omega
    rw [Matrix.det_of_isLowerTriangular (transvU n) hlow]
    simp [transvU]
  have hmap : substT t (detPoly n t) = ((matrixU n t).map (substT t) * transvU n).det := by
    rw [detPoly]
    have h1 : (substT t).toRingHom (matrixU n t).det =
        ((substT t).toRingHom.mapMatrix (matrixU n t)).det :=
      RingHom.map_det (substT t).toRingHom (matrixU n t)
    change (substT t).toRingHom (matrixU n t).det = _
    rw [h1, Matrix.det_mul, hdet_tri, mul_one]
    rfl
  rw [hmap]
  let jLast : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  have hprod_entry : ∀ i j,
      ((matrixU n t).map (substT t) * transvU n) i j =
        if j = jLast then matrixY0 n t i jLast + matrixY1 n t i jLast
        else matrixY0 n t i j := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases heven : j.val % 2 = 0
    · have hjne : j ≠ jLast := by
        intro h; have := congrArg Fin.val h; simp [jLast] at this; omega
      rw [if_neg hjne, Finset.sum_eq_single j]
      · simp [transvU, matrixU, matrixY0, heven]
      · intro l _ hlj
        simp [transvU, hlj, heven]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    · have hodd : j.val % 2 = 1 := by omega
      by_cases hlt : j.val + 1 < 2 * n
      · have hjne : j ≠ jLast := by
          intro h; have := congrArg Fin.val h; simp [jLast] at this; omega
        let jNext : Fin (2 * n) := ⟨j.val + 1, hlt⟩
        have hne_next : jNext ≠ j := by
          intro h; have := congrArg Fin.val h; simp [jNext] at this
        rw [if_neg hjne]
        have hsum2 : ∑ l : Fin (2 * n),
              ((matrixU n t).map (substT t)) i l * transvU n l j =
            ((matrixU n t).map (substT t)) i j * transvU n j j +
              ((matrixU n t).map (substT t)) i jNext * transvU n jNext j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          congr 1
          rw [Finset.sum_eq_single jNext]
          · intro l hl hln
            have hlj : l ≠ j := Finset.ne_of_mem_erase hl
            have hval : l.val ≠ j.val + 1 := fun hv => hln (Fin.ext hv)
            simp [transvU, hlj, hval]
          · intro hnot
            exact absurd (Finset.mem_erase.mpr ⟨hne_next, Finset.mem_univ _⟩) hnot
        rw [hsum2]
        have heven_next : jNext.val % 2 = 0 := by simp [jNext]; omega
        have hdiv_next : jNext.val / 2 = j.val / 2 + 1 := by simp [jNext]; omega
        have hU_jj : transvU n j j = 1 := by simp [transvU]
        have hU_nj : transvU n jNext j = -1 := by simp [transvU, hne_next, hodd, jNext]
        have hMj : ((matrixU n t).map (substT t)) i j =
            (C (t i) - X i) * C (t i ^ (j.val / 2)) := by
          simp [Matrix.map_apply, matrixU, heven, substT_X]
        have hMn : ((matrixU n t).map (substT t)) i jNext =
            C (t i ^ (j.val / 2 + 1)) := by
          simp [Matrix.map_apply, matrixU, heven_next, hdiv_next]
        have hY0j : matrixY0 n t i j = - X i * C (t i ^ (j.val / 2)) := by
          simp [matrixY0, heven, hlt]
        rw [hU_jj, hU_nj, hMj, hMn, hY0j, pow_succ, map_mul]
        ring
      · have hjeq : j = jLast := by ext; simp [jLast]; omega
        rw [if_pos hjeq, Finset.sum_eq_single j]
        · have hjval : j.val = 2 * n - 1 := by omega
          have hdiv : j.val / 2 = n - 1 := by omega
          have hlast_even : jLast.val % 2 ≠ 0 := by simp [jLast]; omega
          have hlast_lt : ¬ jLast.val + 1 < 2 * n := by simp [jLast]; omega
          have hlast_div : jLast.val / 2 = n - 1 := by simp [jLast]; omega
          have hpow : t i * t i ^ (n - 1) = t i ^ n := by
            rw [← pow_succ']
            congr 1; omega
          simp only [Matrix.map_apply, matrixU, matrixY0, matrixY1, transvU, ↓reduceIte,
            heven, hlast_even, hlast_lt, hdiv, hlast_div, map_mul, substT_X, substT_C, mul_one]
          rw [sub_mul, ← map_mul, hpow]
          ring
        · intro l _ hlj
          have hval : l.val ≠ j.val + 1 := by omega
          simp [transvU, hlj, hval]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have heq_upd : (matrixU n t).map (substT t) * transvU n =
      (matrixY0 n t).updateCol jLast
        ((fun i => matrixY0 n t i jLast) + (fun i => matrixY1 n t i jLast)) := by
    ext i j
    rw [hprod_entry]
    by_cases h : j = jLast
    · subst h; simp [Matrix.updateCol_self]
    · simp [h]
  rw [heq_upd, Matrix.det_updateCol_add]
  have h0 : (matrixY0 n t).updateCol jLast (fun i => matrixY0 n t i jLast) = matrixY0 n t := by
    ext i j
    by_cases h : j = jLast
    · subst h; simp [Matrix.updateCol_self]
    · simp [Matrix.updateCol_ne h]
  have h1 : (matrixY0 n t).updateCol jLast (fun i => matrixY1 n t i jLast) = matrixY1 n t := by
    ext i j
    by_cases h : j = jLast
    · subst h; simp [Matrix.updateCol_self]
    · rw [Matrix.updateCol_ne h]
      have hlt : j.val + 1 < 2 * n := by
        have hne : j.val ≠ 2 * n - 1 := fun hv => h (Fin.ext hv)
        omega
      simp [matrixY0, matrixY1, hlt]
  rw [h0, h1]

/-- General homogeneity lemma: if columns in `J` are scalar multiples of `X i` and columns
outside `J` are constants, then every monomial in `M.det.support` is `monOfSet S` with
`S.card = J.card`. -/
lemma det_support_eq_monOfSet_card
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) (MvPolynomial (Fin (2 * n)) ℝ))
    (J : Finset (Fin (2 * n)))
    (hJ : ∀ j ∈ J, ∀ i, ∃ c : ℝ, M i j = C c * X i)
    (hJc : ∀ j ∉ J, ∀ i, ∃ c : ℝ, M i j = C c) :
    ∀ d ∈ M.det.support, ∃ S : Finset (Fin (2 * n)), d = monOfSet S ∧ S.card = J.card := by
  classical
  have hterm : ∀ σ : Equiv.Perm (Fin (2 * n)),
      ∃ c : ℝ, Equiv.Perm.sign σ • ∏ j : Fin (2 * n), M (σ j) j =
        monomial (monOfSet (J.image σ)) c := by
    intro σ
    choose c₁ hc₁ using fun j (hj : j ∈ J) => hJ j hj (σ j)
    choose c₂ hc₂ using fun j (hj : j ∉ J) => hJc j hj (σ j)
    have hsplit : ∏ j : Fin (2 * n), M (σ j) j =
        (∏ j ∈ J, M (σ j) j) * (∏ j ∈ Jᶜ, M (σ j) j) := by
      rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
    rw [hsplit]
    have hp1 : ∏ j ∈ J, M (σ j) j =
        C (∏ j ∈ J.attach, c₁ j.1 j.2) * ∏ j ∈ J, X (σ j) := by
      rw [← Finset.prod_attach J (fun j => M (σ j) j)]
      have : ∏ j ∈ J.attach, M (σ j.1) j.1 =
          ∏ j ∈ J.attach, (C (c₁ j.1 j.2) * X (σ j.1)) :=
        Finset.prod_congr rfl fun j _ => hc₁ j.1 j.2
      rw [this, Finset.prod_mul_distrib, ← map_prod, Finset.prod_attach J (fun j => X (σ j))]
    have hp2 : ∏ j ∈ Jᶜ, M (σ j) j =
        C (∏ j ∈ Jᶜ.attach, c₂ j.1 (Finset.mem_compl.mp j.2)) := by
      rw [← Finset.prod_attach Jᶜ (fun j => M (σ j) j)]
      have : ∏ j ∈ Jᶜ.attach, M (σ j.1) j.1 =
          ∏ j ∈ Jᶜ.attach, C (c₂ j.1 (Finset.mem_compl.mp j.2)) :=
        Finset.prod_congr rfl fun j _ => hc₂ j.1 (Finset.mem_compl.mp j.2)
      rw [this, ← map_prod]
    have hXprod : ∏ j ∈ J, X (σ j) = monomial (monOfSet (J.image σ)) (1 : ℝ) := by
      rw [monomial_monOfSet, Finset.prod_image (fun a _ b _ h => σ.injective h)]
    rw [hp1, hp2, hXprod]
    let a : ℝ := (Equiv.Perm.sign σ : ℤ)
    let b : ℝ := ∏ j ∈ J.attach, c₁ j.1 j.2
    let c : ℝ := ∏ j ∈ Jᶜ.attach, c₂ j.1 (Finset.mem_compl.mp j.2)
    refine ⟨a * b * c, ?_⟩
    rw [Units.smul_def, zsmul_eq_mul]
    have hcast : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin (2 * n)) ℝ) = C a := by
      simp [a]
    rw [hcast]
    change C a * (C b * monomial (monOfSet (J.image σ)) 1 * C c) =
      monomial (monOfSet (J.image σ)) (a * b * c)
    rw [← mul_one (a * b * c), ← C_mul_monomial, map_mul, map_mul]
    ring
  intro d hd
  rw [Matrix.det_apply] at hd
  have hmem := MvPolynomial.support_sum hd
  rw [Finset.mem_biUnion] at hmem
  obtain ⟨σ, _, hdσ⟩ := hmem
  obtain ⟨c, hc⟩ := hterm σ
  rw [hc] at hdσ
  have hdeq : d = monOfSet (J.image σ) := by
    have := MvPolynomial.support_monomial_subset hdσ
    simpa using this
  exact ⟨J.image σ, hdeq, Finset.card_image_of_injective J σ.injective⟩

/-- The `n - 1` indices `0, ..., n - 2`. -/
def setA0 : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun i : Fin (2 * n) => i.val < n - 1)

lemma card_setA0 (hn : 1 ≤ n) : (setA0 n).card = n - 1 := by
  let emb : Fin (n - 1) → Fin (2 * n) := fun k => ⟨k.val, by omega⟩
  have hemb : Function.Injective emb := fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have heq : setA0 n = Finset.univ.image emb := by
    ext i
    simp only [setA0, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨k, rfl⟩; exact k.isLt
  rw [heq, Finset.card_image_of_injective _ hemb]
  simp

lemma matrixY0_det_support (hn : 1 ≤ n) (t : Fin (2 * n) → ℝ) :
    ∀ d ∈ (matrixY0 n t).det.support,
      ∃ S : Finset (Fin (2 * n)), d = monOfSet S ∧ S.card = n - 1 := by
  let J : Finset (Fin (2 * n)) :=
    Finset.univ.filter (fun j : Fin (2 * n) => j.val % 2 = 1 ∧ j.val + 1 < 2 * n)
  have hJcard : J.card = n - 1 := by
    have heq : J = Finset.univ.image (fun k : Fin (n - 1) =>
        (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n))) := by
      ext j
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hodd, hlt⟩
        refine ⟨⟨j.val / 2, by omega⟩, ?_⟩
        ext; dsimp only; omega
      · rintro ⟨k, rfl⟩
        constructor <;> dsimp only <;> omega
    rw [heq, Finset.card_image_of_injective _ (fun a b h => by
      ext; have := congrArg Fin.val h; dsimp only at this; omega)]
    simp
  have h := det_support_eq_monOfSet_card n (matrixY0 n t) J
    (by
      intro j hj i
      obtain ⟨hodd, hlt⟩ := (Finset.mem_filter.mp hj).2
      have hev : j.val % 2 ≠ 0 := by omega
      refine ⟨-(t i ^ (j.val / 2)), ?_⟩
      simp only [matrixY0, hev, ↓reduceIte, hlt, map_neg]
      ring)
    (by
      intro j hj i
      by_cases hev : j.val % 2 = 0
      · exact ⟨t i ^ (j.val / 2), by simp [matrixY0, hev]⟩
      · have hnotlt : ¬ j.val + 1 < 2 * n := by
          intro hlt
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega, hlt⟩)
        exact ⟨t i ^ n, by simp [matrixY0, hev, hnotlt]⟩)
  simpa [hJcard] using h

lemma matrixY1_det_support (t : Fin (2 * n) → ℝ) :
    ∀ d ∈ (matrixY1 n t).det.support,
      ∃ S : Finset (Fin (2 * n)), d = monOfSet S ∧ S.card = n := by
  let J : Finset (Fin (2 * n)) :=
    Finset.univ.filter (fun j : Fin (2 * n) => j.val % 2 = 1)
  have hJcard : J.card = n := by
    have heq : J = Finset.univ.image (oddIdx n) := by
      ext j
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, oddIdx]
      constructor
      · intro hodd
        refine ⟨⟨j.val / 2, by omega⟩, ?_⟩
        ext; dsimp only; omega
      · rintro ⟨k, rfl⟩; dsimp only; omega
    rw [heq, Finset.card_image_of_injective _ (fun a b h => by
      ext; have := congrArg Fin.val h; simp [oddIdx] at this; omega)]
    simp
  have h := det_support_eq_monOfSet_card n (matrixY1 n t) J
    (by
      intro j hj i
      have hodd := (Finset.mem_filter.mp hj).2
      have hev : j.val % 2 ≠ 0 := by omega
      refine ⟨-(t i ^ (j.val / 2)), ?_⟩
      simp only [matrixY1, hev, ↓reduceIte, map_neg]
      ring)
    (by
      intro j hj i
      have hev : j.val % 2 = 0 := by
        by_contra h
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩)
      exact ⟨t i ^ (j.val / 2), by simp [matrixY1, hev]⟩)
  simpa [hJcard] using h

lemma substT_detPoly_support_card_ge (hn : 1 ≤ n) (t : Fin (2 * n) → ℝ)
    (S : Finset (Fin (2 * n))) (hS : (substT t (detPoly n t)).coeff (monOfSet S) ≠ 0) :
    n - 1 ≤ S.card := by
  have hd : monOfSet S ∈ (substT t (detPoly n t)).support := MvPolynomial.mem_support_iff.mpr hS
  rw [substT_detPoly_eq_add n hn t] at hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h0 | h1
  · obtain ⟨T, hT, hcard⟩ := matrixY0_det_support n hn t _ h0
    rw [monOfSet_injective hT, hcard]
  · obtain ⟨T, hT, hcard⟩ := matrixY1_det_support n t _ h1
    rw [monOfSet_injective hT, hcard]
    omega

/-- Row reindexing `Fin (n - 1) ⊕ Fin (n + 1) ≃ Fin (2 * n)`. -/
def rowEquiv (hn : 1 ≤ n) : Fin (n - 1) ⊕ Fin (n + 1) ≃ Fin (2 * n) where
  toFun
    | Sum.inl k => ⟨k.val, by omega⟩
    | Sum.inr k => ⟨n - 1 + k.val, by omega⟩
  invFun i :=
    if h : i.val < n - 1 then Sum.inl ⟨i.val, h⟩
    else Sum.inr ⟨i.val - (n - 1), by omega⟩
  left_inv := by
    rintro (k | k)
    · simp [k.isLt]
    · have hnot : ¬ n - 1 + k.val < n - 1 := by omega
      simp only [hnot, ↓reduceDIte, Sum.inr.injEq]
      ext; dsimp only; omega
  right_inv := by
    intro i
    by_cases h : i.val < n - 1
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext; dsimp only; omega

/-- Column reindexing `Fin (n - 1) ⊕ Fin (n + 1) ≃ Fin (2 * n)` putting the `n - 1`
linear odd columns first and the `n + 1` constant columns (powers `0, ..., n`) second. -/
def colEquiv (hn : 1 ≤ n) : Fin (n - 1) ⊕ Fin (n + 1) ≃ Fin (2 * n) where
  toFun
    | Sum.inl k => ⟨2 * k.val + 1, by omega⟩
    | Sum.inr k => if h : k.val < n then ⟨2 * k.val, by omega⟩ else ⟨2 * n - 1, by omega⟩
  invFun j :=
    if h : j.val % 2 = 0 then Sum.inr ⟨j.val / 2, by omega⟩
    else if h2 : j.val + 1 < 2 * n then Sum.inl ⟨j.val / 2, by omega⟩
    else Sum.inr ⟨n, by omega⟩
  left_inv := by
    rintro (k | k)
    · have h1 : ¬ (2 * k.val + 1) % 2 = 0 := by omega
      have h2 : (2 * k.val + 1) + 1 < 2 * n := by omega
      simp only [h1, ↓reduceDIte, h2, Sum.inl.injEq]
      ext; dsimp only; omega
    · by_cases hk : k.val < n
      · have h1 : (2 * k.val) % 2 = 0 := by omega
        simp only [hk, ↓reduceDIte, h1, Sum.inr.injEq]
        ext; dsimp only; omega
      · have h1 : ¬ (2 * n - 1) % 2 = 0 := by omega
        have h2 : ¬ (2 * n - 1) + 1 < 2 * n := by omega
        simp only [hk, ↓reduceDIte, h1, h2, Sum.inr.injEq]
        ext; dsimp only; omega
  right_inv := by
    intro j
    by_cases h : j.val % 2 = 0
    · have hlt : j.val / 2 < n := by omega
      simp only [h, ↓reduceDIte, hlt]
      ext; dsimp only; omega
    · by_cases h2 : j.val + 1 < 2 * n
      · simp only [h, ↓reduceDIte, h2]
        ext; dsimp only; omega
      · have hnot : ¬ n < n := by omega
        simp only [h, ↓reduceDIte, h2, hnot]
        ext; dsimp only; omega

lemma det_submatrix_ne_zero_iff {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix β β ℝ) (e₁ e₂ : α ≃ β) :
    (M.submatrix e₁ e₂).det ≠ 0 ↔ M.det ≠ 0 := by
  have hsub : M.submatrix e₁ e₂ = (M.submatrix id (e₁.symm.trans e₂)).submatrix e₁ e₁ := by
    ext i j; simp
  rw [hsub, Matrix.det_submatrix_equiv_self]
  have hperm : M.submatrix id (e₁.symm.trans e₂) =
      (M.transpose.submatrix (e₁.symm.trans e₂) id).transpose := by
    ext i j; simp
  rw [hperm, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose]
  have hsign : ((Equiv.Perm.sign (e₁.symm.trans e₂) : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast (Equiv.Perm.sign (e₁.symm.trans e₂)).ne_zero
  simp [hsign]

lemma substT_detPoly_coeff_A0_ne_zero (hn : 1 ≤ n) (t : Fin (2 * n) → ℝ)
    (ht : Function.Injective t) :
    (substT t (detPoly n t)).coeff (monOfSet (setA0 n)) ≠ 0 := by
  rw [substT_detPoly_eq_add n hn t, MvPolynomial.coeff_add]
  have hY1_zero : (matrixY1 n t).det.coeff (monOfSet (setA0 n)) = 0 := by
    by_contra hne
    have hmem : monOfSet (setA0 n) ∈ (matrixY1 n t).det.support :=
      MvPolynomial.mem_support_iff.mpr hne
    obtain ⟨S, hS, hcard⟩ := matrixY1_det_support n t _ hmem
    have := monOfSet_injective hS
    have hcard0 := card_setA0 n hn
    rw [this] at hcard0
    omega
  rw [hY1_zero, add_zero]
  -- Evaluate `matrixY0.det` at the indicator of `setA0`
  let ev : MvPolynomial (Fin (2 * n)) ℝ →+* ℝ :=
    MvPolynomial.eval (fun i => if i ∈ setA0 n then 1 else 0)
  have hev_eq : ev (matrixY0 n t).det = (matrixY0 n t).det.coeff (monOfSet (setA0 n)) := by
    have hM : IsMultiaffine (matrixY0 n t).det := by
      intro d hd i
      obtain ⟨S, rfl, _⟩ := matrixY0_det_support n hn t d hd
      rw [monOfSet_apply]; split_ifs <;> omega
    conv_lhs => rw [isMultiaffine_eq_sum hM]
    rw [map_sum]
    rw [Finset.sum_eq_single (setA0 n)]
    · have hmon : monomial (monOfSet (setA0 n)) ((matrixY0 n t).det.coeff (monOfSet (setA0 n))) =
          C ((matrixY0 n t).det.coeff (monOfSet (setA0 n))) * ∏ i ∈ setA0 n, X i := by
        rw [← monomial_monOfSet, C_mul_monomial, mul_one]
      rw [hmon, map_mul, map_prod]
      simp only [ev, MvPolynomial.eval_C, MvPolynomial.eval_X]
      have hprod1 : ∏ i ∈ setA0 n, (if i ∈ setA0 n then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [hi]
      rw [hprod1, mul_one]
    · intro S _ hSne
      by_cases hcoeff : (matrixY0 n t).det.coeff (monOfSet S) = 0
      · simp [hcoeff]
      · have hmem : monOfSet S ∈ (matrixY0 n t).det.support :=
          MvPolynomial.mem_support_iff.mpr hcoeff
        obtain ⟨T, hT, hTcard⟩ := matrixY0_det_support n hn t _ hmem
        have hScard : S.card = n - 1 := by rw [monOfSet_injective hT, hTcard]
        have hnotSub : ¬ S ⊆ setA0 n := by
          intro hsub
          exact hSne (Finset.eq_of_subset_of_card_le hsub (by rw [card_setA0 n hn, hScard]))
        rw [Finset.not_subset] at hnotSub
        obtain ⟨i₀, hi₀S, hi₀A0⟩ := hnotSub
        have hmon : monomial (monOfSet S) ((matrixY0 n t).det.coeff (monOfSet S)) =
            C ((matrixY0 n t).det.coeff (monOfSet S)) * ∏ i ∈ S, X i := by
          rw [← monomial_monOfSet, C_mul_monomial, mul_one]
        rw [hmon, map_mul, map_prod]
        simp only [ev, MvPolynomial.eval_C, MvPolynomial.eval_X]
        have hprod0 : ∏ i ∈ S, (if i ∈ setA0 n then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero hi₀S (by simp [hi₀A0])
        rw [hprod0, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [← hev_eq, RingHom.map_det]
  change ((matrixY0 n t).map ev).det ≠ 0
  rw [← det_submatrix_ne_zero_iff ((matrixY0 n t).map ev) (rowEquiv n hn) (colEquiv n hn)]
  let v₁ : Fin (n - 1) → ℝ := fun i => t (rowEquiv n hn (Sum.inl i))
  let v₂ : Fin (n + 1) → ℝ := fun i => t (rowEquiv n hn (Sum.inr i))
  let B : Matrix (Fin (n - 1)) (Fin (n + 1)) ℝ :=
    fun i j => ((matrixY0 n t).map ev) (rowEquiv n hn (Sum.inl i)) (colEquiv n hn (Sum.inr j))
  have hblocks : ((matrixY0 n t).map ev).submatrix (rowEquiv n hn) (colEquiv n hn) =
      Matrix.fromBlocks (- Matrix.vandermonde v₁) B 0 (Matrix.vandermonde v₂) := by
    ext (i | i) (j | j)
    · -- top-left: `i : Fin (n - 1)`, `j : Fin (n - 1)`
      simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.neg_apply, Matrix.vandermonde_apply, v₁]
      have hev : (colEquiv n hn (Sum.inl j)).val % 2 ≠ 0 := by simp [colEquiv]
      have hlt : (colEquiv n hn (Sum.inl j)).val + 1 < 2 * n := by simp [colEquiv]; omega
      have hdiv : (colEquiv n hn (Sum.inl j)).val / 2 = j.val := by simp [colEquiv]; omega
      have hmemA0 : rowEquiv n hn (Sum.inl i) ∈ setA0 n := by
        simp [setA0, rowEquiv, i.isLt]
      simp [matrixY0, hev, hlt, hdiv, ev, hmemA0]
    · -- top-right
      rfl
    · -- bottom-left: zero block!
      simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply]
      have hev : (colEquiv n hn (Sum.inl j)).val % 2 ≠ 0 := by simp [colEquiv]
      have hlt : (colEquiv n hn (Sum.inl j)).val + 1 < 2 * n := by simp [colEquiv]; omega
      have hnotA0 : rowEquiv n hn (Sum.inr i) ∉ setA0 n := by
        simp [setA0, rowEquiv]
      simp [matrixY0, hev, hlt, ev, hnotA0]
    · -- bottom-right: Vandermonde on `v₂`
      simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.vandermonde_apply, v₂]
      by_cases hj : j.val < n
      · have hev : (colEquiv n hn (Sum.inr j)).val % 2 = 0 := by simp [colEquiv, hj]
        have hdiv : (colEquiv n hn (Sum.inr j)).val / 2 = j.val := by simp [colEquiv, hj]
        simp [matrixY0, hev, hdiv, ev]
      · have hjval : j.val = n := by omega
        have hev : (colEquiv n hn (Sum.inr j)).val % 2 ≠ 0 := by simp [colEquiv, hj]; omega
        have hnotlt : ¬ (colEquiv n hn (Sum.inr j)).val + 1 < 2 * n := by simp [colEquiv, hj]; omega
        simp [matrixY0, hev, hnotlt, ev, hjval]
  rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg, Fintype.card_fin]
  have hv₁_inj : Function.Injective v₁ := ht.comp ((rowEquiv n hn).injective.comp Sum.inl_injective)
  have hv₂_inj : Function.Injective v₂ := ht.comp ((rowEquiv n hn).injective.comp Sum.inr_injective)
  have hdet_vdm : ∀ {m : ℕ} (v : Fin m → ℝ), Function.Injective v →
      (Matrix.vandermonde v).det ≠ 0 := by
    intro m v hv
    rw [Matrix.det_vandermonde]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (fun h => ne_of_gt (Finset.mem_Ioi.mp hj) (hv h))
  exact mul_ne_zero (mul_ne_zero (by simp) (hdet_vdm v₁ hv₁_inj)) (hdet_vdm v₂ hv₂_inj)

/-! ### Step 3: Uniqueness via univariate polynomial vanishing & exchange induction -/

lemma eval_eq_zero_of_mem_WSub {h : MvPolynomial (Fin (2 * n)) ℝ} (hh : h ∈ WSub n)
    {B : Finset (Fin (2 * n))} (hB : n + 1 ≤ B.card)
    {u : Fin (2 * n) → ℝ} {v : ℝ} (hu : ∀ i ∈ B, u i = v) :
    MvPolynomial.eval u h = 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy => by simp [hx, hy])
    (fun c x _ hx => by simp [smul_eq_C_mul, hx]) hh
  rintro _ ⟨σ, rfl⟩
  simp only [mGen, map_prod, map_sub, MvPolynomial.eval_X]
  let φ : Fin (2 * n) → Fin n := fun i => ⟨(σ.symm i).val / 2, by omega⟩
  have hlt : (Finset.univ : Finset (Fin n)).card < B.card := by simp; omega
  obtain ⟨x, hxB, y, hyB, hxy, hφxy⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := φ) hlt (fun _ _ => Finset.mem_univ _)
  let k : Fin n := φ x
  have hdiv_x : (σ.symm x).val / 2 = k.val := rfl
  have hdiv_y : (σ.symm y).val / 2 = k.val := (congrArg Fin.val hφxy).symm
  have hne_symm : σ.symm x ≠ σ.symm y := fun h => hxy (σ.symm.injective h)
  have hpair_mem : σ (evenIdx n k) ∈ B ∧ σ (oddIdx n k) ∈ B := by
    by_cases hx0 : (σ.symm x).val % 2 = 0
    · have hy1 : (σ.symm y).val % 2 = 1 := by
        by_contra hy0
        apply hne_symm; ext; omega
      have hxe : σ.symm x = evenIdx n k := by ext; simp [evenIdx]; omega
      have hyo : σ.symm y = oddIdx n k := by ext; simp [oddIdx]; omega
      exact ⟨by rw [← hxe, Equiv.apply_symm_apply]; exact hxB,
             by rw [← hyo, Equiv.apply_symm_apply]; exact hyB⟩
    · have hy0 : (σ.symm y).val % 2 = 0 := by
        by_contra hy1
        apply hne_symm; ext; omega
      have hxo : σ.symm x = oddIdx n k := by ext; simp [oddIdx]; omega
      have hye : σ.symm y = evenIdx n k := by ext; simp [evenIdx]; omega
      exact ⟨by rw [← hye, Equiv.apply_symm_apply]; exact hyB,
             by rw [← hxo, Equiv.apply_symm_apply]; exact hxB⟩
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hu _ hpair_mem.1, hu _ hpair_mem.2, sub_self])

lemma unique_of_WSub (hn : 1 ≤ n) (t : Fin (2 * n) → ℝ) (ht : Function.Injective t)
    {q : MvPolynomial (Fin (2 * n)) ℝ} (hq : q ∈ WSub n)
    (hdeg : ∀ S : Finset (Fin (2 * n)), (substT t q).coeff (monOfSet S) ≠ 0 → n - 1 ≤ S.card) :
    ∃ c : ℝ, q = c • detPoly n t := by
  classical
  let rD := substT t (detPoly n t)
  have hrD_ne : rD.coeff (monOfSet (setA0 n)) ≠ 0 := substT_detPoly_coeff_A0_ne_zero n hn t ht
  let c : ℝ := (substT t q).coeff (monOfSet (setA0 n)) / rD.coeff (monOfSet (setA0 n))
  refine ⟨c, ?_⟩
  let h₀ : MvPolynomial (Fin (2 * n)) ℝ := q - c • detPoly n t
  let r₀ : MvPolynomial (Fin (2 * n)) ℝ := substT t h₀
  have hh₀_mem : h₀ ∈ WSub n :=
    Submodule.sub_mem _ hq (Submodule.smul_mem _ c (detPoly_mem_WSub n t))
  have hr₀_M : IsMultiaffine r₀ :=
    isMultiaffine_substT t (isMultiaffine_of_mem_WSub n hh₀_mem)
  have hr₀_A0 : r₀.coeff (monOfSet (setA0 n)) = 0 := by
    simp only [r₀, h₀, map_sub, map_smul, MvPolynomial.coeff_sub, MvPolynomial.coeff_smul,
      smul_eq_mul, c, rD]
    rw [div_mul_cancel₀ _ hrD_ne, sub_self]
  have hr₀_card : ∀ S : Finset (Fin (2 * n)),
      r₀.coeff (monOfSet S) ≠ 0 → S.card = n - 1 ∨ S.card = n := by
    intro S hS
    have hle : S.card ≤ n := by
      have hmem : monOfSet S ∈ r₀.support := MvPolynomial.mem_support_iff.mpr hS
      have h1 := MvPolynomial.le_totalDegree hmem
      have h2 := totalDegree_substT_le_of_mem_WSub n t hh₀_mem
      rw [monOfSet_sum] at h1
      exact h1.trans h2
    have hge : n - 1 ≤ S.card := by
      have hne_or : (substT t q).coeff (monOfSet S) ≠ 0 ∨ rD.coeff (monOfSet S) ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply hS
        simp [r₀, h₀, rD, hboth.1, hboth.2]
      rcases hne_or with h1 | h2
      · exact hdeg S h1
      · exact substT_detPoly_support_card_ge n hn t S h2
    omega
  -- Define `β` and `α`
  let β : Finset (Fin (2 * n)) → ℝ := fun A => (-1 : ℝ) ^ (n - 1) * r₀.coeff (monOfSet A)
  let α : Finset (Fin (2 * n)) → ℝ := fun S => (-1 : ℝ) ^ n * r₀.coeff (monOfSet S)
  -- Evaluation formula for `h₀`
  have heval_h₀ : ∀ u : Fin (2 * n) → ℝ,
      MvPolynomial.eval u h₀ =
        (∑ A ∈ Finset.univ.filter (fun T : Finset (Fin (2 * n)) => T.card = n - 1),
          β A * ∏ i ∈ A, (u i - t i)) +
        (∑ S ∈ Finset.univ.filter (fun T : Finset (Fin (2 * n)) => T.card = n),
          α S * ∏ i ∈ S, (u i - t i)) := by
    intro u
    have hback : h₀ = substT t r₀ := (substT_involutive t h₀).symm
    conv_lhs => rw [hback, isMultiaffine_eq_sum hr₀_M]
    rw [map_sum, map_sum]
    have hterm_eval : ∀ T : Finset (Fin (2 * n)),
        MvPolynomial.eval u (substT t (monomial (monOfSet T) (r₀.coeff (monOfSet T)))) =
          r₀.coeff (monOfSet T) * (-1 : ℝ) ^ T.card * ∏ i ∈ T, (u i - t i) := by
      intro T
      have hmon : monomial (monOfSet T) (r₀.coeff (monOfSet T)) =
          C (r₀.coeff (monOfSet T)) * ∏ i ∈ T, X i := by
        rw [← monomial_monOfSet, C_mul_monomial, mul_one]
      rw [hmon, map_mul, substT_C, map_prod]
      simp_rw [substT_X]
      rw [map_mul, MvPolynomial.eval_C, map_prod]
      simp only [map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
      have hneg : ∏ i ∈ T, (t i - u i) = (-1 : ℝ) ^ T.card * ∏ i ∈ T, (u i - t i) := by
        have : ∀ i ∈ T, t i - u i = (-1 : ℝ) * (u i - t i) := fun i _ => by ring
        rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
      rw [hneg]; ring
    simp_rw [hterm_eval]
    let F1 := Finset.univ.filter (fun T : Finset (Fin (2 * n)) => T.card = n - 1)
    let F2 := Finset.univ.filter (fun T : Finset (Fin (2 * n)) => T.card = n)
    have hdisj : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]
      intro T h1 h2
      have c1 := (Finset.mem_filter.mp h1).2
      have c2 := (Finset.mem_filter.mp h2).2
      omega
    have hsub_sum :
        ∑ T : Finset (Fin (2 * n)),
            r₀.coeff (monOfSet T) * (-1 : ℝ) ^ T.card * ∏ i ∈ T, (u i - t i) =
          ∑ T ∈ F1 ∪ F2,
            r₀.coeff (monOfSet T) * (-1 : ℝ) ^ T.card * ∏ i ∈ T, (u i - t i) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun T _ hnot => ?_
      have hzero : r₀.coeff (monOfSet T) = 0 := by
        by_contra hne
        rcases hr₀_card T hne with h1 | h2
        · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
        · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
      simp [hzero]
    rw [hsub_sum, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun A hA => ?_
      have hcard := (Finset.mem_filter.mp hA).2
      simp only [β, hcard]; ring
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hcard := (Finset.mem_filter.mp hS).2
      simp only [α, hcard]; ring
  -- Key equivalence: for every `S` of card `n` and `c ∈ S`, `β (S.erase c) = 0 ↔ α S = 0`
  have hkey : ∀ S : Finset (Fin (2 * n)), S.card = n →
      ∀ c₀ ∈ S, β (S.erase c₀) = 0 ↔ α S = 0 := by
    intro S hScard c₀ hc₀S
    let Q : Polynomial ℝ :=
      Polynomial.C (α S) * (∏ c ∈ S, (Polynomial.X - Polynomial.C (t c))) +
      ∑ c ∈ S, Polynomial.C (β (S.erase c)) *
        (∏ c' ∈ S.erase c, (Polynomial.X - Polynomial.C (t c')))
    let P : Polynomial ℝ :=
      Polynomial.C (α S) * ∏ b ∈ Sᶜ, (Polynomial.X - Polynomial.C (t b))
    let R : Polynomial ℝ := Q - P
    -- 1. `Q.eval (t b) = 0` for all `b ∈ Sᶜ`
    have hQ_root : ∀ b ∈ Sᶜ, Q.eval (t b) = 0 := by
      intro b hb
      have hbS : b ∉ S := Finset.mem_compl.mp hb
      let u : Fin (2 * n) → ℝ := fun j => if j ∈ S then t b else t j
      have hBcard : n + 1 ≤ (insert b S).card := by
        rw [Finset.card_insert_of_notMem hbS, hScard]
      have huB : ∀ j ∈ insert b S, u j = t b := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · simp [u]
        · simp [u, hjS]
      have hev0 : MvPolynomial.eval u h₀ = 0 :=
        eval_eq_zero_of_mem_WSub n hh₀_mem hBcard huB
      rw [heval_h₀ u] at hev0
      -- Simplify the second sum (only `T = S` survives)
      have hsum2 :
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (2 * n)) => T.card = n),
            α T * ∏ i ∈ T, (u i - t i) =
          α S * ∏ c ∈ S, (t b - t c) := by
        rw [Finset.sum_eq_single S]
        · congr 1
          refine Finset.prod_congr rfl fun c hc => by simp [u, hc]
        · intro T hT hTS
          have hTcard := (Finset.mem_filter.mp hT).2
          have hnotSub : ¬ T ⊆ S := fun hsub =>
            hTS (Finset.eq_of_subset_of_card_le hsub (by omega))
          rw [Finset.not_subset] at hnotSub
          obtain ⟨j, hjT, hjS⟩ := hnotSub
          have hprod0 : ∏ i ∈ T, (u i - t i) = 0 :=
            Finset.prod_eq_zero hjT (by simp [u, hjS])
          rw [hprod0, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hScard⟩) hnot
      -- Simplify the first sum (only `A = S.erase c` for `c ∈ S` survive)
      have hsum1 :
          ∑ A ∈ Finset.univ.filter (fun T : Finset (Fin (2 * n)) => T.card = n - 1),
            β A * ∏ i ∈ A, (u i - t i) =
          ∑ c ∈ S, β (S.erase c) * ∏ c' ∈ S.erase c, (t b - t c') := by
        let G := Finset.univ.filter (fun T : Finset (Fin (2 * n)) => T.card = n - 1 ∧ T ⊆ S)
        have hfilt :
            ∑ A ∈ Finset.univ.filter (fun T : Finset (Fin (2 * n)) => T.card = n - 1),
              β A * ∏ i ∈ A, (u i - t i) =
            ∑ A ∈ G, β A * ∏ i ∈ A, (u i - t i) := by
          symm
          refine Finset.sum_subset (fun A hA => by
            simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢; exact hA.1) ?_
          intro A hA hnotG
          have hAcard := (Finset.mem_filter.mp hA).2
          have hnotSub : ¬ A ⊆ S := fun hsub =>
            hnotG (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hAcard, hsub⟩)
          rw [Finset.not_subset] at hnotSub
          obtain ⟨j, hjA, hjS⟩ := hnotSub
          have hprod0 : ∏ i ∈ A, (u i - t i) = 0 :=
            Finset.prod_eq_zero hjA (by simp [u, hjS])
          rw [hprod0, mul_zero]
        rw [hfilt]
        have hGeq : G = S.image (fun c => S.erase c) := by
          ext A
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨hAcard, hAS⟩
            have hsdiff_card : (S \ A).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAS, hScard, hAcard]; omega
            obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hsdiff_card
            have hcS : c ∈ S := (Finset.mem_sdiff.mp (hc ▸ Finset.mem_singleton_self c)).1
            refine ⟨c, hcS, ?_⟩
            ext x
            simp only [Finset.mem_erase]
            constructor
            · rintro ⟨hxc, hxS⟩
              by_contra hxA
              have hxmem : x ∈ S \ A := Finset.mem_sdiff.mpr ⟨hxS, hxA⟩
              rw [hc, Finset.mem_singleton] at hxmem
              exact hxc hxmem
            · intro hxA
              refine ⟨?_, hAS hxA⟩
              intro hxc; subst hxc
              exact (Finset.mem_sdiff.mp (hc ▸ Finset.mem_singleton_self x)).2 hxA
          · rintro ⟨c, hcS, rfl⟩
            exact ⟨by rw [Finset.card_erase_of_mem hcS, hScard], Finset.erase_subset c S⟩
        rw [hGeq, Finset.sum_image]
        · refine Finset.sum_congr rfl fun c _ => ?_
          congr 1
          refine Finset.prod_congr rfl fun c' hc' => by
            simp [u, Finset.mem_of_mem_erase hc']
        · intro c₁ hc₁ c₂ hc₂ heq
          dsimp only at heq
          by_contra hne
          have h1 : c₁ ∈ S.erase c₂ := Finset.mem_erase.mpr ⟨hne, hc₁⟩
          rw [← heq] at h1
          exact (Finset.mem_erase.mp h1).1 rfl
      rw [hsum1, hsum2] at hev0
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_X]
      linarith
    -- 2. Show `R.coeff d = 0` for all `d ≥ n`
    have hR_coeff : ∀ d, n ≤ d → R.coeff d = 0 := by
      intro d hd
      let p₁ : Polynomial ℝ := ∏ c ∈ S, (Polynomial.X - Polynomial.C (t c))
      let p₂ : Polynomial ℝ := ∏ b ∈ Sᶜ, (Polynomial.X - Polynomial.C (t b))
      have hp₁_monic : p₁.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C (t c)
      have hp₂_monic : p₂.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun b _ => Polynomial.monic_X_sub_C (t b)
      have hp₁_deg : p₁.natDegree = n := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_sub_C (t c))]
        simp [hScard]
      have hp₂_deg : p₂.natDegree = n := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_sub_C (t b))]
        have hSc_card : Sᶜ.card = n := by
          rw [Finset.card_compl, Fintype.card_fin, hScard]; omega
        simp [hSc_card]
      have hdiff : (p₁ - p₂).coeff d = 0 := by
        rw [Polynomial.coeff_sub]
        by_cases hdn : d = n
        · subst hdn
          have hc1 : p₁.coeff d = 1 := by
            rw [← hp₁_deg, Polynomial.coeff_natDegree, hp₁_monic.leadingCoeff]
          have hc2 : p₂.coeff d = 1 := by
            rw [← hp₂_deg, Polynomial.coeff_natDegree, hp₂_monic.leadingCoeff]
          rw [hc1, hc2, sub_self]
        · have hgt : n < d := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p₁.natDegree < d),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p₂.natDegree < d), sub_self]
      have hR_eq : R = Polynomial.C (α S) * (p₁ - p₂) +
          ∑ c ∈ S, Polynomial.C (β (S.erase c)) *
            ∏ c' ∈ S.erase c, (Polynomial.X - Polynomial.C (t c')) := by
        simp only [R, Q, P, p₁, p₂]; ring
      rw [hR_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul, hdiff, mul_zero, zero_add,
        Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun c hc => ?_
      rw [Polynomial.coeff_C_mul]
      have hdeg_e : (∏ c' ∈ S.erase c, (Polynomial.X - Polynomial.C (t c'))).natDegree < d := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun c' _ => Polynomial.monic_X_sub_C (t c'))]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem hc, hScard]
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_e, mul_zero]
    -- 3. Deduce `R = 0`, so `Q = P`
    have hR_zero : R = 0 := by
      by_contra hRne
      have hdeg_lt : R.natDegree < n := by
        by_contra hge
        push Not at hge
        exact Polynomial.leadingCoeff_ne_zero.mpr hRne (by
          rw [← Polynomial.coeff_natDegree]; exact hR_coeff R.natDegree hge)
      have hsub_roots : Sᶜ.image t ⊆ R.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hRne, Polynomial.IsRoot.def]
        simp only [R, Polynomial.eval_sub, hQ_root b hb, zero_sub, neg_eq_zero]
        simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_X]
        rw [Finset.prod_eq_zero hb (sub_self _), mul_zero]
      have hcard_le : n ≤ R.natDegree := by
        calc n = Sᶜ.card := by rw [Finset.card_compl, Fintype.card_fin, hScard]; omega
          _ = (Sᶜ.image t).card := (Finset.card_image_of_injective Sᶜ ht).symm
          _ ≤ R.roots.toFinset.card := Finset.card_le_card hsub_roots
          _ ≤ R.roots.card := Multiset.toFinset_card_le R.roots
          _ ≤ R.natDegree := Polynomial.card_roots' R
      omega
    have hQP : Q = P := sub_eq_zero.mp hR_zero
    -- 4. Evaluate `Q = P` at `t c₀`
    have hev_c₀ := congrArg (Polynomial.eval (t c₀)) hQP
    simp only [Q, P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_finsetSum, Polynomial.eval_sub,
      Polynomial.eval_X] at hev_c₀
    rw [Finset.prod_eq_zero hc₀S (sub_self _), mul_zero, zero_add] at hev_c₀
    rw [Finset.sum_eq_single c₀] at hev_c₀
    · have hpL : ∏ c' ∈ S.erase c₀, (t c₀ - t c') ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro c' hc'
        exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hc').1 (ht h).symm
      have hpR : ∏ b ∈ Sᶜ, (t c₀ - t b) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro b hb
        exact sub_ne_zero.mpr fun h => (Finset.mem_compl.mp hb) (ht h ▸ hc₀S)
      constructor
      · intro hβ0
        rw [hβ0, zero_mul] at hev_c₀
        exact (mul_eq_zero.mp hev_c₀.symm).resolve_right hpR
      · intro hα0
        rw [hα0, zero_mul] at hev_c₀
        exact (mul_eq_zero.mp hev_c₀).resolve_right hpL
    · intro c₁ _ hc₁ne
      have hc₀_in : c₀ ∈ S.erase c₁ := Finset.mem_erase.mpr ⟨hc₁ne.symm, hc₀S⟩
      rw [Finset.prod_eq_zero hc₀_in (sub_self _), mul_zero]
    · intro hnot; exact absurd hc₀S hnot
  -- Induction on `(A \ setA0 n).card` to prove `β A = 0` for all `|A| = n - 1`
  have hβ_zero : ∀ k, ∀ A : Finset (Fin (2 * n)),
      A.card = n - 1 → (A \ setA0 n).card = k → β A = 0 := by
    intro k
    induction k with
    | zero =>
      intro A hAcard hdiff
      have hsub : A ⊆ setA0 n := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff)
      have hAeq : A = setA0 n :=
        Finset.eq_of_subset_of_card_le hsub (by rw [card_setA0 n hn, hAcard])
      subst hAeq
      simp [β, hr₀_A0]
    | succ k ih =>
      intro A hAcard hdiff
      have hne : (A \ setA0 n).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      obtain ⟨hxA, hxA0⟩ := Finset.mem_sdiff.mp hx
      have hA0_not_sub : ¬ setA0 n ⊆ A := by
        intro hsub
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_setA0 n hn, hAcard])
        exact hxA0 (heq ▸ hxA)
      rw [Finset.not_subset] at hA0_not_sub
      obtain ⟨y, hyA0, hyA⟩ := hA0_not_sub
      let S := insert y A
      have hScard : S.card = n := by
        rw [Finset.card_insert_of_notMem hyA, hAcard]; omega
      have hxS : x ∈ S := Finset.mem_insert_of_mem hxA
      have hyS : y ∈ S := Finset.mem_insert_self y A
      have hS_erase_y : S.erase y = A := Finset.erase_insert hyA
      let A' := S.erase x
      have hA'card : A'.card = n - 1 := by
        rw [Finset.card_erase_of_mem hxS, hScard]
      have hA'diff : A' \ setA0 n = (A \ setA0 n).erase x := by
        ext z
        simp only [A', S, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hzx, rfl | hzA⟩, hzA0⟩
          · exact absurd hyA0 hzA0
          · exact ⟨hzx, hzA, hzA0⟩
        · rintro ⟨hzx, hzA, hzA0⟩
          exact ⟨⟨hzx, Or.inr hzA⟩, hzA0⟩
      have hA'diff_card : (A' \ setA0 n).card = k := by
        rw [hA'diff, Finset.card_erase_of_mem hx, hdiff]; omega
      have hβA' : β A' = 0 := ih A' hA'card hA'diff_card
      have hαS : α S = 0 := (hkey S hScard x hxS).mp hβA'
      rw [← hS_erase_y]
      exact (hkey S hScard y hyS).mpr hαS
  -- Deduce `r₀ = 0`
  have hr₀_zero : r₀ = 0 := by
    rw [isMultiaffine_eq_sum hr₀_M]
    refine Finset.sum_eq_zero fun T _ => ?_
    have hcoeff0 : r₀.coeff (monOfSet T) = 0 := by
      by_contra hne
      rcases hr₀_card T hne with h1 | h2
      · have hβ0 : β T = 0 := hβ_zero _ T h1 rfl
        have hsign : (-1 : ℝ) ^ (n - 1) ≠ 0 := by simp
        exact hne ((mul_eq_zero.mp hβ0).resolve_left hsign)
      · have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨c₀, hc₀T⟩ := hTne
        have hβ0 : β (T.erase c₀) = 0 :=
          hβ_zero _ (T.erase c₀) (by rw [Finset.card_erase_of_mem hc₀T, h2]) rfl
        have hα0 : α T = 0 := (hkey T h2 c₀ hc₀T).mp hβ0
        have hsign : (-1 : ℝ) ^ n ≠ 0 := by simp
        exact hne ((mul_eq_zero.mp hα0).resolve_left hsign)
    simp [hcoeff0]
  have hh₀_zero : h₀ = 0 := by
    rw [← substT_involutive t h₀]
    change substT t r₀ = 0
    rw [hr₀_zero, map_zero]
  exact sub_eq_zero.mp hh₀_zero

end MainProof

end OMA.Mo481491

open MvPolynomial OMA.Mo481491 in
theorem OMA.solution : type_of% @OMA.S_mo_481491.main := by
  intro n hn t ht f A lead
  -- `phiMap n t` maps `WSub n` onto `Submodule.span ℝ A`
  have hmap_W : Submodule.map (phiMap n t) (WSub n) = Submodule.span ℝ A := by
    rw [WSub, Submodule.map_span]
    congr 1
    ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq, A]
    constructor
    · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨σ, phiMap_mGen n t σ⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨mGen n σ, ⟨σ, rfl⟩, phiMap_mGen n t σ⟩
  let g : MvPolynomial (Fin (2 * n)) ℝ := phiMap n t (detPoly n t)
  have hg_mem : g ∈ Submodule.span ℝ A := by
    rw [← hmap_W]
    exact ⟨detPoly n t, detPoly_mem_WSub n t, rfl⟩
  -- `lead = monOfSet (setA0 n)ᶜ`
  have hlead_eq : lead = monOfSet (setA0 n)ᶜ := by
    simp only [lead, monOfSet]
    congr 1
    ext i
    simp [setA0]
  have hg_coeff : g.coeff lead ≠ 0 := by
    rw [hlead_eq]
    change (rev (substT t (detPoly n t))).coeff (monOfSet (setA0 n)ᶜ) ≠ 0
    rw [rev_coeff_monOfSet, compl_compl]
    exact substT_detPoly_coeff_A0_ne_zero n hn t ht
  have hg_deg_le : g.totalDegree ≤ n + 1 := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun d hd => ?_
    have hM : IsMultiaffine g := isMultiaffine_rev _
    have hdeq : d = monOfSet d.support := eq_monOfSet_of_le_one (hM d hd)
    rw [hdeq, monOfSet_sum]
    have hne : (substT t (detPoly n t)).coeff (monOfSet d.supportᶜ) ≠ 0 := by
      rw [← rev_coeff_monOfSet]
      change g.coeff (monOfSet d.support) ≠ 0
      rw [← hdeq]
      exact MvPolynomial.mem_support_iff.mp hd
    have hge := substT_detPoly_support_card_ge n hn t d.supportᶜ hne
    have hcompl : d.support.card + d.supportᶜ.card = 2 * n := by
      rw [Finset.card_compl, Fintype.card_fin]
      have : d.support.card ≤ 2 * n := by
        simpa using Finset.card_le_univ d.support
      omega
    omega
  have hg_deg_ge : n + 1 ≤ g.totalDegree := by
    have hmem : lead ∈ g.support := MvPolynomial.mem_support_iff.mpr hg_coeff
    have h1 := MvPolynomial.le_totalDegree hmem
    rw [hlead_eq, monOfSet_sum, Finset.card_compl, Fintype.card_fin, card_setA0 n hn] at h1
    omega
  refine ⟨g, hg_mem, le_antisymm hg_deg_le hg_deg_ge, hg_coeff, ?_⟩
  intro h hh hdeg
  rw [← hmap_W] at hh
  rcases hh with ⟨q, hqW, rfl⟩
  have hq_card : ∀ S : Finset (Fin (2 * n)),
      (substT t q).coeff (monOfSet S) ≠ 0 → n - 1 ≤ S.card := by
    intro S hS
    have hne : (phiMap n t q).coeff (monOfSet Sᶜ) ≠ 0 := by
      change (rev (substT t q)).coeff (monOfSet Sᶜ) ≠ 0
      rw [rev_coeff_monOfSet, compl_compl]
      exact hS
    have hmem : monOfSet Sᶜ ∈ (phiMap n t q).support := MvPolynomial.mem_support_iff.mpr hne
    have h1 := (MvPolynomial.le_totalDegree hmem).trans hdeg
    rw [monOfSet_sum, Finset.card_compl, Fintype.card_fin] at h1
    have hSc : S.card ≤ 2 * n := by simpa using Finset.card_le_univ S
    omega
  obtain ⟨c, rfl⟩ := unique_of_WSub n hn t ht hqW hq_card
  exact ⟨c, map_smul (phiMap n t) c (detPoly n t)⟩
