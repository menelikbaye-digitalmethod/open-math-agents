import OMAStatements.S_mo_346410

/-!
Let the lamplighter group act on the eventually constant functions from ℤ to ZMod 3.
A lamp changes the sign at one coordinate, and the shift translates the coordinates.
The ambient group is the corresponding semidirect product. Its subgroup with finitely
supported translations has index three and has the lamplighter complement as a
maximal subgroup of infinite index.
-/

namespace Proof_S_mo_346410

open Subgroup SemidirectProduct Multiplicative

private theorem coatom_eq_or_top {D : Type*} [Group D] {P K : Subgroup D}
    (hP : IsCoatom P) (hle : P ≤ K) : K = P ∨ K = ⊤ := by
  rcases eq_or_lt_of_le hle with he | hlt
  · exact Or.inl he.symm
  · exact Or.inr (hP.2 _ hlt)

section Semidirect

variable {A Q : Type*} [CommGroup A] [Group Q] {φ : Q →* MulAut A}
variable {M : Subgroup (A ⋊[φ] Q)}

private theorem conj_inl (x : A ⋊[φ] Q) (a : A) :
    x * inl a * x⁻¹ = inl (φ x.right a) := by
  apply SemidirectProduct.ext
  · simp [mul_assoc]
  · simp

private theorem left_stable (h : M.map rightHom = ⊤) (a : A) (ha : inl a ∈ M)
    (q : Q) : inl (φ q a) ∈ M := by
  have hq : q ∈ M.map rightHom := h ▸ mem_top q
  obtain ⟨x, hx, rfl⟩ := hq
  change inl (φ x.right a) ∈ M
  rw [← conj_inl]
  exact M.mul_mem (M.mul_mem hx ha) (M.inv_mem hx)

private theorem normal_left (L : Subgroup A) (hL : ∀ q a, a ∈ L → φ q a ∈ L) :
    (L.map (inl : A →* A ⋊[φ] Q)).Normal := by
  constructor
  rintro _ ⟨a, ha, rfl⟩ x
  rw [conj_inl]
  exact ⟨_, hL _ _ ha, rfl⟩

private theorem factors_or_surjects (hM : IsCoatom M) :
    (∃ P : Subgroup Q, IsCoatom P ∧ M = P.comap rightHom) ∨ M.map rightHom = ⊤ := by
  by_cases h : M.map rightHom = ⊤
  · exact Or.inr h
  · left
    have hs : Function.Surjective (rightHom : A ⋊[φ] Q →* Q) := rightHom_surjective
    have he : M = (M.map rightHom).comap rightHom := by
      rcases coatom_eq_or_top hM (le_comap_map rightHom M) with he | he
      · exact he.symm
      · exact False.elim (h ((comap_injective hs) (he.trans (comap_top _).symm)))
    refine ⟨M.map rightHom, ⟨h, ?_⟩, he⟩
    intro P hP
    have hh : M < P.comap rightHom := by
      rw [he, comap_lt_comap_of_surjective hs]
      exact hP
    exact comap_injective hs ((hM.2 _ hh).trans (comap_top _).symm)

private theorem left_maximal (hM : IsCoatom M) (L : Subgroup A) (hproper : L ≠ ⊤)
    (hL : ∀ q a, a ∈ L → φ q a ∈ L) (h : M.comap inl ≤ L) :
    L ≤ M.comap inl := by
  let := normal_left L hL
  have hp : M ⊔ L.map inl ≠ ⊤ := by
    intro he
    apply hproper
    apply top_unique
    intro a _
    obtain ⟨x, hx, _, ⟨b, hb, rfl⟩, hab⟩ :=
      mem_sup_of_normal_right.mp (show inl a ∈ M ⊔ L.map inl from he ▸ mem_top _)
    have hxb : x = inl (a * b⁻¹) := by
      rw [map_mul, map_inv, ← hab, mul_inv_cancel_right]
    rw [hxb] at hx
    exact (L.mul_mem_cancel_right (L.inv_mem hb)).mp (h hx)
  have he : M ⊔ L.map inl = M := (coatom_eq_or_top hM (show M ≤ M ⊔ L.map inl from le_sup_left)).resolve_right hp
  intro a ha
  change inl a ∈ M
  rw [← he]
  exact (le_sup_right : L.map inl ≤ M ⊔ L.map inl) ⟨a, ha, rfl⟩

private theorem semi_index (h : M.map rightHom = ⊤) :
    M.index = (M.comap inl).index := by
  classical
  let f : A ⧸ (M.comap inl) → (A ⋊[φ] Q) ⧸ M :=
    Quotient.map' inl fun a b hab => by
      simp only [QuotientGroup.leftRel_apply] at hab ⊢
      rwa [← map_inv, ← map_mul]
  have hb : Function.Bijective f := by
    constructor
    · apply Quotient.ind₂'
      intro a b
      change (QuotientGroup.mk (inl a) : (A ⋊[φ] Q) ⧸ M) = QuotientGroup.mk (inl b) →
        (QuotientGroup.mk a : A ⧸ M.comap inl) = QuotientGroup.mk b
      simp only [QuotientGroup.eq, ← map_inv, ← map_mul]
      exact id
    · apply Quotient.ind'
      intro x
      obtain ⟨y, hy, hyx⟩ := (h ▸ mem_top x.right : x.right ∈ M.map rightHom)
      let a := (x * y⁻¹).left
      have ha : inl a = x * y⁻¹ := by
        refine SemidirectProduct.ext rfl ?_
        change 1 = x.right * y.right⁻¹
        change y.right = x.right at hyx
        rw [hyx, mul_inv_cancel]
      refine ⟨QuotientGroup.mk a, ?_⟩
      change (QuotientGroup.mk (inl a) : (A ⋊[φ] Q) ⧸ M) = QuotientGroup.mk x
      simpa [QuotientGroup.eq, ha, mul_assoc] using hy
  exact Nat.card_congr (Equiv.ofBijective f hb).symm

private theorem abelian_coatom {D : Type*} [CommGroup D] (P : Subgroup D) (hP : IsCoatom P) :
    P.FiniteIndex := by
  have : Nontrivial (D ⧸ P) := QuotientGroup.nontrivial_iff.mpr hP.1
  let f := QuotientGroup.mk' P
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective P
  have : IsSimpleGroup (D ⧸ P) := by
    constructor
    intro K _
    have hle : P ≤ K.comap f := by
      exact (QuotientGroup.ker_mk' P).ge.trans (K.ker_le_comap f)
    rcases coatom_eq_or_top hP hle with he | he
    · left
      apply comap_injective hf
      rw [MonoidHom.comap_bot, he]
      exact (QuotientGroup.ker_mk' P).symm
    · right
      exact comap_injective hf (he.trans (comap_top f).symm)
  rw [Subgroup.finiteIndex_iff]
  exact (CommGroup.is_simple_iff_prime_card.mp ‹_›).ne_zero

end Semidirect

open LaurentPolynomial

private abbrev Lamps := LaurentPolynomial (ZMod 2)
private abbrev Shifts := Multiplicative ℤ

private noncomputable def shift : Shifts →* MulAut (Multiplicative Lamps) where
  toFun n :=
    { toFun := fun a => ofAdd (T n.toAdd * a.toAdd)
      invFun := fun a => ofAdd (T (-n.toAdd) * a.toAdd)
      left_inv := fun a => by
        change ofAdd (T (-n.toAdd) * (T n.toAdd * a.toAdd)) = a
        rw [← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul, ofAdd_toAdd]
      right_inv := fun a => by
        change ofAdd (T n.toAdd * (T (-n.toAdd) * a.toAdd)) = a
        rw [← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul, ofAdd_toAdd]
      map_mul' := fun a b => by
        change T n.toAdd * (a.toAdd + b.toAdd) = T n.toAdd * a.toAdd + T n.toAdd * b.toAdd
        rw [mul_add] }
  map_one' := by
    apply MulEquiv.ext
    intro a
    apply toAdd.injective
    change T (0 : ℤ) * a.toAdd = a.toAdd
    simp
  map_mul' a b := by
    apply MulEquiv.ext
    intro p
    apply toAdd.injective
    change T (a.toAdd + b.toAdd) * p.toAdd = T a.toAdd * (T b.toAdd * p.toAdd)
    rw [T_add, mul_assoc]

private abbrev Lamplighter := Multiplicative Lamps ⋊[shift] Shifts

private noncomputable def lamp (i : ℤ) : Lamplighter := inl (ofAdd (T i))
private noncomputable def step (i : ℤ) : Lamplighter := inr (ofAdd i)

@[simp] private theorem shift_apply (n : Shifts) (a : Multiplicative Lamps) :
    (shift n a).toAdd = T n.toAdd * a.toAdd := rfl

@[simp] private theorem shift_coeff (n i : ℤ) (a : Lamps) :
    (T n * a).coeff i = a.coeff (i - n) := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff
    (m₂ := i - n)]
  · simp
  · intro j _
    omega

-- A shift-invariant additive subgroup of the base is a Laurent polynomial ideal.
private noncomputable def lampIdeal (K : Subgroup (Multiplicative Lamps))
    (hK : ∀ (n : Shifts) a, a ∈ K → shift n a ∈ K) : Ideal Lamps where
  carrier := {a | ofAdd a ∈ K}
  zero_mem' := K.one_mem
  add_mem' := K.mul_mem
  smul_mem' r a ha := by
    change ofAdd (r * a) ∈ K
    induction r using LaurentPolynomial.induction_on' with
    | add r s hr hs => exact add_mul r s a ▸ K.mul_mem hr hs
    | C_mul_T n c =>
      have hc : c = 0 ∨ c = 1 := by fin_cases c; exact Or.inl rfl; exact Or.inr rfl
      rcases hc with rfl | rfl
      · rw [map_zero, zero_mul]
        exact K.one_mem
      · have hn := hK (ofAdd n) (ofAdd a) ha
        change ofAdd (T n * a) ∈ K at hn
        simpa using hn

private theorem lampIdeal_coatom (M : Subgroup Lamplighter) (hM : IsCoatom M)
    (hs : M.map rightHom = ⊤) :
    IsCoatom (lampIdeal (M.comap inl) (fun n a ha => left_stable hs a ha n)) := by
  let K := lampIdeal (M.comap inl) (fun n a ha => left_stable hs a ha n)
  change IsCoatom K
  refine ⟨?_, ?_⟩
  · intro he
    apply hM.1
    have hleft (a : Multiplicative Lamps) : (inl a : Lamplighter) ∈ M := by
      change a.toAdd ∈ K
      rw [he]
      trivial
    apply top_unique
    intro x _
    obtain ⟨y, hy, hyx⟩ := (hs ▸ mem_top x.right : x.right ∈ M.map rightHom)
    have heq : x * y⁻¹ = inl (x * y⁻¹).left := by
      refine SemidirectProduct.ext rfl ?_
      change x.right * y.right⁻¹ = 1
      change y.right = x.right at hyx
      simp [hyx]
    have hxy : x * y⁻¹ ∈ M := by rw [heq]; exact hleft _
    exact (M.mul_mem_cancel_right (M.inv_mem hy)).mp hxy
  · intro I hI
    by_contra hp
    let L : Subgroup (Multiplicative Lamps) := I.toAddSubgroup.toSubgroup
    have hproper : L ≠ ⊤ := by
      intro he
      apply hp
      exact top_unique fun a _ => show ofAdd a ∈ L from he ▸ mem_top _
    have hstab (n : Shifts) (a : Multiplicative Lamps) (ha : a ∈ L) : shift n a ∈ L :=
      I.mul_mem_left (T n.toAdd) ha
    have hle : M.comap inl ≤ L := fun a ha => hI.le (show a.toAdd ∈ K from ha)
    exact hI.not_ge fun a ha => left_maximal hM L hproper hstab hle (show ofAdd a ∈ L from ha)

private theorem lamp_finiteType : Algebra.FiniteType (ZMod 2) Lamps := by
  classical
  refine ⟨⟨{T (1 : ℤ), T (-1 : ℤ)}, ?_⟩⟩
  let R := Algebra.adjoin (ZMod 2) (↑({T (1 : ℤ), T (-1 : ℤ)} : Finset Lamps) : Set Lamps)
  change R = ⊤
  apply top_unique
  have hpos : (T (1 : ℤ) : Lamps) ∈ R := Algebra.subset_adjoin (by simp)
  have hneg : (T (-1 : ℤ) : Lamps) ∈ R := Algebra.subset_adjoin (by simp)
  have hT (n : ℤ) : (T n : Lamps) ∈ R := by
    cases n with
    | ofNat n =>
      simpa using R.pow_mem hpos n
    | negSucc n =>
      simpa [Int.negSucc_eq, Int.neg_mul] using R.pow_mem hneg (n + 1)
  suffices htop : ∀ a : Lamps, a ∈ R by
    exact fun a _ => htop a
  intro a
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq => exact R.add_mem hp hq
  | C_mul_T n a => exact R.mul_mem (R.algebraMap_mem a) (hT n)

private theorem lamplighter_coatom (M : Subgroup Lamplighter) (hM : IsCoatom M) :
    M.FiniteIndex := by
  rcases factors_or_surjects hM with ⟨P, hP, rfl⟩ | hs
  · rw [Subgroup.finiteIndex_iff, P.index_comap_of_surjective rightHom_surjective]
    exact (abelian_coatom P hP).index_ne_zero
  · let I := lampIdeal (M.comap inl) (fun n a ha => left_stable hs a ha n)
    have : I.IsMaximal := ⟨lampIdeal_coatom M hM hs⟩
    let := Ideal.Quotient.field I
    have := lamp_finiteType
    have := finite_of_finite_type_of_isJacobsonRing (ZMod 2) (Lamps ⧸ I)
    have : Finite (Lamps ⧸ I) := Module.finite_of_finite (ZMod 2)
    let f : Multiplicative Lamps →* Multiplicative (Lamps ⧸ I) :=
      (Ideal.Quotient.mk I).toAddMonoidHom.toMultiplicative
    have he : M.comap inl = f.ker := by
      ext a
      change a.toAdd ∈ I ↔ Ideal.Quotient.mk I a.toAdd = 0
      exact Ideal.Quotient.eq_zero_iff_mem.symm
    rw [Subgroup.finiteIndex_iff, semi_index hs, he]
    have : Finite f.range := Finite.of_injective _ Subtype.val_injective
    exact (inferInstance : f.ker.FiniteIndex).index_ne_zero


private abbrev Vec := ℤ →₀ ZMod 3
private abbrev Translations := Multiplicative (Vec × ZMod 3)

private def coord (v : Translations) (i : ℤ) : ZMod 3 := v.toAdd.1 i + v.toAdd.2

private theorem translation_ext {v w : Translations} (ht : v.toAdd.2 = w.toAdd.2)
    (hc : ∀ i, coord v i = coord w i) : v = w := by
  apply toAdd.injective
  apply Prod.ext _ ht
  apply Finsupp.ext
  intro i
  have hi := hc i
  unfold coord at hi
  exact add_right_cancel (ht ▸ hi)

@[simp] private theorem coord_one (i : ℤ) : coord 1 i = 0 := by
  simp [coord]

@[simp] private theorem coord_mul (v w : Translations) (i : ℤ) :
    coord (v * w) i = coord v i + coord w i := by
  simp [coord, toAdd_mul]
  abel

@[simp] private theorem coord_inv (v : Translations) (i : ℤ) :
    coord v⁻¹ i = -coord v i := by
  simp [coord, toAdd_inv, add_comm]

private def lampSign (a : ZMod 2) : ZMod 3 := if a = 0 then 1 else -1

@[simp] private theorem lampSign_zero : lampSign 0 = 1 := rfl

@[simp] private theorem lampSign_one : lampSign 1 = -1 := rfl

private theorem lampSign_add (a b : ZMod 2) :
    lampSign (a + b) = lampSign a * lampSign b := by
  fin_cases a <;> fin_cases b <;> decide

private noncomputable def transform (b : Lamplighter) (v : Translations) : Translations := by
  classical
  let f : ℤ → ZMod 3 := fun i =>
    lampSign (b.left.toAdd.coeff i) * coord v (i - b.right.toAdd) - v.toAdd.2
  refine ofAdd (Finsupp.ofSupportFinite f ?_, v.toAdd.2)
  have hinj : Function.Injective (fun i : ℤ => i - b.right.toAdd) := by
    intro i j h
    change i - b.right.toAdd = j - b.right.toAdd at h
    omega
  refine (b.left.toAdd.coeff.support.finite_toSet.union
    (Set.Finite.preimage hinj.injOn v.toAdd.1.support.finite_toSet)).subset ?_
  intro i hi
  by_contra hn
  have h₁ : b.left.toAdd.coeff i = 0 :=
    Finsupp.notMem_support_iff.mp (fun h => hn (Or.inl h))
  have h₂ : v.toAdd.1 (i - b.right.toAdd) = 0 :=
    Finsupp.notMem_support_iff.mp (fun h => hn (Or.inr h))
  exact hi (by simp [f, h₁, h₂, coord])

@[simp] private theorem transform_tail (b : Lamplighter) (v : Translations) :
    (transform b v).toAdd.2 = v.toAdd.2 := rfl

@[simp] private theorem transform_coord (b : Lamplighter) (v : Translations) (i : ℤ) :
    coord (transform b v) i =
      lampSign (b.left.toAdd.coeff i) * coord v (i - b.right.toAdd) := by
  simp [transform, coord, Finsupp.ofSupportFinite_coe]

private theorem transform_one (v : Translations) : transform 1 v = v := by
  refine translation_ext (by rfl) ?_
  intro i
  simp

private theorem transform_mul (b c : Lamplighter) (v : Translations) :
    transform (b * c) v = transform b (transform c v) := by
  refine translation_ext (by rfl) ?_
  intro i
  simp only [transform_coord, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    toAdd_mul, shift_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, shift_coeff,
    lampSign_add, mul_assoc, sub_add_eq_sub_sub]

private noncomputable def action : Lamplighter →* MulAut Translations where
  toFun b :=
    { toFun := transform b
      invFun := transform b⁻¹
      left_inv := fun v => by rw [← transform_mul, inv_mul_cancel, transform_one]
      right_inv := fun v => by rw [← transform_mul, mul_inv_cancel, transform_one]
      map_mul' := fun v w => by
        refine translation_ext (by rfl) ?_
        intro i
        simp [mul_add] }
  map_one' := MulEquiv.ext transform_one
  map_mul' b c := MulEquiv.ext (transform_mul b c)

@[simp] private theorem action_apply (b : Lamplighter) (v : Translations) :
    action b v = transform b v := rfl

@[simp] private theorem transform_identity (b : Lamplighter) : transform b 1 = 1 :=
  (action b).map_one

private abbrev Ambient := Translations ⋊[action] Lamplighter

private noncomputable def delta (i : ℤ) (a : ZMod 3) : Translations :=
  ofAdd (Finsupp.single i a, 0)

private def constant (a : ZMod 3) : Translations := ofAdd (0, a)

@[simp] private theorem delta_tail (i : ℤ) (a : ZMod 3) : (delta i a).toAdd.2 = 0 := rfl

@[simp] private theorem delta_coord (i j : ℤ) (a : ZMod 3) :
    coord (delta i a) j = if i = j then a else 0 := by
  simp [delta, coord, Finsupp.single_apply]

@[simp] private theorem constant_coord (i : ℤ) (a : ZMod 3) : coord (constant a) i = a := by
  simp [constant, coord]

private theorem shift_delta (k i : ℤ) (a : ZMod 3) :
    transform (step k) (delta i a) = delta (i + k) a := by
  refine translation_ext (by rfl) ?_
  intro j
  have h : (i = j - k) = (i + k = j) := propext (by omega)
  simp [step, h]

private theorem lamp_difference (i : ℤ) (v : Translations) :
    transform (lamp i) v * v⁻¹ = delta i (coord v i) := by
  refine translation_ext (by exact add_neg_cancel v.toAdd.2) ?_
  intro j
  by_cases h : i = j
  · subst j
    simp [lamp]
    have h3 : (3 : ZMod 3) = 0 := by decide
    linear_combination -coord v i * h3
  · simp [lamp, h]

private noncomputable def zeroTail : Subgroup Translations :=
  ((AddMonoidHom.snd Vec (ZMod 3)).toMultiplicative).ker

@[simp] private theorem mem_zeroTail (v : Translations) : v ∈ zeroTail ↔ v.toAdd.2 = 0 := Iff.rfl

private theorem zeroTail_proper : zeroTail ≠ ⊤ := by
  intro he
  have h : constant 1 ∈ zeroTail := he ▸ mem_top _
  exact one_ne_zero (mem_zeroTail _ |>.mp h)

private theorem zeroTail_stable (b : Lamplighter) (v : Translations) (hv : v ∈ zeroTail) :
    action b v ∈ zeroTail := hv

private theorem exists_nonzero_coord {v : Translations} (hv : v ≠ 1) :
    ∃ i, coord v i ≠ 0 := by
  classical
  by_contra! h
  obtain ⟨i, hi⟩ := v.toAdd.1.support.finite_toSet.exists_notMem
  have ht : v.toAdd.2 = 0 := by
    simpa [coord, Finsupp.notMem_support_iff.mp hi] using h i
  exact hv (translation_ext ht fun j => (h j).trans (coord_one j).symm)

private theorem span_deltas (K : Subgroup Translations)
    (hK : ∀ i : ℤ, delta i 1 ∈ K) : zeroTail ≤ K := by
  have hs (i : ℤ) (a : ZMod 3) : delta i a ∈ K := by
    fin_cases a
    · change delta i 0 ∈ K
      have he : delta i 0 = 1 := by simp [delta, ← ofAdd_zero]
      exact he ▸ K.one_mem
    · exact hK i
    · have e : delta i (2 : ZMod 3) = delta i 1 * delta i 1 := by
        refine translation_ext (by rfl) ?_
        intro j
        by_cases h : i = j <;> simp [h, one_add_one_eq_two]
      exact e ▸ K.mul_mem (hK i) (hK i)
  intro v hv
  change v.toAdd.2 = 0 at hv
  have e : v = ofAdd (v.toAdd.1, (0 : ZMod 3)) :=
    toAdd.injective (Prod.ext rfl hv)
  rw [e]
  generalize v.toAdd.1 = f
  induction f using Finsupp.induction with
  | zero => exact K.one_mem
  | single_add i a f _ _ ih =>
    have hm := K.mul_mem (hs i a) ih
    change ofAdd (Finsupp.single i a + f, (0 : ZMod 3) + 0) ∈ K at hm
    simpa only [add_zero] using hm

-- A sign change isolates a nonzero coordinate. Shifts then supply all the coordinate vectors.
private theorem contains_zeroTail (K : Subgroup Translations)
    (hstable : ∀ b v, v ∈ K → action b v ∈ K) (hK : K ≠ ⊥) : zeroTail ≤ K := by
  classical
  obtain ⟨v, hv, hv1⟩ : ∃ v ∈ K, v ≠ 1 := by
    by_contra! he
    exact hK (le_bot_iff.mp fun v hv => he v hv)
  obtain ⟨i, hi⟩ := exists_nonzero_coord hv1
  have hdelta : delta i (coord v i) ∈ K :=
    lamp_difference i v ▸ K.mul_mem (hstable (lamp i) v hv) (K.inv_mem hv)
  have h1 : delta i 1 ∈ K := by
    have ha : coord v i = 1 ∨ coord v i = -1 := by
      generalize coord v i = x at hi ⊢
      fin_cases x
      · exact False.elim (hi rfl)
      · exact Or.inl rfl
      · right
        change (2 : ZMod 3) = -1
        decide
    rcases ha with ha | ha
    · exact ha ▸ hdelta
    · have e : (delta i (coord v i))⁻¹ = delta i 1 := by
        refine translation_ext (by simp [toAdd_inv]) ?_
        intro j
        by_cases h : i = j
        · subst j
          simp [ha]
        · simp [h]
      exact e ▸ K.inv_mem hdelta
  apply span_deltas
  intro j
  simpa [shift_delta, add_comm i, sub_add_cancel] using hstable (step (j - i)) (delta i 1) h1

private noncomputable def tail : Ambient →* Multiplicative (ZMod 3) where
  toFun x := ofAdd x.left.toAdd.2
  map_one' := rfl
  map_mul' _ _ := rfl

private noncomputable abbrev Restricted : Subgroup Ambient := tail.ker

-- A maximal subgroup surjecting onto the lamplighter group contains all finite translations.
private theorem ambient_coatom (M : Subgroup Ambient) (hM : IsCoatom M) : M.FiniteIndex := by
  rcases factors_or_surjects hM with ⟨P, hP, rfl⟩ | hs
  · rw [Subgroup.finiteIndex_iff, P.index_comap_of_surjective rightHom_surjective]
    exact (lamplighter_coatom P hP).index_ne_zero
  · have h : zeroTail ≤ M.comap inl := by
      by_cases he : M.comap inl = ⊥
      · exact left_maximal hM zeroTail zeroTail_proper zeroTail_stable (he ▸ bot_le)
      · exact contains_zeroTail _ (fun b v hv => left_stable hs v hv b) he
    rw [Subgroup.finiteIndex_iff, semi_index hs]
    have : zeroTail.FiniteIndex := by
      unfold zeroTail
      infer_instance
    exact (Subgroup.finiteIndex_of_le h).index_ne_zero

set_option maxHeartbeats 1000000 in
private theorem lamplighter_generated (P : Subgroup Lamplighter)
    (hshift : step 1 ∈ P) (hlamp : lamp 0 ∈ P) : P = ⊤ := by
  have hs (i : ℤ) : step i ∈ P := by
    have he : (step 1) ^ i = step i := by
      unfold step
      rw [← map_zpow]
      congr 1
      apply toAdd.injective
      simp [toAdd_zpow]
    exact he ▸ P.zpow_mem hshift i
  have hl (i : ℤ) : lamp i ∈ P := by
    have he : step i * lamp 0 * (step i)⁻¹ = lamp i := by
      simp only [step, lamp, conj_inl, right_inr]
      apply congrArg (fun a => (inl a : Lamplighter))
      apply toAdd.injective
      change T i * T (0 : ℤ) = (T i : Lamps)
      simp
    exact he ▸ P.mul_mem (P.mul_mem (hs i) hlamp) (P.inv_mem (hs i))
  have hbase (a : Lamps) : inl (ofAdd a) ∈ P := by
    induction a using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      change (inl (ofAdd p * ofAdd q) : Lamplighter) ∈ P
      rw [map_mul]
      exact P.mul_mem hp hq
    | C_mul_T n a =>
      have h : a = 0 ∨ a = 1 := by fin_cases a; exact Or.inl rfl; exact Or.inr rfl
      rcases h with rfl | rfl
      · rw [map_zero, zero_mul]
        exact P.one_mem
      · simpa [lamp] using hl n
  apply top_unique
  intro x _
  rw [← inl_left_mul_inr_right x]
  exact P.mul_mem (hbase x.left.toAdd) (hs x.right.toAdd)

private theorem ambient_fg : Group.FG Ambient := by
  classical
  let generators : Finset Ambient := {inr (step 1), inr (lamp 0), inl (constant 1)}
  refine Group.fg_iff'.mpr ⟨generators.card, generators, rfl, ?_⟩
  let P : Subgroup Ambient := Subgroup.closure (generators : Set Ambient)
  change P = ⊤
  have hshift : inr (step 1) ∈ P := subset_closure (by simp [generators])
  have hlamp : inr (lamp 0) ∈ P := subset_closure (by simp [generators])
  have hconst : inl (constant 1) ∈ P := subset_closure (by simp [generators])
  have hright (b : Lamplighter) : inr b ∈ P := by
    have he := lamplighter_generated (P.comap inr) hshift hlamp
    change b ∈ P.comap inr
    exact he ▸ mem_top b
  have hstable (b : Lamplighter) (v : Translations) (hv : v ∈ P.comap inl) :
      action b v ∈ P.comap inl := by
    change inl (action b v) ∈ P
    rw [inl_aut]
    rw [map_inv]
    exact P.mul_mem (P.mul_mem (hright b) hv) (P.inv_mem (hright b))
  have hnontriv : P.comap inl ≠ ⊥ := by
    intro he
    have hh : constant 1 ∈ P.comap inl := hconst
    rw [he, mem_bot] at hh
    exact one_ne_zero (congrArg (fun v : Translations => v.toAdd.2) hh)
  have hzero := contains_zeroTail (P.comap inl) hstable hnontriv
  have hconstants (a : ZMod 3) : inl (constant a) ∈ P := by
    fin_cases a
    · exact P.one_mem
    · exact hconst
    · change inl (constant 2) ∈ P
      have he : constant 2 = constant 1 * constant 1 := by
        apply toAdd.injective
        change ((0 : Vec), (2 : ZMod 3)) = (0 + 0, 1 + 1)
        simp [one_add_one_eq_two]
      rw [he, map_mul]
      exact P.mul_mem hconst hconst
  have hleft (v : Translations) : inl v ∈ P := by
    let c := constant v.toAdd.2
    have hv : v * c⁻¹ ∈ zeroTail := by
      change v.toAdd.2 + -v.toAdd.2 = 0
      exact add_neg_cancel _
    have hh : inl (v * c⁻¹) ∈ P := hzero hv
    have hm := P.mul_mem hh (hconstants v.toAdd.2)
    simpa only [← map_mul, show constant v.toAdd.2 = c from rfl, inv_mul_cancel_right] using hm
  apply top_unique
  intro x _
  rw [← inl_left_mul_inr_right x]
  exact P.mul_mem (hleft x.left) (hright x.right)

private theorem restricted_fg : Restricted.FG := by
  have : Group.FG Ambient := ambient_fg
  have : Restricted.FiniteIndex := inferInstance
  exact (Group.fg_iff_subgroup_fg Restricted).mp inferInstance

private noncomputable def liftRight (b : Lamplighter) : Restricted := ⟨inr b, rfl⟩

private noncomputable def liftDelta (i : ℤ) : Restricted := ⟨inl (delta i 1), rfl⟩

private noncomputable def complement : Subgroup Restricted where
  carrier := {x | x.val.left = 1}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    change a.val.left = 1 at ha
    change b.val.left = 1 at hb
    change (a.val * b.val).left = 1
    simp [ha, hb]
  inv_mem' := by
    intro a ha
    change a.val.left = 1 at ha
    change a.val⁻¹.left = 1
    simp [ha]

private theorem complement_maximal : IsCoatom complement := by
  refine ⟨?_, ?_⟩
  · intro he
    have heq : delta 0 1 = 1 := show liftDelta 0 ∈ complement from he ▸ mem_top _
    simpa using congrArg (fun v => coord v 0) heq
  · intro K hK
    obtain ⟨x, hx, hxM⟩ := SetLike.exists_of_lt hK
    let P : Subgroup Ambient := K.map Restricted.subtype
    have hright (b : Lamplighter) : (inr b : Ambient) ∈ P :=
      ⟨liftRight b, hK.le (show liftRight b ∈ complement from rfl), rfl⟩
    have hs : P.map rightHom = ⊤ := top_unique fun b _ => ⟨inr b, hright b, rfl⟩
    have hxP : x.val ∈ P := ⟨x, hx, rfl⟩
    have hl : inl x.val.left ∈ P := by
      have he : x.val * (inr x.val.right)⁻¹ = inl x.val.left := by
        apply SemidirectProduct.ext <;> simp
      exact he ▸ P.mul_mem hxP (P.inv_mem (hright _))
    have hnontriv : P.comap inl ≠ ⊥ := by
      intro he
      apply hxM
      have hh : x.val.left ∈ P.comap inl := hl
      rwa [he, mem_bot] at hh
    have hzero := contains_zeroTail (P.comap inl) (fun b v hv => left_stable hs v hv b) hnontriv
    apply top_unique
    intro y _
    have hy0 : y.val.left ∈ zeroTail := y.property
    have hyl : inl y.val.left ∈ P := hzero hy0
    have hyP : y.val ∈ P := inl_left_mul_inr_right y.val ▸ P.mul_mem hyl (hright _)
    obtain ⟨z, hz, he⟩ := hyP
    exact (Subtype.ext he : z = y) ▸ hz

private theorem complement_infinite : ¬ complement.FiniteIndex := by
  intro h
  have hfinite : Finite (Restricted ⧸ complement) :=
    complement.finiteIndex_iff_finite_quotient.mp h
  let f : ℤ → Restricted ⧸ complement := fun i => QuotientGroup.mk (liftDelta i)
  have hf : Function.Injective f := by
    intro i j he
    have hmem := QuotientGroup.eq.mp he
    change ((inl (delta i 1) : Ambient)⁻¹ * inl (delta j 1)).left = 1 at hmem
    rw [← map_inv, ← map_mul, left_inl] at hmem
    have heq : delta i 1 = delta j 1 := inv_mul_eq_one.mp hmem
    by_contra hn
    have hh := congrArg (fun v => coord v i) heq
    simp [Ne.symm hn] at hh
  exact @not_finite _ (Infinite.of_injective f hf) hfinite

end Proof_S_mo_346410

open Proof_S_mo_346410 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346410.main) := by
  intro h
  exact complement_infinite (h Ambient ambient_fg ambient_coatom Restricted restricted_fg
    complement complement_maximal)
