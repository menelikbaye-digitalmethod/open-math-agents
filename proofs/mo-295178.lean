import OMAStatements.S_mo_295178

namespace OMA_mo_295178

open OMA.S_mo_295178

lemma withCoefficients_coeff {A : Type*} [CommRing A] {d : ℕ}
    (v : Fin (d + 1) → A) (k : ℕ) :
    (withCoefficients v).coeff k = if hk : k < d + 1 then v ⟨k, hk⟩ else 0 := by
  unfold withCoefficients
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      have hne : k ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · apply Finset.sum_eq_zero
    intro b _
    have hne : k ≠ b.val := by omega
    simp [hne]

lemma withCoefficients_natDegree_le {A : Type*} [CommRing A] {d : ℕ}
    (v : Fin (d + 1) → A) :
    (withCoefficients v).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [withCoefficients_coeff]
  rw [dif_neg (by omega)]

lemma withCoefficients_of_natDegree_le {A : Type*} [CommRing A] {d : ℕ}
    (p : Polynomial A) (hp : p.natDegree ≤ d) :
    withCoefficients (fun i : Fin (d + 1) => p.coeff i.val) = p := by
  ext k
  rw [withCoefficients_coeff]
  split_ifs with hk
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma withCoefficients_map {A B : Type*} [CommRing A] [CommRing B] {d : ℕ}
    (f : A →+* B) (v : Fin (d + 1) → A) :
    (withCoefficients v).map f = withCoefficients (fun i => f (v i)) := by
  ext k
  rw [Polynomial.coeff_map, withCoefficients_coeff, withCoefficients_coeff]
  split_ifs with hk
  · rfl
  · exact map_zero f

lemma map_genericResultant_ringHom {R A : Type*} [CommRing R] [CommRing A]
    (r s : ℕ) (f : MvPolynomial (Fin (r + 1) ⊕ Fin (s + 1)) R →+* A) :
    f (genericResultant R r s) =
      (withCoefficients (fun i : Fin (r + 1) => f (MvPolynomial.X (Sum.inl i)))).resultant
        (withCoefficients (fun j : Fin (s + 1) => f (MvPolynomial.X (Sum.inr j)))) r s := by
  unfold genericResultant
  rw [← Polynomial.resultant_map_map, withCoefficients_map, withCoefficients_map]

lemma mvPolynomial_map_genericResultant {R S : Type*} [CommRing R] [CommRing S]
    (r s : ℕ) (f : R →+* S) :
    MvPolynomial.map f (genericResultant R r s) = genericResultant S r s := by
  rw [map_genericResultant_ringHom]
  have h1 : (fun i : Fin (r + 1) =>
      (MvPolynomial.map f) (MvPolynomial.X (σ := Fin (r + 1) ⊕ Fin (s + 1)) (Sum.inl i))) =
      fun i : Fin (r + 1) => MvPolynomial.X (Sum.inl i) := by
    funext i
    exact MvPolynomial.map_X f (Sum.inl i)
  have h2 : (fun j : Fin (s + 1) =>
      (MvPolynomial.map f) (MvPolynomial.X (σ := Fin (r + 1) ⊕ Fin (s + 1)) (Sum.inr j))) =
      fun j : Fin (s + 1) => MvPolynomial.X (Sum.inr j) := by
    funext j
    exact MvPolynomial.map_X f (Sum.inr j)
  rw [h1, h2]
  rfl

lemma genericResultant_coeff_zero {R : Type*} [CommRing R] (r s : ℕ) (hr : 0 < r) :
    (genericResultant R r s).coeff 0 = 0 := by
  have h1 : (genericResultant R r s).coeff 0 =
      MvPolynomial.constantCoeff (genericResultant R r s) := by
    rw [MvPolynomial.constantCoeff_eq]
  rw [h1, map_genericResultant_ringHom]
  have hz1 : withCoefficients (fun i : Fin (r + 1) =>
      MvPolynomial.constantCoeff
        (MvPolynomial.X (R := R) (σ := Fin (r + 1) ⊕ Fin (s + 1)) (Sum.inl i))) = 0 := by
    ext k
    rw [withCoefficients_coeff]
    split_ifs <;> simp
  have hz2 : withCoefficients (fun j : Fin (s + 1) =>
      MvPolynomial.constantCoeff
        (MvPolynomial.X (R := R) (σ := Fin (r + 1) ⊕ Fin (s + 1)) (Sum.inr j))) = 0 := by
    ext k
    rw [withCoefficients_coeff]
    split_ifs <;> simp
  rw [hz1, hz2, Polynomial.resultant_zero_zero, zero_pow (by omega)]

lemma genericResultant_eval_one {R : Type*} [CommRing R] (r s : ℕ) (hs : 0 < s) :
    ∃ v : Fin (r + 1) ⊕ Fin (s + 1) → R,
      v (Sum.inr ⟨s, Nat.lt_succ_self s⟩) = 0 ∧
      MvPolynomial.eval v (genericResultant R r s) = 1 := by
  let v : Fin (r + 1) ⊕ Fin (s + 1) → R := fun x =>
    match x with
    | Sum.inl i => if i.val = r then 1 else 0
    | Sum.inr j => if j.val = 0 then 1 else 0
  refine ⟨v, ?_, ?_⟩
  · simp [v, Nat.ne_of_gt hs]
  · rw [map_genericResultant_ringHom]
    have hf : withCoefficients (fun i : Fin (r + 1) =>
        MvPolynomial.eval v (MvPolynomial.X (Sum.inl i))) = Polynomial.X ^ r := by
      ext k
      rw [withCoefficients_coeff, Polynomial.coeff_X_pow]
      simp only [MvPolynomial.eval_X, v]
      split_ifs <;> first | rfl | omega
    have hg : withCoefficients (fun j : Fin (s + 1) =>
        MvPolynomial.eval v (MvPolynomial.X (Sum.inr j))) = 1 := by
      ext k
      rw [withCoefficients_coeff, Polynomial.coeff_one]
      simp only [MvPolynomial.eval_X, v]
      split_ifs <;> first | rfl | omega
    rw [hf, hg, Polynomial.resultant_one_right, Polynomial.coeff_X_pow_self, one_pow]

/-! ### Vanishing lemma over an infinite domain -/

lemma mvPolynomial_eq_zero_of_eval_eq_zero_fin {L : Type*} [CommRing L] [IsDomain L] [Infinite L] :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) L),
      (∀ x : Fin n → L, MvPolynomial.eval x P = 0) → P = 0
  | 0, P, hP => by
    have h0 : P = MvPolynomial.C (MvPolynomial.eval Fin.elim0 P) := by
      have he : ∀ (Q : MvPolynomial (Fin 0) L),
          Q = MvPolynomial.C (MvPolynomial.eval Fin.elim0 Q) := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq =>
          rw [map_add, map_add, ← hp, ← hq]
        | mul_X p i _ => exact Fin.elim0 i
      exact he P
    rw [h0, hP Fin.elim0, map_zero]
  | n + 1, P, hP => by
    let e : Option (Fin n) ≃ Fin (n + 1) :=
      { toFun := fun o => match o with
          | none => 0
          | some i => i.succ
        invFun := Fin.cases none some
        left_inv := fun o => by cases o <;> rfl
        right_inv := fun i => Fin.cases rfl (fun _ => rfl) i }
    let Q : Polynomial (MvPolynomial (Fin n) L) :=
      MvPolynomial.optionEquivLeft L (Fin n) (MvPolynomial.rename e.symm P)
    have hQ : Q = 0 := by
      apply Polynomial.ext
      intro k
      rw [Polynomial.coeff_zero]
      apply mvPolynomial_eq_zero_of_eval_eq_zero_fin n (Q.coeff k)
      intro x
      have hpoly : Q.map (MvPolynomial.eval x) = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        refine Set.infinite_univ.mono ?_
        intro y _
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
        have hev := MvPolynomial.optionEquivLeft_elim_eval L (Fin n) x y (MvPolynomial.rename e.symm P)
        rw [← hev, MvPolynomial.eval_rename]
        exact hP _
      have := congr_arg (fun p : Polynomial L => p.coeff k) hpoly
      simpa [Polynomial.coeff_map] using this
    have hR : MvPolynomial.rename e.symm P = 0 :=
      (MvPolynomial.optionEquivLeft L (Fin n)).injective (by simpa [Q] using hQ)
    exact (MvPolynomial.renameEquiv L e.symm).injective (by simpa using hR)

lemma mvPolynomial_eq_zero_of_eval_eq_zero {σ L : Type*} [Fintype σ]
    [CommRing L] [IsDomain L] [Infinite L]
    (P : MvPolynomial σ L) (hP : ∀ x : σ → L, MvPolynomial.eval x P = 0) : P = 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  have h0 : MvPolynomial.rename e P = 0 := by
    apply mvPolynomial_eq_zero_of_eval_eq_zero_fin
    intro x
    rw [MvPolynomial.eval_rename]
    exact hP (x ∘ e)
  exact (MvPolynomial.renameEquiv L e).injective (by simpa using h0)

/-! ### Primality of monic linear polynomials and variables -/

lemma irreducible_X_add_C_domain {B : Type*} [CommRing B] [IsDomain B] (c : B) :
    Irreducible (Polynomial.X + Polynomial.C c) := by
  have hm : (Polynomial.X + Polynomial.C c).Monic := Polynomial.monic_X_add_C c
  have hd : (Polynomial.X + Polynomial.C c).natDegree = 1 := Polynomial.natDegree_X_add_C c
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := by
      intro ha
      rw [ha, zero_mul] at hab
      exact hm.ne_zero hab
    have hb0 : b ≠ 0 := by
      intro hb
      rw [hb, mul_zero] at hab
      exact hm.ne_zero hab
    have hdeg : a.natDegree + b.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hd]
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hm.leadingCoeff]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      refine isUnit_iff_exists_inv.mpr ⟨Polynomial.C b.leadingCoeff, ?_⟩
      rw [← map_mul]
      have hca : a.coeff 0 = a.leadingCoeff := by
        rw [Polynomial.leadingCoeff, ha]
      rw [hca, hlc, map_one]
    · right
      have hb : b.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
      refine isUnit_iff_exists_inv.mpr ⟨Polynomial.C a.leadingCoeff, ?_⟩
      rw [← map_mul, mul_comm]
      have hcb : b.coeff 0 = b.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hb]
      rw [hcb, hlc, map_one]

lemma prime_finset_prod_dvd {M ι : Type*} [CommMonoidWithZero M] [IsCancelMulZero M]
    (p : ι → M) (hp : ∀ i, Prime (p i)) (hnd : ∀ i j, i ≠ j → ¬ p i ∣ p j)
    (t : Finset ι) {f : M} (hf : ∀ i ∈ t, p i ∣ f) :
    (∏ i ∈ t, p i) ∣ f := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    obtain ⟨g, hg⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hpa : p a ∣ (∏ i ∈ s, p i) * g := by
      rw [← hg]
      exact hf a (Finset.mem_insert_self a s)
    rcases (hp a).dvd_or_dvd hpa with hprod | hg_dvd
    · exfalso
      obtain ⟨j, hjs, hj⟩ := ((hp a).dvd_finsetProd_iff _).mp hprod
      exact hnd a j (fun h => has (h ▸ hjs)) hj
    · obtain ⟨k, hk⟩ := hg_dvd
      refine ⟨k, ?_⟩
      rw [hg, hk, mul_left_comm, mul_assoc]

/-! ### Irreducibility of the generic resultant over any field -/

section FieldCase

variable (K : Type*) [Field K] (r s : ℕ)

private abbrev SrcIdx (r s : ℕ) := Fin (r + 1) ⊕ Fin (s + 1)
private abbrev SplitIdx (r s : ℕ) := Fin (r + 1) ⊕ Option (Fin s)

private noncomputable def splitF : Polynomial (MvPolynomial (SplitIdx r s) K) :=
  withCoefficients (fun i : Fin (r + 1) => MvPolynomial.X (Sum.inl i))

private noncomputable def splitMonicG : Polynomial (MvPolynomial (SplitIdx r s) K) :=
  ∏ j : Fin s, (Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inr (some j))))

private noncomputable def splitG : Polynomial (MvPolynomial (SplitIdx r s) K) :=
  Polynomial.C (MvPolynomial.X (Sum.inr none)) * splitMonicG K r s

private noncomputable def splitHom :
    MvPolynomial (SrcIdx r s) K →ₐ[K] MvPolynomial (SplitIdx r s) K :=
  MvPolynomial.aeval fun x =>
    match x with
    | Sum.inl i => MvPolynomial.X (Sum.inl i)
    | Sum.inr j => (splitG K r s).coeff j.val

private noncomputable def rootFactor (j : Fin s) : MvPolynomial (SplitIdx r s) K :=
  (splitF K r s).eval (MvPolynomial.X (Sum.inr (some j)))

private lemma splitMonicG_monic : (splitMonicG K r s).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)

private lemma splitMonicG_natDegree : (splitMonicG K r s).natDegree = s := by
  unfold splitMonicG
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
  simp

private lemma splitG_natDegree_le : (splitG K r s).natDegree ≤ s := by
  unfold splitG
  exact (Polynomial.natDegree_C_mul_le _ _).trans (splitMonicG_natDegree K r s).le

private lemma splitHom_genericResultant :
    splitHom K r s (genericResultant K r s) =
      (-1 : MvPolynomial (SplitIdx r s) K) ^ (r * s) *
        (MvPolynomial.X (Sum.inr none)) ^ r *
        ∏ j : Fin s, rootFactor K r s j := by
  have h1 := map_genericResultant_ringHom r s (splitHom K r s).toRingHom
  change splitHom K r s (genericResultant K r s) = _ at h1
  rw [h1]
  have hF : withCoefficients (fun i : Fin (r + 1) =>
      (splitHom K r s).toRingHom (MvPolynomial.X (Sum.inl i))) = splitF K r s := by
    simp [splitHom, splitF]
  have hG : withCoefficients (fun j : Fin (s + 1) =>
      (splitHom K r s).toRingHom (MvPolynomial.X (Sum.inr j))) = splitG K r s := by
    simpa [splitHom] using withCoefficients_of_natDegree_le (splitG K r s) (splitG_natDegree_le K r s)
  rw [hF, hG, splitG, Polynomial.resultant_C_mul_right]
  have hFdeg : (splitF K r s).natDegree ≤ r := withCoefficients_natDegree_le _
  let lin : Fin s → Polynomial (MvPolynomial (SplitIdx r s) K) :=
    fun j => Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inr (some j)))
  have hlead : (∏ j : Fin s, (lin j).leadingCoeff) ≠ 0 := by
    simp [lin, Polynomial.leadingCoeff_X_sub_C]
  have hprod := Polynomial.resultant_prod_right Finset.univ (splitF K r s) lin r hFdeg hlead
  have hmonic : splitMonicG K r s = ∏ j : Fin s, lin j := rfl
  have hnat : (∏ j : Fin s, lin j).natDegree = s := splitMonicG_natDegree K r s
  have hres : (splitF K r s).resultant (splitMonicG K r s) r s =
      ∏ j : Fin s, (splitF K r s).resultant (lin j) r (lin j).natDegree := by
    rw [hmonic]
    exact (congr_arg (fun n => (splitF K r s).resultant (∏ j : Fin s, lin j) r n) hnat.symm).trans hprod
  rw [hres]
  have hterm : ∀ j : Fin s,
      (splitF K r s).resultant (lin j) r (lin j).natDegree =
        (-1 : MvPolynomial (SplitIdx r s) K) ^ r * rootFactor K r s j := by
    intro j
    dsimp only [lin]
    rw [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_right _ _ _ hFdeg]
    rfl
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul]
  ring

private noncomputable def permSplit (σ : Equiv.Perm (Fin s)) :
    MvPolynomial (SplitIdx r s) K ≃ₐ[K] MvPolynomial (SplitIdx r s) K :=
  MvPolynomial.renameEquiv K (Equiv.sumCongr (Equiv.refl _) (Equiv.optionCongr σ))

private lemma permSplit_splitG (σ : Equiv.Perm (Fin s)) :
    (splitG K r s).map (permSplit K r s σ).toRingHom = splitG K r s := by
  unfold splitG splitMonicG
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
  have hnone : (permSplit K r s σ).toRingHom (MvPolynomial.X (Sum.inr none)) =
      MvPolynomial.X (Sum.inr none) := by
    simp [permSplit]
  rw [hnone]
  congr 1
  refine Fintype.prod_equiv σ _ _ fun j => ?_
  simp [permSplit]

private lemma permSplit_splitHom (σ : Equiv.Perm (Fin s)) (P : MvPolynomial (SrcIdx r s) K) :
    permSplit K r s σ (splitHom K r s P) = splitHom K r s P := by
  have hcomp : (permSplit K r s σ).toAlgHom.comp (splitHom K r s) = splitHom K r s := by
    apply MvPolynomial.algHom_ext
    intro x
    cases x with
    | inl i => simp [permSplit, splitHom]
    | inr j =>
      simp only [AlgHom.comp_apply, splitHom, MvPolynomial.aeval_X]
      change (permSplit K r s σ).toRingHom ((splitG K r s).coeff j.val) = _
      rw [← Polynomial.coeff_map, permSplit_splitG]
  exact AlgHom.congr_fun hcomp P

private lemma permSplit_rootFactor (σ : Equiv.Perm (Fin s)) (j : Fin s) :
    permSplit K r s σ (rootFactor K r s j) = rootFactor K r s (σ j) := by
  unfold rootFactor splitF
  change (permSplit K r s σ).toRingHom
    (Polynomial.eval (MvPolynomial.X (Sum.inr (some j)))
      (withCoefficients (fun i : Fin (r + 1) => MvPolynomial.X (Sum.inl i)))) = _
  rw [← Polynomial.eval_map_apply, withCoefficients_map]
  have hF : withCoefficients (fun i : Fin (r + 1) =>
      (permSplit K r s σ).toRingHom (MvPolynomial.X (Sum.inl i))) =
      withCoefficients (fun i : Fin (r + 1) => MvPolynomial.X (Sum.inl i)) := by
    simp [permSplit]
  rw [hF]
  simp [permSplit]

private lemma splitHom_injective : Function.Injective (splitHom K r s) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  have hι : Function.Injective ι := ι.injective
  let PL : MvPolynomial (SrcIdx r s) L := MvPolynomial.map ι P
  have hXPL : MvPolynomial.X (R := L) (σ := SrcIdx r s) (Sum.inr ⟨s, Nat.lt_succ_self s⟩) * PL = 0 := by
    apply mvPolynomial_eq_zero_of_eval_eq_zero
    intro x
    rw [map_mul, MvPolynomial.eval_X]
    by_cases hbs : x (Sum.inr ⟨s, Nat.lt_succ_self s⟩) = 0
    · rw [hbs, zero_mul]
    · suffices MvPolynomial.eval x PL = 0 by rw [this, mul_zero]
      let gx : Polynomial L := withCoefficients (fun j : Fin (s + 1) => x (Sum.inr j))
      have hgx_deg : gx.natDegree = s := by
        apply le_antisymm (withCoefficients_natDegree_le _)
        apply Polynomial.le_natDegree_of_ne_zero
        rw [withCoefficients_coeff, dif_pos (Nat.lt_succ_self s)]
        exact hbs
      have hgx_lc : gx.leadingCoeff = x (Sum.inr ⟨s, Nat.lt_succ_self s⟩) := by
        rw [Polynomial.leadingCoeff, hgx_deg, withCoefficients_coeff, dif_pos (Nat.lt_succ_self s)]
      have hsplits : gx.Splits := IsAlgClosed.splits gx
      have hcard : gx.roots.card = s := by
        rw [← hgx_deg]
        exact Polynomial.splits_iff_card_roots.mp hsplits
      let rootsList : List L := gx.roots.toList
      have hlen : rootsList.length = s := by
        simp [rootsList, hcard]
      let γ : Fin s → L := fun j => rootsList.get (j.cast hlen.symm)
      have hgx_eq : gx = Polynomial.C (x (Sum.inr ⟨s, Nat.lt_succ_self s⟩)) *
          ∏ j : Fin s, (Polynomial.X - Polynomial.C (γ j)) := by
        have hfact := hsplits.eq_prod_roots
        rw [hgx_lc] at hfact
        rw [hfact]
        congr 1
        have h1 : (Finset.univ.val.map γ) = gx.roots := by
          have hl : (List.ofFn γ : Multiset L) = gx.roots := by
            have : List.ofFn γ = rootsList := by
              apply List.ext_get (by simp [hlen])
              intro i hi1 hi2
              simp [γ]
            rw [this]
            exact Multiset.coe_toList gx.roots
          rw [← hl]
          simp [Fin.univ_val_map]
        have hmult : gx.roots.map (fun a => Polynomial.X - Polynomial.C a) =
            Finset.univ.val.map (fun j : Fin s => Polynomial.X - Polynomial.C (γ j)) := by
          rw [← h1, Multiset.map_map]
          rfl
        rw [hmult]
        rfl
      let y : SplitIdx r s → L := fun z =>
        match z with
        | Sum.inl i => x (Sum.inl i)
        | Sum.inr none => x (Sum.inr ⟨s, Nat.lt_succ_self s⟩)
        | Sum.inr (some j) => γ j
      have hev_splitG : (splitG K r s).map (MvPolynomial.eval₂Hom ι y) = gx := by
        rw [hgx_eq, splitG, splitMonicG, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
        simp [y]
      have hcomp : MvPolynomial.eval x PL = MvPolynomial.eval₂Hom ι y (splitHom K r s P) := by
        have hmap : MvPolynomial.eval x PL = MvPolynomial.eval₂Hom ι x P := by
          simp [PL, MvPolynomial.eval_map]
        rw [hmap]
        have hfun : ∀ Q : MvPolynomial (SrcIdx r s) K,
            MvPolynomial.eval₂Hom ι x Q = MvPolynomial.eval₂Hom ι y (splitHom K r s Q) := by
          intro Q
          induction Q using MvPolynomial.induction_on with
          | C a => simp [splitHom]
          | add p q hp hq => simp [map_add, hp, hq]
          | mul_X p v hp =>
            rw [map_mul, map_mul, map_mul, hp]
            congr 1
            cases v with
            | inl i => simp [splitHom, y]
            | inr j =>
              simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, splitHom,
                MvPolynomial.aeval_X]
              have hc := congr_arg (fun q : Polynomial L => q.coeff j.val) hev_splitG
              rw [Polynomial.coeff_map, withCoefficients_coeff, dif_pos j.isLt] at hc
              exact hc.symm
        exact hfun P
      rw [hcomp, hP, map_zero]
  have hPL : PL = 0 := by
    have hXne : (MvPolynomial.X (R := L) (σ := SrcIdx r s) (Sum.inr ⟨s, Nat.lt_succ_self s⟩)) ≠ 0 :=
      MvPolynomial.X_ne_zero _
    exact (mul_eq_zero.mp hXPL).resolve_left hXne
  exact MvPolynomial.map_injective ι hι (by simpa [PL] using hPL)

private lemma prime_rootFactor (j : Fin s) : Prime (rootFactor K r s j) := by
  let v0 : SplitIdx r s := Sum.inl ⟨0, Nat.succ_pos r⟩
  let e : MvPolynomial (SplitIdx r s) K ≃ₐ[K]
      Polynomial (MvPolynomial {x : SplitIdx r s // x ≠ v0} K) :=
    (MvPolynomial.renameEquiv K (Equiv.optionSubtypeNe v0).symm).trans
      (MvPolynomial.optionEquivLeft K {x : SplitIdx r s // x ≠ v0})
  have he_v0 : e (MvPolynomial.X v0) = Polynomial.X := by
    simp [e]
  have he_ne : ∀ w (hw : w ≠ v0), e (MvPolynomial.X w) =
      Polynomial.C (MvPolynomial.X ⟨w, hw⟩) := by
    intro w hw
    simp [e, Equiv.optionSubtypeNe_symm_of_ne hw]
  have hrj : rootFactor K r s j =
      MvPolynomial.X v0 + ∑ k : Fin r,
        MvPolynomial.X (Sum.inl k.succ) * (MvPolynomial.X (Sum.inr (some j))) ^ k.succ.val := by
    unfold rootFactor splitF withCoefficients
    rw [Polynomial.eval_finsetSum, Fin.sum_univ_succ]
    simp [v0]
  let c : MvPolynomial {x : SplitIdx r s // x ≠ v0} K :=
    ∑ k : Fin r,
      MvPolynomial.X ⟨Sum.inl k.succ, by simp [v0, Fin.succ_ne_zero]⟩ *
        (MvPolynomial.X ⟨Sum.inr (some j), by simp [v0]⟩) ^ k.succ.val
  have he_rf : e (rootFactor K r s j) = Polynomial.X + Polynomial.C c := by
    rw [hrj, map_add, he_v0, map_sum, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, map_pow, he_ne _ (by simp [v0, Fin.succ_ne_zero]),
      he_ne _ (by simp [v0]), ← map_pow, ← map_mul]
  have hirr : Irreducible (e (rootFactor K r s j)) := by
    rw [he_rf]
    exact irreducible_X_add_C_domain c
  have hirr' : Irreducible (rootFactor K r s j) :=
    (MulEquiv.irreducible_iff e.toMulEquiv).mp hirr
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr'

private lemma not_dvd_rootFactor (hr : 0 < r) {j k : Fin s} (hjk : j ≠ k) :
    ¬ rootFactor K r s j ∣ rootFactor K r s k := by
  let v0 : SplitIdx r s := Sum.inl ⟨0, Nat.succ_pos r⟩
  let τ := {x : SplitIdx r s // x ≠ v0}
  let e : MvPolynomial (SplitIdx r s) K ≃ₐ[K] Polynomial (MvPolynomial τ K) :=
    (MvPolynomial.renameEquiv K (Equiv.optionSubtypeNe v0).symm).trans
      (MvPolynomial.optionEquivLeft K τ)
  have he_v0 : e (MvPolynomial.X v0) = Polynomial.X := by simp [e]
  have he_ne : ∀ w (hw : w ≠ v0), e (MvPolynomial.X w) =
      Polynomial.C (MvPolynomial.X (R := K) (σ := τ) ⟨w, hw⟩) := by
    intro w hw; simp [e, Equiv.optionSubtypeNe_symm_of_ne hw]
  let cOf : Fin s → MvPolynomial τ K := fun m =>
    ∑ i : Fin r,
      MvPolynomial.X (R := K) (σ := τ) ⟨Sum.inl i.succ, by simp [v0, Fin.succ_ne_zero]⟩ *
        (MvPolynomial.X (R := K) (σ := τ) ⟨Sum.inr (some m), by simp [v0]⟩) ^ i.succ.val
  have he_rf : ∀ m : Fin s, e (rootFactor K r s m) = Polynomial.X + Polynomial.C (cOf m) := by
    intro m
    have hrm : rootFactor K r s m =
        MvPolynomial.X v0 + ∑ i : Fin r,
          MvPolynomial.X (Sum.inl i.succ) * (MvPolynomial.X (Sum.inr (some m))) ^ i.succ.val := by
      unfold rootFactor splitF withCoefficients
      rw [Polynomial.eval_finsetSum, Fin.sum_univ_succ]
      simp [v0]
    rw [hrm, map_add, he_v0, map_sum, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_pow, he_ne _ (by simp [v0, Fin.succ_ne_zero]),
      he_ne _ (by simp [v0]), ← map_pow, ← map_mul]
  rintro ⟨q, hq⟩
  have hqe : e (rootFactor K r s k) = e (rootFactor K r s j) * e q := by
    rw [hq, map_mul]
  rw [he_rf k, he_rf j] at hqe
  have heq_ne : e q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hqe
    exact (Polynomial.monic_X_add_C (cOf k)).ne_zero hqe
  have hdeg : (e q).natDegree = 0 := by
    have h1 := congr_arg Polynomial.natDegree hqe
    rw [Polynomial.natDegree_X_add_C,
      Polynomial.natDegree_mul (Polynomial.monic_X_add_C (cOf j)).ne_zero heq_ne,
      Polynomial.natDegree_X_add_C] at h1
    omega
  have hlc : (e q).leadingCoeff = 1 := by
    have h1 := congr_arg Polynomial.leadingCoeff hqe
    rw [(Polynomial.monic_X_add_C (cOf k)).leadingCoeff, Polynomial.leadingCoeff_mul,
      (Polynomial.monic_X_add_C (cOf j)).leadingCoeff, one_mul] at h1
    exact h1.symm
  have heq1 : e q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    have h0 : (e q).coeff 0 = (e q).leadingCoeff := by rw [Polynomial.leadingCoeff, hdeg]
    rw [h0, hlc, map_one]
  rw [heq1, mul_one] at hqe
  have hck : cOf k = cOf j := by
    have h0 := congr_arg (fun p => p.coeff 0) hqe
    simpa using h0
  let w : τ → K := fun z =>
    match z.1 with
    | Sum.inl i => if i.val = 1 then 1 else 0
    | Sum.inr none => 0
    | Sum.inr (some m) => if m = j then 1 else 0
  have hevj : MvPolynomial.eval w (cOf j) = 1 := by
    simp only [cOf, map_sum, map_mul, map_pow, MvPolynomial.eval_X, w]
    rw [Finset.sum_eq_single ⟨0, hr⟩]
    · simp
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hevk : MvPolynomial.eval w (cOf k) = 0 := by
    simp only [cOf, map_sum, map_mul, map_pow, MvPolynomial.eval_X, w]
    apply Finset.sum_eq_zero
    intro i _
    have hkj : k ≠ j := hjk.symm
    simp [hkj, zero_pow (Nat.succ_ne_zero i.val)]
  have h01 : (0 : K) = 1 := by
    rw [← hevk, hck, hevj]
  exact zero_ne_one h01

private lemma prime_bs : Prime (MvPolynomial.X (R := K) (σ := SplitIdx r s) (Sum.inr none)) := by
  let v0 : SplitIdx r s := Sum.inr none
  let e : MvPolynomial (SplitIdx r s) K ≃ₐ[K]
      Polynomial (MvPolynomial {x : SplitIdx r s // x ≠ v0} K) :=
    (MvPolynomial.renameEquiv K (Equiv.optionSubtypeNe v0).symm).trans
      (MvPolynomial.optionEquivLeft K {x : SplitIdx r s // x ≠ v0})
  have he_v0 : e (MvPolynomial.X v0) = Polynomial.X + Polynomial.C 0 := by
    simp [e]
  have hirr : Irreducible (e (MvPolynomial.X v0)) := by
    rw [he_v0]
    exact irreducible_X_add_C_domain 0
  have hirr' : Irreducible (MvPolynomial.X (R := K) (σ := SplitIdx r s) v0) :=
    (MulEquiv.irreducible_iff e.toMulEquiv).mp hirr
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr'

lemma irreducible_genericResultant_field (hr : 0 < r) (hs : 0 < s) :
    Irreducible (genericResultant K r s) := by
  refine ⟨?_, ?_⟩
  · intro hu
    have hc := (MvPolynomial.isUnit_iff.mp hu).1
    rw [genericResultant_coeff_zero r s hr] at hc
    exact not_isUnit_zero hc
  · intro P Q hPQ
    suffices h : ∀ (A B : MvPolynomial (SrcIdx r s) K),
        genericResultant K r s = A * B →
        rootFactor K r s ⟨0, hs⟩ ∣ splitHom K r s A →
        IsUnit B by
      have hmap : splitHom K r s P * splitHom K r s Q =
          (-1 : MvPolynomial (SplitIdx r s) K) ^ (r * s) *
            (MvPolynomial.X (Sum.inr none)) ^ r *
            ∏ j : Fin s, rootFactor K r s j := by
        rw [← map_mul, ← hPQ, splitHom_genericResultant]
      have hdvd0 : rootFactor K r s ⟨0, hs⟩ ∣ splitHom K r s P * splitHom K r s Q := by
        rw [hmap]
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)) _
      rcases (prime_rootFactor K r s ⟨0, hs⟩).dvd_or_dvd hdvd0 with hP | hQ
      · exact Or.inr (h P Q hPQ hP)
      · exact Or.inl (h Q P (hPQ.trans (mul_comm P Q)) hQ)
    intro A B hAB hdvd0
    have hall : ∀ j : Fin s, rootFactor K r s j ∣ splitHom K r s A := by
      intro j
      obtain ⟨t, ht⟩ := hdvd0
      refine ⟨permSplit K r s (Equiv.swap ⟨0, hs⟩ j) t, ?_⟩
      have h1 := congr_arg (permSplit K r s (Equiv.swap ⟨0, hs⟩ j)) ht
      rw [permSplit_splitHom, map_mul, permSplit_rootFactor, Equiv.swap_apply_left] at h1
      exact h1
    have hprod_dvd : (∏ j : Fin s, rootFactor K r s j) ∣ splitHom K r s A :=
      prime_finset_prod_dvd (rootFactor K r s) (prime_rootFactor K r s)
        (fun i j hij => not_dvd_rootFactor K r s hr hij) Finset.univ (fun i _ => hall i)
    obtain ⟨H, hH⟩ := hprod_dvd
    have hmap : splitHom K r s A * splitHom K r s B =
        (-1 : MvPolynomial (SplitIdx r s) K) ^ (r * s) *
          (MvPolynomial.X (Sum.inr none)) ^ r *
          ∏ j : Fin s, rootFactor K r s j := by
      rw [← map_mul, ← hAB, splitHom_genericResultant]
    have hprod_ne : (∏ j : Fin s, rootFactor K r s j) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      exact (prime_rootFactor K r s j).ne_zero
    have hHB : H * splitHom K r s B =
        (-1 : MvPolynomial (SplitIdx r s) K) ^ (r * s) *
          (MvPolynomial.X (Sum.inr none)) ^ r := by
      apply mul_right_cancel₀ hprod_ne
      calc
        H * splitHom K r s B * ∏ j : Fin s, rootFactor K r s j
            = (∏ j : Fin s, rootFactor K r s j) * H * splitHom K r s B := by ring
        _ = splitHom K r s A * splitHom K r s B := by rw [← hH]
        _ = (-1) ^ (r * s) * (MvPolynomial.X (Sum.inr none)) ^ r *
              ∏ j : Fin s, rootFactor K r s j := hmap
    have hBdvd : splitHom K r s B ∣ (MvPolynomial.X (Sum.inr none)) ^ r := by
      refine ⟨(-1 : MvPolynomial (SplitIdx r s) K) ^ (r * s) * H, ?_⟩
      calc
        (MvPolynomial.X (R := K) (σ := SplitIdx r s) (Sum.inr none)) ^ r
            = (-1) ^ (r * s) * ((-1) ^ (r * s) * (MvPolynomial.X (Sum.inr none)) ^ r) := by
              rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
              simp
        _ = (-1) ^ (r * s) * (H * splitHom K r s B) := by rw [← hHB]
        _ = splitHom K r s B * ((-1) ^ (r * s) * H) := by ring
    obtain ⟨k, _, hk⟩ := (dvd_prime_pow (prime_bs K r s) r).mp hBdvd
    obtain ⟨u, hu⟩ := hk
    let ui : MvPolynomial (SplitIdx r s) K := ↑(u⁻¹)
    have huinv : splitHom K r s B = ui * (MvPolynomial.X (Sum.inr none)) ^ k := by
      calc
        splitHom K r s B = splitHom K r s B * ((u : MvPolynomial (SplitIdx r s) K) * ui) := by
            simp [ui]
        _ = (splitHom K r s B * (u : MvPolynomial (SplitIdx r s) K)) * ui := by ring
        _ = (MvPolynomial.X (Sum.inr none)) ^ k * ui := by rw [hu]
        _ = ui * (MvPolynomial.X (Sum.inr none)) ^ k := by ring
    obtain ⟨c, hc_unit, huc⟩ :=
      MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (u⁻¹).isUnit
    have huic : ui = MvPolynomial.C c := huc
    have hbs_img : splitHom K r s (MvPolynomial.X (Sum.inr ⟨s, Nat.lt_succ_self s⟩)) =
        MvPolynomial.X (Sum.inr none) := by
      simp only [splitHom, MvPolynomial.aeval_X, splitG, Polynomial.coeff_C_mul]
      have hlc : (splitMonicG K r s).coeff s = 1 := by
        calc
          (splitMonicG K r s).coeff s = (splitMonicG K r s).coeff (splitMonicG K r s).natDegree := by
            rw [splitMonicG_natDegree]
          _ = (splitMonicG K r s).leadingCoeff := rfl
          _ = 1 := (splitMonicG_monic K r s).leadingCoeff
      rw [hlc, mul_one]
    have hB_eq : B = MvPolynomial.C c * (MvPolynomial.X (Sum.inr ⟨s, Nat.lt_succ_self s⟩)) ^ k := by
      apply splitHom_injective K r s
      rw [map_mul, map_pow, hbs_img, huinv, huic]
      simp [splitHom]
    cases k with
    | zero =>
      rw [hB_eq, pow_zero, mul_one]
      exact hc_unit.map MvPolynomial.C
    | succ k' =>
      exfalso
      obtain ⟨v, hv0, hv1⟩ := genericResultant_eval_one (R := K) r s hs
      have hRes := congr_arg (MvPolynomial.eval v) hAB
      rw [hv1, map_mul, hB_eq, map_mul, map_pow, MvPolynomial.eval_X, hv0,
        zero_pow (Nat.succ_ne_zero k'), mul_zero, mul_zero] at hRes
      exact one_ne_zero hRes

end FieldCase

/-! ### Reduction from arbitrary commutative rings to fields -/

lemma isUnit_of_forall_notMem_prime {R : Type*} [CommRing R] {x : R}
    (hx : ∀ p : PrimeSpectrum R, x ∉ p.asIdeal) : IsUnit x := by
  by_contra hnu
  have htop : Ideal.span ({x} : Set R) ≠ ⊤ := by
    rw [ne_eq, Ideal.span_singleton_eq_top]
    exact hnu
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span ({x} : Set R)) htop
  exact hx ⟨M, hM.isPrime⟩ (hle (Ideal.subset_span (Set.mem_singleton x)))

lemma isNilpotent_of_forall_mem_prime {R : Type*} [CommRing R] {x : R}
    (hx : ∀ p : PrimeSpectrum R, x ∈ p.asIdeal) : IsNilpotent x := by
  rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
  intro J hJ
  exact hx ⟨J, hJ⟩

lemma main_proof : ∀ (R : Type*) [CommRing R] (r s : ℕ), 0 < r → 0 < s →
    (Irreducible (genericResultant R r s) ↔ ConnectedSpace (PrimeSpectrum R)) := by
  intro R _ r s hr hs
  constructor
  · intro hirr
    have hnt : Nontrivial R := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hirr.not_isUnit (isUnit_of_subsingleton _)
    have hne : Nonempty (PrimeSpectrum R) := by
      obtain ⟨M, hM⟩ := Ideal.exists_maximal R
      exact ⟨⟨M, hM.isPrime⟩⟩
    rw [connectedSpace_iff_clopen]
    refine ⟨hne, fun U hU => ?_⟩
    obtain ⟨e, f, hef_mul, hef_add, hUe, hUf⟩ :=
      PrimeSpectrum.exists_mul_eq_zero_add_eq_one_basicOpen_eq_of_isClopen hU
    have he2 : e * e = e := by
      have := congr_arg (e * ·) hef_add
      simp only [mul_add, hef_mul, add_zero, mul_one] at this
      exact this
    have hf2 : f * f = f := by
      have := congr_arg (f * ·) hef_add
      simp only [mul_add, mul_comm f e, hef_mul, zero_add, mul_one] at this
      exact this
    set D := genericResultant R r s
    have hfac : D = (MvPolynomial.C e * D + MvPolynomial.C f) *
        (MvPolynomial.C f * D + MvPolynomial.C e) := by
      symm
      calc
        (MvPolynomial.C e * D + MvPolynomial.C f) * (MvPolynomial.C f * D + MvPolynomial.C e)
            = MvPolynomial.C (e * f) * (D * D) +
              MvPolynomial.C (e * e + f * f) * D + MvPolynomial.C (f * e) := by
              simp only [map_mul, map_add]
              ring
        _ = MvPolynomial.C 0 * (D * D) + MvPolynomial.C (e + f) * D + MvPolynomial.C 0 := by
              rw [hef_mul, mul_comm f e, hef_mul, he2, hf2]
        _ = D := by rw [hef_add]; simp
    rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
    · left
      have hc := (MvPolynomial.isUnit_iff.mp hu1).1
      have hcval : (MvPolynomial.C e * D + MvPolynomial.C f).coeff 0 = f := by
        rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, genericResultant_coeff_zero r s hr,
          mul_zero, zero_add, MvPolynomial.coeff_C, if_pos rfl]
      rw [hcval] at hc
      have he0 : e = 0 := by
        obtain ⟨u, hu⟩ := hc
        calc
          e = e * (f * (u⁻¹ : Rˣ)) := by rw [← hu, Units.mul_inv, mul_one]
          _ = (e * f) * (u⁻¹ : Rˣ) := by ring
          _ = 0 := by rw [hef_mul, zero_mul]
      rw [hUe, he0]
      simp
    · right
      have hc := (MvPolynomial.isUnit_iff.mp hu2).1
      have hcval : (MvPolynomial.C f * D + MvPolynomial.C e).coeff 0 = e := by
        rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, genericResultant_coeff_zero r s hr,
          mul_zero, zero_add, MvPolynomial.coeff_C, if_pos rfl]
      rw [hcval] at hc
      have hf0 : f = 0 := by
        obtain ⟨u, hu⟩ := hc
        calc
          f = f * (e * (u⁻¹ : Rˣ)) := by rw [← hu, Units.mul_inv, mul_one]
          _ = (e * f) * (u⁻¹ : Rˣ) := by ring
          _ = 0 := by rw [hef_mul, zero_mul]
      have hUc : Uᶜ = ∅ := by
        rw [hUf, hf0]
        simp
      exact Set.compl_empty_iff.mp hUc
  · intro hconn
    have hne : Nonempty (PrimeSpectrum R) := hconn.toNonempty
    have hnt : Nontrivial R := by
      obtain ⟨p⟩ := hne
      exact ⟨⟨0, 1, fun h => p.isPrime.ne_top
        ((Ideal.eq_top_iff_one p.asIdeal).mpr (h ▸ p.asIdeal.zero_mem))⟩⟩
    refine ⟨?_, ?_⟩
    · intro hu
      have hc := (MvPolynomial.isUnit_iff.mp hu).1
      rw [genericResultant_coeff_zero r s hr] at hc
      exact not_isUnit_zero hc
    · intro P Q hPQ
      let cP : R := P.coeff 0
      let cQ : R := Q.coeff 0
      have hcPQ : cP * cQ = 0 := by
        have h0 := congr_arg MvPolynomial.constantCoeff hPQ
        rw [map_mul, MvPolynomial.constantCoeff_eq, genericResultant_coeff_zero r s hr] at h0
        exact h0.symm
      have hfiber : ∀ p : PrimeSpectrum R,
          (cP ∉ p.asIdeal ∧ ∀ d ≠ 0, P.coeff d ∈ p.asIdeal) ∨
          (cQ ∉ p.asIdeal ∧ ∀ d ≠ 0, Q.coeff d ∈ p.asIdeal) := by
        intro p
        have : p.asIdeal.IsPrime := p.isPrime
        let K := FractionRing (R ⧸ p.asIdeal)
        let π : R →+* K :=
          (algebraMap (R ⧸ p.asIdeal) K).comp (Ideal.Quotient.mk p.asIdeal)
        have hker : ∀ x : R, π x = 0 ↔ x ∈ p.asIdeal := by
          intro x
          simp only [π, RingHom.comp_apply]
          rw [map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ p.asIdeal) K),
            Ideal.Quotient.eq_zero_iff_mem]
        have hmap : genericResultant K r s = MvPolynomial.map π P * MvPolynomial.map π Q := by
          rw [← map_mul, ← hPQ, mvPolynomial_map_genericResultant]
        rcases (irreducible_genericResultant_field K r s hr hs).isUnit_or_isUnit hmap with huP | huQ
        · left
          rw [MvPolynomial.isUnit_iff] at huP
          refine ⟨?_, ?_⟩
          · intro hmem
            have h0 : (MvPolynomial.map π P).coeff 0 = 0 := by
              rw [MvPolynomial.coeff_map]
              exact (hker cP).mpr hmem
            rw [h0] at huP
            exact not_isUnit_zero huP.1
          · intro d hd
            have hnil := huP.2 d hd
            rw [MvPolynomial.coeff_map] at hnil
            exact (hker (P.coeff d)).mp (IsReduced.eq_zero _ hnil)
        · right
          rw [MvPolynomial.isUnit_iff] at huQ
          refine ⟨?_, ?_⟩
          · intro hmem
            have h0 : (MvPolynomial.map π Q).coeff 0 = 0 := by
              rw [MvPolynomial.coeff_map]
              exact (hker cQ).mpr hmem
            rw [h0] at huQ
            exact not_isUnit_zero huQ.1
          · intro d hd
            have hnil := huQ.2 d hd
            rw [MvPolynomial.coeff_map] at hnil
            exact (hker (Q.coeff d)).mp (IsReduced.eq_zero _ hnil)
      have hcompl : (PrimeSpectrum.basicOpen cP : Set (PrimeSpectrum R))ᶜ =
          (PrimeSpectrum.basicOpen cQ : Set (PrimeSpectrum R)) := by
        ext p
        simp only [Set.mem_compl_iff, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, not_not]
        constructor
        · intro hcPp
          rcases hfiber p with ⟨hnot, _⟩ | ⟨hnot, _⟩
          · exact absurd hcPp hnot
          · exact hnot
        · intro hcQp
          exact (p.isPrime.mem_or_mem (hcPQ ▸ p.asIdeal.zero_mem)).resolve_right hcQp
      have hclopen : IsClopen (PrimeSpectrum.basicOpen cP : Set (PrimeSpectrum R)) := by
        refine ⟨?_, PrimeSpectrum.isOpen_basicOpen⟩
        rw [← isOpen_compl_iff, hcompl]
        exact PrimeSpectrum.isOpen_basicOpen
      rcases (connectedSpace_iff_clopen.mp hconn).2 _ hclopen with hempty | huniv
      · right
        have hQuniv : ∀ p : PrimeSpectrum R, cQ ∉ p.asIdeal := by
          intro p
          have hp : p ∈ (PrimeSpectrum.basicOpen cP : Set (PrimeSpectrum R))ᶜ := by
            simp [hempty]
          rw [hcompl] at hp
          exact (PrimeSpectrum.mem_basicOpen cQ p).mp hp
        rw [MvPolynomial.isUnit_iff]
        refine ⟨isUnit_of_forall_notMem_prime hQuniv, fun d hd => ?_⟩
        apply isNilpotent_of_forall_mem_prime
        intro p
        have hcPp : cP ∈ p.asIdeal := by
          have hp : p ∉ (PrimeSpectrum.basicOpen cP : Set (PrimeSpectrum R)) := by
            rw [hempty]
            exact Set.notMem_empty p
          simpa [PrimeSpectrum.mem_basicOpen] using hp
        rcases hfiber p with ⟨hnot, _⟩ | ⟨_, hall⟩
        · exact absurd hcPp hnot
        · exact hall d hd
      · left
        have hPuniv : ∀ p : PrimeSpectrum R, cP ∉ p.asIdeal := by
          intro p
          have hp : p ∈ (PrimeSpectrum.basicOpen cP : Set (PrimeSpectrum R)) := by
            rw [huniv]
            trivial
          exact (PrimeSpectrum.mem_basicOpen cP p).mp hp
        rw [MvPolynomial.isUnit_iff]
        refine ⟨isUnit_of_forall_notMem_prime hPuniv, fun d hd => ?_⟩
        apply isNilpotent_of_forall_mem_prime
        intro p
        have hcQp : cQ ∈ p.asIdeal := by
          have hp : p ∉ (PrimeSpectrum.basicOpen cQ : Set (PrimeSpectrum R)) := by
            rw [← hcompl, huniv, Set.compl_univ]
            exact Set.notMem_empty p
          simpa [PrimeSpectrum.mem_basicOpen] using hp
        rcases hfiber p with ⟨_, hall⟩ | ⟨hnot, _⟩
        · exact hall d hd
        · exact absurd hcQp hnot

end OMA_mo_295178

theorem OMA.solution : type_of% @OMA.S_mo_295178.main :=
  OMA_mo_295178.main_proof
