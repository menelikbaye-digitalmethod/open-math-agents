import OMAStatements.S_mo_500810

namespace OMA.MO500810

namespace Branches

open scoped Classical

abbrev P := Nat.Primes
abbrev X := Option (P × Bool)

-- A subbasic open omits the closed point, or both points, at one prime.
def cut (p : P) (both : Bool) : Set X :=
  {x | x ≠ some (p, true) ∧ (both = true → x ≠ some (p, false))}

instance branchSpace : TopologicalSpace X :=
  TopologicalSpace.generateFrom {U | ∃ p b, U = cut p b}

lemma cut_open (p : P) (b : Bool) : IsOpen (cut p b) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨p, b, rfl⟩

lemma continuous_to {Y : Type*} [TopologicalSpace Y] (f : Y → X)
    (h : ∀ p b, IsOpen (f ⁻¹' cut p b)) : Continuous f :=
  continuous_generateFrom_iff.mpr (by rintro U ⟨p, b, rfl⟩; exact h p b)

lemma open_of_finite (U : Set X) (T : Finset P) (hnone : none ∈ U)
    (hbranch : ∀ p, some (p, true) ∈ U → some (p, false) ∈ U)
    (hout : ∀ p, p ∉ T → ∀ b, some (p,b) ∈ U) : IsOpen U := by
  let V (p : P) : Set X :=
    if some (p, false) ∈ U then
      if some (p, true) ∈ U then Set.univ else cut p false
    else cut p true
  have hopen (p : P) : IsOpen (V p) := by
    dsimp [V]
    split_ifs <;> first | exact isOpen_univ | apply cut_open
  have hU : U = ⋂ p ∈ T, V p := by
    ext x
    simp only [Set.mem_iInter]
    cases x with
    | none =>
        simpa [hnone] using show ∀ i ∈ T, none ∈ V i by
          intro i hi
          dsimp [V]
          split_ifs <;> simp [cut]
    | some y =>
        rcases y with ⟨p, b⟩
        have same : some (p, b) ∈ V p ↔ some (p, b) ∈ U := by
          cases b <;> dsimp [V] <;> split_ifs with h₀ h₁ <;>
            simp [cut, *] at *
          exact fun h => h₀ (hbranch _ h)
        constructor
        · intro hx i hi
          by_cases h : p = i
          · subst i; exact same.mpr hx
          · dsimp [V]
            split_ifs <;> simp [cut, h]
        · intro hx
          by_cases hp : p ∈ T
          · exact same.mp (hx p hp)
          · exact hout p hp b
  rw [hU]
  exact isOpen_biInter_finset fun p _ => hopen p

lemma eq_of_tests {x y : X}
    (D : ∀ p, (∃ b, x = some (p,b)) ↔ ∃ b, y = some (p,b))
    (E : ∀ p, x = some (p,true) ↔ y = some (p,true)) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y =>
      obtain ⟨_, h⟩ := (D y.1).mpr ⟨y.2, rfl⟩
      cases h
  | some a =>
    rcases a with ⟨p, b⟩
    obtain ⟨c, rfl⟩ := (D p).mp ⟨b, rfl⟩
    cases b <;> cases c <;> simp_all

end Branches

namespace SpaProof

open OMA.S_mo_500810
open IsDedekindDomain
open Valuation
open scoped Classical

abbrev P := Nat.Primes

private def pInt (p : P) : ℤ := p.val

private lemma pPrime (p : P) : Prime (pInt p) := by
  exact Nat.prime_iff_prime_int.mp p.property

private lemma pNe (p : P) : pInt p ≠ 0 := (pPrime p).ne_zero

private def height (p : P) : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {pInt p}
  isPrime := (Ideal.span_singleton_prime (pNe p)).mpr (pPrime p)
  ne_bot := by simpa using pNe p

private lemma intPrimeClass (I : Ideal ℤ) [I.IsPrime] (h : I ≠ ⊥) :
    ∃ p : P, I = Ideal.span {pInt p} := by
  let x := Submodule.IsPrincipal.generator I
  have hx : Prime x := Submodule.IsPrincipal.prime_generator_of_isPrime I h
  refine ⟨⟨x.natAbs, Int.prime_iff_natAbs_prime.mp hx⟩, ?_⟩
  rw [← Ideal.span_singleton_generator I]
  exact Ideal.span_singleton_eq_span_singleton.mpr
    (Int.associated_iff_natAbs.mpr (Int.natAbs_natCast _).symm)

noncomputable abbrev generic : SpaZ :=
  ⟨ValuativeRel.trivialRel, fun x => by change (if (1 : ℤ) = 0 then x = 0 else True); simp⟩

noncomputable abbrev adic (p : P) : SpaZ :=
  ⟨ValuativeRel.ofValuation (height p).intValuation, fun x => by
    exact (height p).intValuation_le_one x |>.trans_eq (map_one _).symm⟩

noncomputable abbrev residue (p : P) : SpaZ := by
  let I := (height p).asIdeal
  letI : I.IsPrime := (height p).isPrime
  let v : Valuation (ℤ ⧸ I) (WithZero (Multiplicative ℤ)) := 1
  refine ⟨ValuativeRel.ofValuation (v.comap (Ideal.Quotient.mk I)), fun x => ?_⟩
  change (v.comap (Ideal.Quotient.mk I)) x ≤ (v.comap (Ideal.Quotient.mk I)) 1
  rw [map_one]
  exact Valuation.one_apply_le_one (Γ₀ := WithZero (Multiplicative ℤ)) (Ideal.Quotient.mk I x)

private noncomputable abbrev val (z : SpaZ) :=
  @ValuativeRel.valuation ℤ _ z.val

private lemma val_vle (z : SpaZ) (x y : ℤ) :
    z.val.vle x y ↔ val z x ≤ val z y := by
  letI := z.val
  exact Valuation.Compatible.vle_iff_le (v := val z) x y

private lemma val_bounded (z : SpaZ) (x : ℤ) : val z x ≤ 1 := by
  rw [← map_one (val z), ← val_vle]
  exact z.property x

private def center (z : SpaZ) : Ideal ℤ where
  carrier := {x | val z x < 1}
  add_mem' := (val z).map_add_lt
  zero_mem' := by simp
  smul_mem' a b hb := by
    change val z (a * b) < 1
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (val_bounded z a)).trans_lt hb

private lemma center_prime (z : SpaZ) : (center z).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one (center z)).mpr (by change ¬ val z 1 < 1; simp), ?_⟩
  intro a b h
  change val z (a*b) < 1 at h
  change val z a < 1 ∨ val z b < 1
  by_contra! h'
  rw [map_mul] at h
  exact h.not_ge (one_le_mul_of_one_le_of_one_le h'.1 h'.2)

private lemma spa_eq_of_comparisons {z w : SpaZ}
    (h : ∀ x y, z.val.vle x y ↔ w.val.vle x y) : z = w := by
  apply Subtype.ext
  apply ValuativeRel.ext
  funext x y
  exact propext (h x y)

private lemma center_dvd (z : SpaZ) (p : P) (h : center z = Ideal.span {pInt p}) (x : ℤ) :
    (val z x < 1) ↔ pInt p ∣ x := by
  change x ∈ center z ↔ _
  rw [h, Ideal.mem_span_singleton]

private lemma normalized (z : SpaZ) (p : P) (hc : center z = Ideal.span {pInt p})
    (x : ℤ) {n a : ℕ} (ha : x.natAbs = p.val ^ n * a) (hpa : ¬p.val ∣ a) :
    val z x = val z (pInt p) ^ n := by
  have h1 : val z (a : ℤ) = 1 :=
    le_antisymm (val_bounded z _) (le_of_not_gt (fun hlt =>
      hpa (Int.natCast_dvd_natCast.mp ((center_dvd z p hc _).mp hlt))))
  have habs : val z (x.natAbs : ℤ) = val z x := by
    rcases Int.natAbs_eq x with h | h <;> rw [h] <;> simp
  rw [← habs, ha, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, h1, mul_one]
  rfl

private lemma generic_vle (a b : ℤ) :
    (generic).val.vle a b ↔ b ≠ 0 ∨ a = 0 := by
  change (if b = 0 then a = 0 else True) ↔ _
  by_cases hb : b = 0 <;> simp [hb]

private lemma adic_vle (p : P) (a b : ℤ) :
    (adic p).val.vle a b ↔ (height p).intValuation a ≤ (height p).intValuation b := Iff.rfl

private lemma adic_zero (p : P) (a : ℤ) : (adic p).val.vle a 0 ↔ a = 0 := by
  rw [adic_vle, map_zero, nonpos_iff_eq_zero]
  exact ⟨fun h => by_contra fun ha => (height p).intValuation_ne_zero a ha h,
    fun h => by simp [h]⟩

private lemma adic_small (p : P) (a : ℤ) : ¬ (adic p).val.vle 1 a ↔ pInt p ∣ a := by
  rw [adic_vle, map_one, not_le, (height p).intValuation_lt_one_iff_mem, height, Ideal.mem_span_singleton]

private lemma residue_comparison (p : P) (a b : ℤ) :
    (residue p).val.vle a b ↔ ¬ pInt p ∣ b ∨ pInt p ∣ a := by
  let I := (height p).asIdeal
  letI : I.IsPrime := (height p).isPrime
  let v : Valuation (ℤ ⧸ I) (WithZero (Multiplicative ℤ)) := 1
  let q := Ideal.Quotient.mk I
  change v (q a) ≤ v (q b) ↔ _
  have hq (x : ℤ) : q x = 0 ↔ pInt p ∣ x := by
    rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton
  by_cases hb : q b = 0
  · rw [hb, map_zero, nonpos_iff_eq_zero]
    rw [show v (q a) = 0 ↔ q a = 0 by
      by_cases ha : q a = 0 <;> simp [v, ha]]
    simp [← hq, hb]
  · rw [show v (q b) = 1 from Valuation.one_apply_of_ne_zero hb]
    exact iff_of_true (Valuation.one_apply_le_one _ ) (Or.inl (fun h => hb ((hq b).mpr h)))

private lemma residue_zero (p : P) (a : ℤ) : (residue p).val.vle a 0 ↔ pInt p ∣ a := by
  simp [residue_comparison]

private lemma residue_small (p : P) (a : ℤ) : ¬ (residue p).val.vle 1 a ↔ pInt p ∣ a := by
  have h : ¬ pInt p ∣ (1 : ℤ) := fun h => (pPrime p).not_isUnit (isUnit_iff_dvd_one.mpr h)
  simp [residue_comparison, h]

private lemma isAdic (z : SpaZ) (p : P)
    (hc : center z = Ideal.span {pInt p})
    (hs : @ValuativeRel.supp ℤ _ z.val = ⊥) : z = adic p := by
  apply spa_eq_of_comparisons
  intro a b
  have vzero (x : ℤ) : val z x = 0 ↔ x = 0 := by
    rw [@ValuativeRel.valuation_eq_zero_iff ℤ _ z.val]
    change x ∈ @ValuativeRel.supp ℤ _ z.val ↔ _
    rw [hs, Ideal.mem_bot]
  have wzero (x : ℤ) : val (adic p) x = 0 ↔ x = 0 :=
    (@ValuativeRel.valuation_eq_zero_iff ℤ _ (adic p).val x).trans (adic_zero p x)
  rw [val_vle, val_vle]
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb, nonpos_iff_eq_zero, vzero, wzero, ha]
  have wcenter : center (adic p) = Ideal.span {pInt p} := by
    ext x
    change val (adic p) x < 1 ↔ _
    rw [lt_iff_not_ge, ← map_one (val (adic p)), ← val_vle, adic_small, Ideal.mem_span_singleton]
  obtain ⟨m, c, hpc, hma⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Int.natAbs_ne_zero.mpr ha) p.val p.property.ne_one
  obtain ⟨n, d, hpd, hnb⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Int.natAbs_ne_zero.mpr hb) p.val p.property.ne_one
  have hc₁ : val z (pInt p) < 1 := (center_dvd z p hc _).mpr (dvd_refl _)
  have hc₂ : val (adic p) (pInt p) < 1 := (center_dvd (adic p) p wcenter _).mpr (dvd_refl _)
  rw [normalized z p hc a hma hpc, normalized z p hc b hnb hpd,
    normalized (adic p) p wcenter a hma hpc, normalized (adic p) p wcenter b hnb hpd,
    pow_le_pow_iff_right_of_lt_one₀ (pos_iff_ne_zero.mpr (fun h => pNe p ((vzero _).mp h))) hc₁,
    pow_le_pow_iff_right_of_lt_one₀ (pos_iff_ne_zero.mpr (fun h => pNe p ((wzero _).mp h))) hc₂]

-- The support and the ideal of elements of value strictly below one determine the point.
private lemma spa_cases (z : SpaZ) : z = generic ∨ ∃ p : P, z = adic p ∨ z = residue p := by
  letI := z.val
  let v := val z
  letI : (center z).IsPrime := center_prime z
  have hz (x y : ℤ) : z.val.vle x y ↔ v x ≤ v y :=
    Valuation.Compatible.vle_iff_le x y
  by_cases hc : center z = ⊥
  · left
    apply spa_eq_of_comparisons
    intro a b
    rw [hz, generic_vle]
    by_cases hb : b = 0
    · rw [hb, map_zero, nonpos_iff_eq_zero]
      by_cases ha : a = 0
      · simp [ha]
      · have h1 : v a = 1 := le_antisymm (val_bounded z a) (le_of_not_gt (fun h => by
          have h' : a ∈ center z := h
          simpa [hc, ha] using h'))
        simp [h1, ha]
    · have h1 : v b = 1 := le_antisymm (val_bounded z b) (le_of_not_gt (fun h => by
        have h' : b ∈ center z := h
        simpa [hc, hb] using h'))
      simp [h1, hb, show v a ≤ 1 from val_bounded z a]
  · obtain ⟨p, hp⟩ := intPrimeClass (center z) hc
    right
    refine ⟨p, ?_⟩
    by_cases hs : ValuativeRel.supp ℤ = ⊥
    · exact Or.inl (isAdic z p hp hs)
    · right
      have H : ValuativeRel.supp ℤ ≤ center z := by
        intro x hx
        change v x < 1
        rw [ValuativeRel.valuation_eq_zero_iff.mpr hx]
        exact zero_lt_one
      have He : ValuativeRel.supp ℤ = center z :=
        (Ideal.IsPrime.isMaximal inferInstance hs).eq_of_le (center_prime z).ne_top H
      apply spa_eq_of_comparisons
      intro a b
      rw [hz, residue_comparison]
      have hvalue (x : ℤ) : v x = 0 ↔ pInt p ∣ x := by
        rw [ValuativeRel.valuation_eq_zero_iff]
        change x ∈ ValuativeRel.supp ℤ ↔ _
        rw [He, hp, Ideal.mem_span_singleton]
      by_cases hb : pInt p ∣ b
      · simp [hb, (hvalue b).mpr hb, nonpos_iff_eq_zero, hvalue]
      · have h1 : v b = 1 := le_antisymm (val_bounded z b) (le_of_not_gt
          (fun h => hb ((center_dvd z p hp _).mp h)))
        simp [h1, hb, show v a ≤ 1 from val_bounded z a]

open Branches

local instance spaSpace : TopologicalSpace SpaZ := spaTopology

private noncomputable def fromLabel : X → SpaZ
  | none => generic
  | some (p, false) => adic p
  | some (p, true) => residue p

private lemma dvd_prime (p q : P) : pInt p ∣ pInt q ↔ p = q := by
  change (p.val : ℤ) ∣ (q.val : ℤ) ↔ p = q
  rw [Int.natCast_dvd_natCast, q.property.dvd_iff_eq p.property.ne_one]
  exact ⟨fun h => Subtype.ext h.symm, fun h => congrArg Subtype.val h.symm⟩

private lemma testSmall (x : X) (p : P) :
    ¬(fromLabel x).val.vle 1 (pInt p) ↔ ∃ b : Bool, x = some (p, b) := by
  cases x with
  | none =>
    change ¬generic.val.vle 1 (pInt p) ↔ _
    rw [generic_vle]
    simp [pNe]
  | some x =>
    rcases x with ⟨q, b⟩
    cases b
    · change ¬(adic q).val.vle 1 (pInt p) ↔ _
      rw [adic_small, dvd_prime]
      simp
    · change ¬(residue q).val.vle 1 (pInt p) ↔ _
      rw [residue_small, dvd_prime]
      simp

private lemma testZero (x : X) (p : P) :
    (fromLabel x).val.vle (pInt p) 0 ↔ x = some (p, true) := by
  cases x with
  | none =>
    change generic.val.vle (pInt p) 0 ↔ _
    rw [generic_vle]
    simp [pNe]
  | some x =>
    rcases x with ⟨q, b⟩
    cases b
    · change (adic q).val.vle (pInt p) 0 ↔ _
      rw [adic_zero]
      simp [pNe]
    · change (residue q).val.vle (pInt p) 0 ↔ _
      rw [residue_zero, dvd_prime]
      simp

private lemma fromLabel_inj : Function.Injective fromLabel := by
  intro x y hxy
  refine Branches.eq_of_tests (fun p => ?_) (fun p => ?_)
  · rw [← testSmall, ← testSmall, hxy]
  · rw [← testZero, ← testZero, hxy]

private noncomputable def spaEquiv : X ≃ SpaZ :=
  Equiv.ofBijective fromLabel ⟨fromLabel_inj, fun z => by
    rcases spa_cases z with h | ⟨p, h | h⟩
    · exact ⟨none, h.symm⟩
    · exact ⟨some (p, false), h.symm⟩
    · exact ⟨some (p, true), h.symm⟩⟩

private lemma doNotDivide (p : P) (g : ℤ) (hg : ¬pInt p ∣ g) (b : Bool) (f : ℤ) :
    ¬ (fromLabel (some (p,b))).val.vle g 0 ∧
      (fromLabel (some (p,b))).val.vle f g := by
  cases b
  · change ¬ (adic p).val.vle g 0 ∧ (adic p).val.vle f g
    have h : g ≠ 0 := fun he => hg (by simp [he])
    refine ⟨fun hz => h ((adic_zero p g).mp hz), ?_⟩
    have hu : (adic p).val.vle 1 g := Classical.not_not.mp (fun hh => hg ((adic_small p g).mp hh))
    exact (adic p).val.vle_trans ((adic p).property f) hu
  · change ¬ (residue p).val.vle g 0 ∧ (residue p).val.vle f g
    rw [residue_zero, residue_comparison]
    exact ⟨hg, Or.inl hg⟩

-- A nonzero denominator can exclude points only at primes that divide it.
private lemma spa_preimage_open (g : ℤ) (fs : Finset ℤ) :
    IsOpen (fromLabel ⁻¹' rational g fs) := by
  classical
  by_cases h : g = 0
  · have H : fromLabel ⁻¹' rational g fs = ∅ := by
      ext x
      change (¬ (fromLabel x).val.vle g 0 ∧ _) ↔ False
      letI := (fromLabel x).val
      simp [h, ValuativeRel.vle_refl]
    rw [H]
    exact isOpen_empty
  let T : Finset P := (Finset.range (g.natAbs + 1)).preimage Subtype.val
    (fun _ _ _ _ he => Subtype.ext he)
  apply Branches.open_of_finite _ T
  · change ¬ generic.val.vle g 0 ∧ ∀ f ∈ fs, generic.val.vle f g
    simp [generic_vle, h]
  · intro p hp
    have H : ¬ pInt p ∣ g := by
      have hh : ¬ (residue p).val.vle g 0 := hp.1
      rwa [residue_zero] at hh
    exact ⟨(doNotDivide p g H false 0).1, fun f _ => (doNotDivide p g H false f).2⟩
  · intro p hp b
    have H : ¬ pInt p ∣ g := by
      intro hp'
      have hf := Int.natAbs_le_of_dvd_ne_zero hp' h
      apply hp
      exact (Finset.mem_preimage (f := fun q : P => q.val)).mpr
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [pInt] using hf)))
    exact ⟨(doNotDivide p g H b 0).1, fun f _ => (doNotDivide p g H b f).2⟩

private lemma cut_rational (p : P) (b : Bool) :
    spaEquiv.symm ⁻¹' Branches.cut p b =
      rational (pInt p) (if b then {1} else {pInt p}) := by
  ext z
  obtain ⟨x, rfl⟩ := spaEquiv.surjective z
  simp only [Set.mem_preimage, Equiv.symm_apply_apply]
  change x ∈ Branches.cut p b ↔
    ¬ (fromLabel x).val.vle (pInt p) 0 ∧
    ∀ f ∈ (if b then {1} else {pInt p} : Finset ℤ), (fromLabel x).val.vle f (pInt p)
  rw [testZero]
  cases b
  · letI := (fromLabel x).val
    simp [Branches.cut, ValuativeRel.vle_refl]
  · have h : (fromLabel x).val.vle 1 (pInt p) ↔
        x ≠ some (p, false) ∧ x ≠ some (p, true) := by
      rw [← not_iff_not, testSmall]
      cases x with
      | none => simp
      | some y =>
        rcases y with ⟨q, b⟩
        cases b <;> simp
    simp [Branches.cut, h, and_comm]

noncomputable def spaHomeo : X ≃ₜ SpaZ where
  toEquiv := spaEquiv
  continuous_toFun := continuous_generateFrom_iff.mpr (by
    rintro _ ⟨g, fs, rfl⟩
    exact spa_preimage_open g fs)
  continuous_invFun := Branches.continuous_to spaEquiv.symm fun p b => by
    rw [cut_rational]
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, _, rfl⟩

end SpaProof

namespace RingProof

noncomputable section

open scoped Classical

abbrev P := Nat.Primes
abbrev L := ℤ ×ₗ ℤ
abbrev G := P →₀ L

-- Each prime index contributes one copy of the positive cone of the lexicographic group.
private def cone : AddSubmonoid G where
  carrier := {x | ∀ p, 0 ≤ x p}
  zero_mem' := by simp
  add_mem' hx hy p := add_nonneg (hx p) (hy p)

abbrev E := ↥cone
abbrev A := AddMonoidAlgebra ℚ E

local instance : UniqueSums E :=
  UniqueSums.of_injective_addHom cone.subtype.toAddHom Subtype.val_injective inferInstance

private lemma nonneg (e : E) (p : P) : 0 ≤ e.val p := e.property p

private def weight (p : P) : E →+ L where
  toFun e := e.val p
  map_zero' := rfl
  map_add' := by simp

private def first (p : P) : E →+ ℤ where
  toFun e := (ofLex (weight p e)).1
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma first_nonneg (e : E) (p : P) : 0 ≤ first p e := by
  have h := nonneg e p
  rw [Prod.Lex.le_iff] at h
  rcases h with h | h
  · exact h.le
  · exact h.1.le

-- Set the monomials of strictly positive weight to zero, preserving the others.
private def face {D : Type*} [LinearOrder D] [AddCommMonoid D]
    [IsOrderedCancelAddMonoid D] (w : E →+ D) (h : ∀ e, 0 ≤ w e) : A →ₐ[ℚ] A :=
  AddMonoidAlgebra.lift ℚ A E {
    toFun := fun e => if w e.toAdd = 0 then AddMonoidAlgebra.single e.toAdd 1 else 0
    map_one' := by simp [toAdd_one, AddMonoidAlgebra.one_def]
    map_mul' := fun a b => by
      simp only [toAdd_mul, map_add, add_eq_zero_iff_of_nonneg (h _) (h _)]
      by_cases ha : w a.toAdd = 0 <;> by_cases hb : w b.toAdd = 0 <;>
        simp [ha, hb, AddMonoidAlgebra.single_mul_single] }

private lemma face_coeff {D : Type*} [LinearOrder D] [AddCommMonoid D]
    [IsOrderedCancelAddMonoid D] (w : E →+ D) (h : ∀ e, 0 ≤ w e) (f : A) (e : E) :
    (face w h f).coeff e = if w e = 0 then f.coeff e else 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
      rw [map_add]
      by_cases he : w e = 0 <;> simp [he, hf, hg]
  | single e' r =>
      simp only [face, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk]
      change (r • (if w e' = 0 then AddMonoidAlgebra.single e' 1 else (0 : A))).coeff e = _
      by_cases he : e' = e
      · subst e'
        by_cases hw : w e = 0 <;> simp [hw]
      · by_cases hw : w e' = 0 <;>
          simp [hw, Ne.symm he]

private lemma face_ne_zero {D : Type*} [LinearOrder D] [AddCommMonoid D]
    [IsOrderedCancelAddMonoid D] (w : E →+ D) (h : ∀ e, 0 ≤ w e) (f : A) :
    face w h f ≠ 0 ↔ ∃ e ∈ f.coeff.support, w e = 0 := by
  constructor
  · intro hf
    by_contra! hn
    apply hf
    ext e
    rw [face_coeff]
    by_cases he : w e = 0
    · simp [he, Finsupp.notMem_support_iff.mp (fun hm => hn e hm he)]
    · simp [he]
  · rintro ⟨e, he, hw⟩ hf
    have hh := congrArg (fun f : A => f.coeff e) hf
    rw [face_coeff, if_pos hw] at hh
    exact Finsupp.mem_support_iff.mp he hh

private def endFace (p : P) := face (weight p) (nonneg · p)
private def middleFace (p : P) := face (first p) (first_nonneg · p)

private def denominators : Submonoid A where
  carrier := {f | ∀ p : P, endFace p f ≠ 0}
  one_mem' p := by simp
  mul_mem' hf hg p := by
    rw [map_mul]
    exact mul_ne_zero (hf p) (hg p)

abbrev R := Localization denominators

private def mono (e : E) : A := AddMonoidAlgebra.single e 1

@[simp] private lemma mono_zero : mono 0 = 1 := by simp [mono, AddMonoidAlgebra.one_def]

@[simp] private lemma mono_add (e f : E) : mono (e + f) = mono e * mono f := by
  simp [mono, AddMonoidAlgebra.single_mul_single]

private lemma mono_ne_zero (e : E) : mono e ≠ 0 := by simp [mono]

private lemma face_mono {D : Type*} [LinearOrder D] [AddCommMonoid D]
    [IsOrderedCancelAddMonoid D] (w : E →+ D) (h : ∀ e, 0 ≤ w e) (e : E) :
    face w h (mono e) ≠ 0 ↔ w e = 0 := by
  rw [face_ne_zero]
  simp [mono]

-- Divide each coefficient term by the monomial of coordinatewise minimum weights.
private lemma normalForm (f : A) (hf : f ≠ 0) :
    ∃ m : E, ∃ g : A, g ∈ denominators ∧ f = mono m * g := by
  classical
  let T := f.coeff.support
  have tne : T.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    exact hf (AddMonoidAlgebra.coeff_injective (Finsupp.support_eq_empty.mp he))
  let a := tne.choose
  have ha : a ∈ T := tne.choose_spec
  let minAt (p : P) : L := (T.image (weight p)).min' (tne.image _)
  have min_le (p : P) (e : E) (he : e ∈ T) : minAt p ≤ e.val p :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ he)
  have min_attains (p : P) : ∃ e ∈ T, e.val p = minAt p :=
    Finset.mem_image.mp (Finset.min'_mem _ _)
  have min_nonneg (p : P) : 0 ≤ minAt p := by
    obtain ⟨e, _, he⟩ := min_attains p
    rw [← he]
    exact nonneg e p
  let m : E := ⟨Finsupp.onFinset a.val.support minAt (fun p hp => by
    apply Finsupp.mem_support_iff.mpr
    intro h
    exact hp (le_antisymm (h ▸ min_le p a ha) (min_nonneg p))), min_nonneg⟩
  let shift (e : E) : E :=
    if he : e ∈ T then ⟨e.val - m.val, fun p => sub_nonneg.mpr (min_le p e he)⟩ else 0
  have shift_val {e : E} (he : e ∈ T) : (shift e).val = e.val - m.val := by simp [shift, he]
  have shift_add {e : E} (he : e ∈ T) : m + shift e = e := by
    apply Subtype.ext
    change m.val + (shift e).val = e.val
    rw [shift_val he, add_sub_cancel]
  let g : A := ∑ e ∈ T, AddMonoidAlgebra.single (shift e) (f.coeff e)
  refine ⟨m, g, ?_, ?_⟩
  · intro p
    apply (face_ne_zero _ _ _).mpr
    obtain ⟨e, he, hem⟩ := min_attains p
    refine ⟨shift e, Finsupp.mem_support_iff.mpr ?_, ?_⟩
    · change (∑ i ∈ T, AddMonoidAlgebra.single (shift i) (f.coeff i)).coeff (shift e) ≠ 0
      rw [AddMonoidAlgebra.coeff_sum]
      let c : (E →₀ ℚ) →+ ℚ := Finsupp.applyAddHom (shift e)
      change c (∑ i ∈ T, (AddMonoidAlgebra.single (shift i) (f.coeff i)).coeff) ≠ 0
      rw [map_sum, Finset.sum_eq_single_of_mem e he]
      · change Finsupp.single (shift e) (f.coeff e) (shift e) ≠ 0
        simpa using (Finsupp.mem_support_iff.mp he)
      · intro i hi hie
        have hne : shift e ≠ shift i := fun h => hie (by rw [← shift_add hi, ← shift_add he, h])
        change Finsupp.single (shift i) (f.coeff i) (shift e) = 0
        simp [Ne.symm hne]
    · change (shift e).val p = 0
      rw [shift_val he]
      change e.val p - minAt p = 0
      rw [hem, sub_self]
  · symm
    change mono m * (∑ e ∈ T, _) = _
    rw [Finset.mul_sum]
    simp only [mono, AddMonoidAlgebra.single_mul_single, one_mul]
    calc
      _ = ∑ e ∈ T, AddMonoidAlgebra.single e (f.coeff e) :=
        Finset.sum_congr rfl (fun e he => by rw [shift_add he])
      _ = f := AddMonoidAlgebra.sum_coeff_single f

private def atom (p : P) (a : L) (ha : 0 ≤ a) : E :=
  ⟨Finsupp.single p a, fun q => by
    by_cases hpq : p = q
    · subst q; simpa
    · simp [Ne.symm hpq]⟩

private lemma mono_atom_mem_iff {J : Ideal A} (hJ : J.IsPrime) (e : E) :
    mono e ∈ J ↔ ∃ p ∈ e.val.support, mono (atom p (e.val p) (nonneg e p)) ∈ J := by
  have he : (∑ p ∈ e.val.support, atom p (e.val p) (nonneg e p)) = e := by
    apply Subtype.ext
    change cone.subtype (∑ p ∈ e.val.support, atom p (e.val p) (nonneg e p)) = _
    rw [map_sum]
    exact Finsupp.sum_single e.val
  let a (p : P) := atom p (e.val p) (nonneg e p)
  have hprod (s : Finset P) : mono (∑ p ∈ s, a p) = ∏ p ∈ s, mono (a p) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hn ih => simp [Finset.sum_insert hn, Finset.prod_insert hn, ih]
  letI : J.IsPrime := hJ
  rw [← Ideal.IsPrime.prod_mem_iff, ← hprod, he]


-- A prime disjoint from the denominators can meet monomials from only one index.
private lemma same_branch {J : Ideal A} (hd : Disjoint (denominators : Set A) J)
    {p q : P} {a b : L} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha0 : a ≠ 0)
    (h₁ : mono (atom p a ha) ∈ J) (h₂ : mono (atom q b hb) ∈ J) : p = q := by
  by_contra hpq
  have hne : atom p a ha ≠ atom q b hb := by
    intro h
    exact ha0 (by simpa [atom, Finsupp.single_apply, Ne.symm hpq] using
      (congrArg (fun e : E => e.val p) h))
  have hden : mono (atom p a ha) + mono (atom q b hb) ∈ denominators := by
    intro r
    have select (e f : E) (hef : e ≠ f) (he : weight r e = 0) :
        endFace r (mono e + mono f) ≠ 0 := by
      apply (face_ne_zero (weight r) (nonneg · r) _).mpr
      refine ⟨e, Finsupp.mem_support_iff.mpr ?_, he⟩
      change ((Finsupp.single e 1 + Finsupp.single f 1 : E →₀ ℚ) : E → ℚ) e ≠ 0
      simp [Finsupp.add_apply, Ne.symm hef]
    by_cases hr : r = p
    · subst r
      rw [add_comm]
      apply select _ _ hne.symm
      change Finsupp.single q b p = 0
      simp [Ne.symm hpq]
    · apply select _ _ hne
      change Finsupp.single p a r = 0
      simp [Ne.symm hr]
  exact Set.disjoint_left.mp hd hden (J.add_mem h₁ h₂)

private lemma atom_add (p : P) (a b : L) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    atom p a ha + atom p b hb = atom p (a+b) (add_nonneg ha hb) := by
  apply Subtype.ext
  exact (Finsupp.single_add p a b).symm

private lemma atom_dvd (p : P) (a b : L) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ b) :
    mono (atom p a ha) ∣ mono (atom p b hb) := by
  refine ⟨mono (atom p (b-a) (sub_nonneg.mpr h)), ?_⟩
  rw [← mono_add, atom_add]
  apply congrArg mono
  apply Subtype.ext
  change Finsupp.single p b = Finsupp.single p (a + (b - a))
  rw [add_sub_cancel]

private lemma nsmul_atom (p : P) (a : L) (ha : 0 ≤ a) (n : ℕ) :
    n • atom p a ha = atom p (n • a) (nsmul_nonneg ha _) := by
  apply Subtype.ext
  change n • (Finsupp.single p a) = _
  exact (Finsupp.singleAddHom p).map_nsmul n a |>.symm

private lemma mono_nsmul (a : E) (n : ℕ) : mono (n • a) = mono a ^ n := by
  induction n with
  | zero => simp
  | succ k hk => rw [succ_nsmul, mono_add, hk, pow_succ]

private def eps : L := toLex (0, 1)
private lemma eps_ne : eps ≠ 0 := by
  intro h
  have H := congrArg (fun z : L => (ofLex z).2) h
  change (1 : ℤ) = 0 at H
  exact one_ne_zero H

private lemma eps_nonneg : 0 ≤ eps := by
  rw [Prod.Lex.le_iff]
  exact Or.inr (by simp [eps])

private def delta : L := toLex (1, 0)
private lemma delta_ne : delta ≠ 0 := by
  intro h
  have H := congrArg (fun z : L => (ofLex z).1) h
  change (1 : ℤ) = 0 at H
  exact one_ne_zero H

private lemma delta_nonneg : 0 ≤ delta := by
  rw [Prod.Lex.le_iff]
  exact Or.inl (by simp [delta])

private lemma eps_le (x : L) (hx : 0 ≤ x) (hx0 : x ≠ 0) : eps ≤ x := by
  rw [Prod.Lex.le_iff] at hx ⊢
  rcases hx with h | ⟨h, hy⟩
  · exact Or.inl h
  · right
    have hne : (ofLex x).2 ≠ 0 := fun he => hx0 (Prod.ext h.symm he)
    exact ⟨h, by change (1 : ℤ) ≤ (ofLex x).2; change (0 : ℤ) ≤ (ofLex x).2 at hy; omega⟩

private lemma atom_pos_mem {J : Ideal A} (hJ : J.IsPrime) (p : P)
    (x : L) (hx : 0 ≤ x) (h₀ : mono (atom p eps eps_nonneg) ∉ J)
    (h : mono (atom p x hx) ∈ J) : 0 < (ofLex x).1 := by
  have hxne : x ≠ 0 := by
    intro hzero
    subst x
    have H : atom p 0 hx = 0 := Subtype.ext (by simp [atom])
    exact (Ideal.ne_top_iff_one J).mp hJ.ne_top (by simpa only [H, mono_zero] using h)
  have hf := hx
  rw [Prod.Lex.le_iff] at hf
  rcases hf with hlt | ⟨hfst, hsnd⟩
  · exact hlt
  · have hnm : (ofLex x).2 ≠ 0 := fun he => hxne (Prod.ext hfst.symm he)
    let n := (ofLex x).2.toNat
    have hn : 0 < n := by
      change (0 : ℤ) ≤ (ofLex x).2 at hsnd
      omega
    have he : n • eps = x := by
      apply Prod.ext
      · change (n : ℤ) * 0 = (ofLex x).1
        rw [mul_zero]
        exact hfst
      · change (n : ℤ) * 1 = (ofLex x).2
        change (0 : ℤ) ≤ (ofLex x).2 at hsnd
        omega
    have hpow : mono (atom p eps eps_nonneg) ^ n ∈ J := by
      have H : atom p (n • eps) (nsmul_nonneg eps_nonneg n) = atom p x hx :=
        Subtype.ext (congrArg (Finsupp.single p) he)
      simpa only [← mono_nsmul, nsmul_atom, H] using h
    exact (h₀ ((hJ.pow_mem_iff_mem n hn).mp hpow)).elim

private lemma atom_mem_of_first_pos {J : Ideal A} (hJ : J.IsPrime) (p : P)
    {x : L} (hx : 0 ≤ x) (h : mono (atom p x hx) ∈ J)
    {y : L} (hy : 0 ≤ y) (hyp : 0 < (ofLex y).1) : mono (atom p y hy) ∈ J := by
  let n := (ofLex x).1.natAbs + 1
  have hn : 0 < n := Nat.succ_pos _
  have hle : x ≤ n • y := by
    rw [Prod.Lex.le_iff]
    left
    change (ofLex x).1 < (n : ℤ) * (ofLex y).1
    have hbig : (ofLex x).1 < (n : ℤ) := by
      dsimp [n]
      omega
    exact hbig.trans_le (by
      simpa using mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ (ofLex y).1 by omega)
        (show (0 : ℤ) ≤ n by omega))
  apply (hJ.pow_mem_iff_mem n hn).mp
  rw [← mono_nsmul, nsmul_atom]
  exact J.mem_of_dvd (atom_dvd p x (n • y) hx _ hle) h

private def endIdeal (p : P) : Ideal A := RingHom.ker (endFace p).toRingHom
private def middleIdeal (p : P) : Ideal A := RingHom.ker (middleFace p).toRingHom

private lemma end_mono (p : P) (e : E) : mono e ∈ endIdeal p ↔ e.val p ≠ 0 := by
  change endFace p (mono e) = 0 ↔ _
  exact not_not.symm.trans (not_congr (face_mono (weight p) (nonneg · p) e))

private lemma middle_mono (p : P) (e : E) : mono e ∈ middleIdeal p ↔ (ofLex (e.val p)).1 ≠ 0 := by
  change middleFace p (mono e) = 0 ↔ _
  exact not_not.symm.trans (not_congr (face_mono (first p) (first_nonneg · p) e))

private lemma end_disjoint (p : P) : Disjoint (denominators : Set A) (endIdeal p : Set A) := by
  exact Set.disjoint_left.mpr fun f hf h => hf p h

private lemma middle_disjoint (p : P) : Disjoint (denominators : Set A) (middleIdeal p : Set A) := by
  refine Set.disjoint_left.mpr fun f hf h => ?_
  obtain ⟨e, he, h0⟩ := (face_ne_zero _ _ _).mp (hf p)
  refine (face_ne_zero (first p) (first_nonneg · p) f).mpr ⟨e, he, ?_⟩ h
  change (ofLex (weight p e)).1 = 0
  rw [h0]
  rfl

private lemma mem_normal {J : Ideal A} (hJ : J.IsPrime) (hd : Disjoint (denominators : Set A) J)
    {f m g} (hg : g ∈ denominators) (hf : f = mono m * g) : f ∈ J ↔ mono m ∈ J := by
  rw [hf, hJ.mul_mem_iff_mem_or_mem]
  exact or_iff_left (Set.disjoint_left.mp hd hg)

-- The prime on one index detects positivity in the first coordinate or in the whole pair.
private lemma primes_classify {J : Ideal A} (hJ : J.IsPrime) (hd : Disjoint (denominators : Set A) J) :
    J = ⊥ ∨ ∃ p : P, J = endIdeal p ∨ J = middleIdeal p := by
  classical
  by_cases hbot : J = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨f, hfJ, hf0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hbot)
  have hne : f ≠ 0 := fun h => hf0 (h ▸ Ideal.zero_mem _)
  obtain ⟨m, g, hg, hform⟩ := normalForm f hne
  obtain ⟨p, hp, hJp⟩ := (mono_atom_mem_iff hJ m).mp ((mem_normal hJ hd hg hform).mp hfJ)
  let x := m.val p
  have hx := nonneg m p
  have hx0 : x ≠ 0 := Finsupp.mem_support_iff.mp hp
  have only_p (e : E) : mono e ∈ J ↔ mono (atom p (e.val p) (nonneg e p)) ∈ J := by
    rw [mono_atom_mem_iff hJ]
    constructor
    · rintro ⟨q, hq, hJq⟩
      have hpq := same_branch hd hx (nonneg e q) hx0 hJp hJq
      subst q
      exact hJq
    · intro h
      refine ⟨p, Finsupp.mem_support_iff.mpr (fun he => ?_), h⟩
      have hm : atom p (e.val p) (nonneg e p) = 0 := Subtype.ext (by simp [atom, he])
      exact (Ideal.ne_top_iff_one J).mp hJ.ne_top (by simpa [hm] using h)
  refine ⟨p, ?_⟩
  by_cases ht : mono (atom p eps eps_nonneg) ∈ J
  · left
    ext f'
    by_cases hf' : f' = 0
    · simp [hf']
    obtain ⟨m', g', hg', he'⟩ := normalForm f' hf'
    rw [mem_normal hJ hd hg' he',
      mem_normal (J := endIdeal p) (RingHom.ker_isPrime _) (end_disjoint p) hg' he', end_mono, only_p]
    constructor
    · intro he
      by_contra hz
      have hm : atom p (m'.val p) (nonneg m' p) = 0 := Subtype.ext (by simp [atom, hz])
      exact (Ideal.ne_top_iff_one J).mp hJ.ne_top (by simpa [hm] using he)
    · intro h
      exact J.mem_of_dvd (atom_dvd p eps _ eps_nonneg _ (eps_le _ (nonneg m' p) h)) ht
  · right
    ext f'
    by_cases hf' : f' = 0
    · simp [hf']
    obtain ⟨m', g', hg', he'⟩ := normalForm f' hf'
    rw [mem_normal hJ hd hg' he',
      mem_normal (J := middleIdeal p) (RingHom.ker_isPrime _) (middle_disjoint p) hg' he', middle_mono, only_p]
    exact ⟨fun h => (atom_pos_mem hJ p _ _ ht h).ne',
      fun h => atom_mem_of_first_pos hJ p hx hJp (nonneg m' p)
        (lt_of_le_of_ne (first_nonneg m' p) h.symm)⟩

open Branches

private def labelIdeal : X → Ideal A
  | none => ⊥
  | some (p, false) => middleIdeal p
  | some (p, true) => endIdeal p

private lemma isPrime_label (x : X) : (labelIdeal x).IsPrime := by
  cases x with
  | none => exact Ideal.isPrime_bot
  | some x =>
    rcases x with ⟨p, b⟩
    cases b <;> exact RingHom.ker_isPrime _

private lemma disjoint_label (x : X) : Disjoint (denominators : Set A) (labelIdeal x : Set A) := by
  cases x with
  | none =>
    refine Set.disjoint_left.mpr fun f hf h => ?_
    have hf0 : f = 0 := Ideal.mem_bot.mp h
    let p : P := ⟨2, Nat.prime_two⟩
    exact hf p (by simp [hf0])
  | some x =>
    rcases x with ⟨p, b⟩
    cases b
    · exact middle_disjoint p
    · exact end_disjoint p

private lemma test_eps (x : X) (p : P) :
    mono (atom p eps eps_nonneg) ∈ labelIdeal x ↔ x = some (p, true) := by
  cases x with
  | none => simp [labelIdeal, mono_ne_zero]
  | some x =>
    rcases x with ⟨q, b⟩
    cases b
    · change _ ∈ middleIdeal q ↔ _
      rw [middle_mono]
      by_cases h : p = q <;>
        simp [atom, Finsupp.single_apply, h, eps, Eq.symm]
    · change _ ∈ endIdeal q ↔ _
      rw [end_mono]
      by_cases h : p = q
      · subst q
        simp [atom, eps_ne]
      · simp [atom, Ne.symm h]

private lemma test_delta (x : X) (p : P) :
    mono (atom p delta delta_nonneg) ∈ labelIdeal x ↔ ∃ b, x = some (p, b) := by
  cases x with
  | none => simp [labelIdeal, mono_ne_zero]
  | some x =>
    rcases x with ⟨q, b⟩
    cases b
    · change _ ∈ middleIdeal q ↔ _
      rw [middle_mono]
      by_cases h : p = q <;>
        simp [atom, h, delta, eq_comm]
    · change _ ∈ endIdeal q ↔ _
      rw [end_mono]
      by_cases h : p = q
      · subst q
        simp [atom, delta_ne]
      · simp [atom, Ne.symm h]

private lemma labelIdeal_inj : Function.Injective labelIdeal := by
  intro x y hxy
  refine Branches.eq_of_tests (fun p => ?_) (fun p => ?_)
  · rw [← test_delta, ← test_delta, hxy]
  · rw [← test_eps, ← test_eps, hxy]

private def toSubSpec : X → {x : PrimeSpectrum A // Disjoint (denominators : Set A) x.asIdeal} :=
  fun x => ⟨⟨labelIdeal x, isPrime_label x⟩, disjoint_label x⟩

private def preEquiv : X ≃ {x : PrimeSpectrum A // Disjoint (denominators : Set A) x.asIdeal} :=
  Equiv.ofBijective toSubSpec
    ⟨fun x y h => labelIdeal_inj (congrArg (fun z => z.val.asIdeal) h),
    fun ⟨x, hx⟩ => by
      rcases primes_classify x.isPrime hx with hb | ⟨p, h | h⟩
      · exact ⟨none, Subtype.ext (PrimeSpectrum.ext hb.symm)⟩
      · exact ⟨some (p, true), Subtype.ext (PrimeSpectrum.ext h.symm)⟩
      · exact ⟨some (p, false), Subtype.ext (PrimeSpectrum.ext h.symm)⟩⟩

private def locEquiv : X ≃ PrimeSpectrum R :=
  preEquiv.trans (IsLocalization.primeSpectrumOrderIso denominators R).symm.toEquiv

private lemma loc_comap (x : X) :
    (locEquiv x).asIdeal.comap (algebraMap A R) = labelIdeal x := by
  have h := (IsLocalization.primeSpectrumOrderIso denominators R).apply_symm_apply (preEquiv x)
  exact congrArg (fun z => z.val.asIdeal) h

private lemma loc_mem (x : X) (f : A) (s : denominators) :
    IsLocalization.mk' R f s ∈ (locEquiv x).asIdeal ↔ f ∈ labelIdeal x := by
  rw [← Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units R s)]
  have H : (algebraMap A R) s * IsLocalization.mk' R f s = (algebraMap A R) f :=
    IsLocalization.mk'_spec' R f s
  rw [H]
  change f ∈ (locEquiv x).asIdeal.comap (algebraMap A R) ↔ _
  rw [loc_comap]

private lemma basic_preimage_open (r : R) :
    IsOpen (locEquiv ⁻¹' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R))) := by
  obtain ⟨f, s, rfl⟩ := IsLocalization.exists_mk'_eq denominators r
  let U : Set X := {x | f ∉ labelIdeal x}
  have hU : locEquiv ⁻¹' (PrimeSpectrum.basicOpen (IsLocalization.mk' R f s) :
      Set (PrimeSpectrum R)) = U := by
    ext x
    change IsLocalization.mk' R f s ∉ (locEquiv x).asIdeal ↔ f ∉ labelIdeal x
    exact not_congr (loc_mem x f s)
  rw [hU]
  by_cases h : f = 0
  · have H : U = ∅ := by ext x; simp [U, h]
    rw [H]
    exact isOpen_empty
  obtain ⟨m, g, hg, hform⟩ := normalForm f h
  have hf (x : X) : x ∈ U ↔ mono m ∉ labelIdeal x :=
    not_congr (mem_normal (isPrime_label x) (disjoint_label x) hg hform)
  apply Branches.open_of_finite _ m.val.support
  · apply (hf none).mpr
    exact fun h => mono_ne_zero m (Ideal.mem_bot.mp h)
  · intro p hp
    have H : m.val p = 0 := by
      exact Classical.not_not.mp (fun h => (hf _).mp hp ((end_mono p m).mpr h))
    apply (hf _).mpr
    rw [labelIdeal, middle_mono, H]
    simp
  · intro p hp b
    have H : m.val p = 0 := Finsupp.notMem_support_iff.mp hp
    apply (hf _).mpr
    cases b
    · rw [labelIdeal, middle_mono, H]; simp
    · rw [labelIdeal, end_mono, H]; simp

private lemma cut_basic (p : P) (b : Bool) :
    locEquiv.symm ⁻¹' Branches.cut p b =
      (PrimeSpectrum.basicOpen (algebraMap A R (if b then mono (atom p delta delta_nonneg)
        else mono (atom p eps eps_nonneg))) : Set (PrimeSpectrum R)) := by
  ext z
  obtain ⟨x, rfl⟩ := locEquiv.surjective z
  simp only [Set.mem_preimage, Equiv.symm_apply_apply]
  let f := if b then mono (atom p delta delta_nonneg) else mono (atom p eps eps_nonneg)
  change x ∈ Branches.cut p b ↔ f ∉ (locEquiv x).asIdeal.comap (algebraMap A R)
  rw [loc_comap]
  dsimp only [f]
  cases b
  · simp [Branches.cut, test_eps]
  · simp only [if_true, test_delta]
    cases x with
    | none => simp [Branches.cut]
    | some x =>
      rcases x with ⟨q, c⟩
      cases c <;> simp [Branches.cut]

def ringHomeo : X ≃ₜ PrimeSpectrum R where
  toEquiv := locEquiv
  continuous_toFun := PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr (by
    rintro _ ⟨r, rfl⟩
    exact basic_preimage_open r)
  continuous_invFun := Branches.continuous_to locEquiv.symm fun p b => by
    rw [cut_basic]
    exact PrimeSpectrum.isOpen_basicOpen

end

end RingProof

end OMA.MO500810

/-- The witness is the localization of the monoid algebra constructed above. -/
theorem OMA.solution : type_of% @OMA.S_mo_500810.main := by
  refine ⟨OMA.MO500810.RingProof.R, inferInstance, ?_⟩
  letI := OMA.S_mo_500810.spaTopology
  exact ⟨OMA.MO500810.RingProof.ringHomeo.symm.trans OMA.MO500810.SpaProof.spaHomeo⟩
