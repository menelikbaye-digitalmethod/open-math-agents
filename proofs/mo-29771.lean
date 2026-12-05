import OMAStatements.S_mo_29771

/-!
Disproof of MathOverflow #29771 ("Gaps in Dimension Polynomials").

Counterexample: let `L = ℚ⟨y⟩ = Frac(ℚ[y_{i,j} : i, j ∈ ℕ])` with the two commuting
derivations `δ₀(y_{i,j}) = y_{i+1,j}`, `δ₁(y_{i,j}) = y_{i,j+1}` and constant base
subfield `K = ℚ = ⊥`. Then `L = K⟨y_{0,0}⟩` has Kolchin polynomial
`ω(t) = (t + 1)(t + 2) / 2` of degree `n = 2 > 0`.

However, for `k = 1 < 2`, no finite tuple `ν` in `L` has Kolchin polynomial of degree `1`:
- if every entry of `ν` lies in `K`, then `trdeg_K K(δ^α ν : |α| ≤ t) = 0` for all `t`,
  so `ω_{ν/K} = 0` (degree `⊥ ≠ 1`);
- if some entry `f` of `ν` lies in `L \ K`, then `f` has a nonzero partial derivative
  `∂_{y_{γ*}} f ≠ 0` at a lexicographically maximal index `γ*`. Using the commutator
  identity `[∂_{y_β}, δ_k] = ∂_{y_{β - e_k}}`, the derivatives `{δ^α f}` satisfy a
  triangular Jacobian property and are algebraically independent over `K`, giving
  `trdeg_K K(δ^α ν : |α| ≤ t) ≥ (t + 1)(t + 2) / 2` for all `t`, so `deg(ω_{ν/K}) ≠ 1`.
-/

namespace OMA.P29771

open OMA.S_mo_29771
open MvPolynomial
open scoped Cardinal

abbrev R : Type := MvPolynomial (ℕ × ℕ) ℚ

/-- Opaque wrapper around `FractionRing R` so typeclass search uses the `Field` instances
rather than `OreLocalization` instances (avoiding diamonds in `Derivation ℤ L L`). -/
def L : Type := FractionRing R

noncomputable instance : Field L := inferInstanceAs (Field (FractionRing R))
instance : CharZero L := inferInstanceAs (CharZero (FractionRing R))

noncomputable def toFrac : L ≃+* FractionRing R := RingEquiv.refl _
noncomputable def ofFrac : FractionRing R ≃+* L := RingEquiv.refl _

noncomputable def ι : R →+* L := ofFrac.toRingHom.comp (algebraMap R (FractionRing R))

lemma ι_injective : Function.Injective ι :=
  ofFrac.injective.comp (IsFractionRing.injective R (FractionRing R))

lemma ι_ne_zero {a : R} (ha : a ≠ 0) : ι a ≠ 0 := by
  intro h
  exact ha (ι_injective (h.trans (map_zero ι).symm))

noncomputable def mkL (a : R) (b : nonZeroDivisors R) : L :=
  ofFrac (Localization.mk a b)

lemma mkL_mul_cancel_right (a : R) (b : nonZeroDivisors R) :
    mkL a b * ι (b : R) = ι a := by
  change ofFrac (Localization.mk a b) * ofFrac (algebraMap R (FractionRing R) (b : R)) =
    ofFrac (algebraMap R (FractionRing R) a)
  rw [← map_mul, Localization.mk_eq_mk', IsLocalization.mk'_spec (FractionRing R) a b]

lemma mkL_eq_div (a : R) (b : nonZeroDivisors R) :
    mkL a b = ι a / ι (b : R) := by
  rw [eq_div_iff (ι_ne_zero (nonZeroDivisors.ne_zero b.2))]
  exact mkL_mul_cancel_right a b

lemma L_induction_on {P : L → Prop} (x : L)
    (h : ∀ a : R, ∀ b : nonZeroDivisors R, P (mkL a b)) : P x := by
  change P (ofFrac (toFrac x))
  induction toFrac x using Localization.induction_on with
  | H ab => exact h ab.1 ab.2

/-! ### Section 1: Extending `ℚ`-derivations from `R` to `L` -/

noncomputable def extendFun (D : Derivation ℚ R R) (x : L) : L :=
  Localization.liftOn (S := nonZeroDivisors R) (toFrac x)
    (f := fun a b => (ι (D a) * ι (b : R) - ι a * ι (D (b : R))) / (ι (b : R) ^ 2))
    (by
      intro a₁ a₂ b₁ b₂ h
      have hmk : mkL a₁ b₁ = mkL a₂ b₂ := congrArg ofFrac (Localization.mk_eq_mk_iff.mpr h)
      have hab : a₁ * (b₂ : R) = a₂ * (b₁ : R) := by
        apply ι_injective
        rw [map_mul, map_mul]
        have h1 := mkL_mul_cancel_right a₁ b₁
        have h2 := mkL_mul_cancel_right a₂ b₂
        rw [hmk] at h1
        linear_combination ι (b₁ : R) * h2 - ι (b₂ : R) * h1
      have hD : D a₁ * (b₂ : R) + a₁ * D (b₂ : R) = D a₂ * (b₁ : R) + a₂ * D (b₁ : R) := by
        have := congrArg D hab
        simpa [D.leibniz, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc, add_comm] using this
      have hb1 : ι (b₁ : R) ^ 2 ≠ 0 := pow_ne_zero 2 (ι_ne_zero (nonZeroDivisors.ne_zero b₁.2))
      have hb2 : ι (b₂ : R) ^ 2 ≠ 0 := pow_ne_zero 2 (ι_ne_zero (nonZeroDivisors.ne_zero b₂.2))
      rw [div_eq_div_iff hb1 hb2]
      have hR :
          (D a₁ * (b₁ : R) - a₁ * D (b₁ : R)) * (b₂ : R) ^ 2 =
          (D a₂ * (b₂ : R) - a₂ * D (b₂ : R)) * (b₁ : R) ^ 2 := by
        linear_combination (b₁ : R) * (b₂ : R) * hD - (b₂ : R) * D (b₁ : R) * hab
          - (b₁ : R) * D (b₂ : R) * hab
      have := congrArg ι hR
      simpa only [map_mul, map_sub, map_pow] using this)

lemma extendFun_mkL (D : Derivation ℚ R R) (a : R) (b : nonZeroDivisors R) :
    extendFun D (mkL a b) =
      (ι (D a) * ι (b : R) - ι a * ι (D (b : R))) / (ι (b : R) ^ 2) := rfl

lemma extendFun_ι (D : Derivation ℚ R R) (a : R) : extendFun D (ι a) = ι (D a) := by
  have h1 : ι a = mkL a 1 := by
    rw [mkL_eq_div]; simp
  rw [h1, extendFun_mkL]
  simp

lemma extendFun_add (D : Derivation ℚ R R) (x y : L) :
    extendFun D (x + y) = extendFun D x + extendFun D y := by
  induction x using L_induction_on with
  | h a b =>
    induction y using L_induction_on with
    | h c d =>
      have hadd : mkL a b + mkL c d = mkL ((b : R) * c + (d : R) * a) (b * d) := by
        change ofFrac (Localization.mk a b) + ofFrac (Localization.mk c d) =
          ofFrac (Localization.mk ((b : R) * c + (d : R) * a) (b * d))
        rw [← map_add, Localization.add_mk]
      rw [hadd, extendFun_mkL, extendFun_mkL, extendFun_mkL]
      have hb : ι (b : R) ≠ 0 := ι_ne_zero (nonZeroDivisors.ne_zero b.2)
      have hd : ι (d : R) ≠ 0 := ι_ne_zero (nonZeroDivisors.ne_zero d.2)
      simp only [Submonoid.coe_mul, map_add, map_mul, D.leibniz, smul_eq_mul]
      field_simp
      ring

lemma extendFun_mul (D : Derivation ℚ R R) (x y : L) :
    extendFun D (x * y) = x * extendFun D y + y * extendFun D x := by
  induction x using L_induction_on with
  | h a b =>
    induction y using L_induction_on with
    | h c d =>
      have hmul : mkL a b * mkL c d = mkL (a * c) (b * d) := by
        change ofFrac (Localization.mk a b) * ofFrac (Localization.mk c d) =
          ofFrac (Localization.mk (a * c) (b * d))
        rw [← map_mul, Localization.mk_mul]
      rw [hmul, extendFun_mkL, extendFun_mkL, extendFun_mkL, mkL_eq_div a b, mkL_eq_div c d]
      have hb : ι (b : R) ≠ 0 := ι_ne_zero (nonZeroDivisors.ne_zero b.2)
      have hd : ι (d : R) ≠ 0 := ι_ne_zero (nonZeroDivisors.ne_zero d.2)
      simp only [Submonoid.coe_mul, map_add, map_mul, D.leibniz, smul_eq_mul]
      field_simp
      ring

lemma algebraMap_rat_L (q : ℚ) : algebraMap ℚ L q = ι (MvPolynomial.C q) := by
  change algebraMap ℚ L q = (ι.comp (algebraMap ℚ R)) q
  exact RingHom.congr_fun (Subsingleton.elim _ _) q

lemma extendFun_smul (D : Derivation ℚ R R) (q : ℚ) (x : L) :
    extendFun D (q • x) = q • extendFun D x := by
  rw [Algebra.smul_def, Algebra.smul_def, algebraMap_rat_L, extendFun_mul, extendFun_ι]
  simp

noncomputable def extendDeriv (D : Derivation ℚ R R) : Derivation ℚ L L where
  toFun := extendFun D
  map_add' := extendFun_add D
  map_smul' := extendFun_smul D
  map_one_eq_zero' := by
    change extendFun D 1 = 0
    rw [← map_one ι, extendFun_ι, D.map_one_eq_zero, map_zero]
  leibniz' x y := by
    simpa [smul_eq_mul] using extendFun_mul D x y

@[simp]
lemma extendDeriv_ι (D : Derivation ℚ R R) (a : R) : extendDeriv D (ι a) = ι (D a) :=
  extendFun_ι D a

lemma derivation_L_ext {E₁ E₂ : Derivation ℚ L L}
    (h : ∀ p : ℕ × ℕ, E₁ (ι (X p)) = E₂ (ι (X p))) : E₁ = E₂ := by
  have hR : ∀ a : R, E₁ (ι a) = E₂ (ι a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C q =>
      rw [← algebraMap_rat_L, E₁.map_algebraMap, E₂.map_algebraMap]
    | add a b ha hb =>
      simp only [map_add, ha, hb]
    | mul_X a p ha =>
      simp only [map_mul, E₁.leibniz, E₂.leibniz, smul_eq_mul, ha, h p]
  ext x
  induction x using L_induction_on with
  | h a b =>
    have hmul : mkL a b * ι (b : R) = ι a := mkL_mul_cancel_right a b
    have h1 := congrArg E₁ hmul
    have h2 := congrArg E₂ hmul
    simp only [E₁.leibniz, E₂.leibniz, smul_eq_mul, hR a, hR (b : R)] at h1 h2
    have h3 : ι (b : R) * E₁ (mkL a b) = ι (b : R) * E₂ (mkL a b) := by
      linear_combination h1 - h2
    exact mul_left_cancel₀ (ι_ne_zero (nonZeroDivisors.ne_zero b.2)) h3

/-! ### Section 2: Derivations `δ₀, δ₁` and partial derivatives `pderivL` on `L` -/

noncomputable def d₀ : Derivation ℚ R R :=
  MvPolynomial.mkDerivation ℚ (fun p : ℕ × ℕ => MvPolynomial.X (p.1 + 1, p.2))

noncomputable def d₁ : Derivation ℚ R R :=
  MvPolynomial.mkDerivation ℚ (fun p : ℕ × ℕ => MvPolynomial.X (p.1, p.2 + 1))

noncomputable def δL : Fin 2 → Derivation ℚ L L := ![extendDeriv d₀, extendDeriv d₁]

noncomputable def δ : Fin 2 → Derivation ℤ L L := fun i => (δL i).restrictScalars ℤ

noncomputable def pderivL (p : ℕ × ℕ) : Derivation ℚ L L := extendDeriv (MvPolynomial.pderiv p)

lemma δL_zero_ι_X (p : ℕ × ℕ) : δL 0 (ι (X p)) = ι (X (p.1 + 1, p.2)) := by
  simp [δL, d₀]

lemma δL_one_ι_X (p : ℕ × ℕ) : δL 1 (ι (X p)) = ι (X (p.1, p.2 + 1)) := by
  simp [δL, d₁]

lemma pderivL_ι_X (p q : ℕ × ℕ) : pderivL p (ι (X q)) = if q = p then 1 else 0 := by
  simp only [pderivL, extendDeriv_ι]
  by_cases h : q = p
  · subst h; simp
  · simp [h]

lemma δL_comm_zero_one : ⁅δL 0, δL 1⁆ = 0 := by
  apply derivation_L_ext
  intro p
  simp [Derivation.commutator_apply, δL_zero_ι_X, δL_one_ι_X]

lemma δ_comm : ∀ i j : Fin 2, ∀ x : L, δ i (δ j x) = δ j (δ i x) := by
  intro i j x
  fin_cases i <;> fin_cases j
  · rfl
  · have h := congrArg (fun E : Derivation ℚ L L => E x) δL_comm_zero_one
    simp only [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] at h
    exact h
  · have h := congrArg (fun E : Derivation ℚ L L => E x) δL_comm_zero_one
    simp only [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] at h
    exact h.symm
  · rfl

lemma comm_pderivL_δL_zero (p : ℕ × ℕ) (x : L) :
    pderivL p (δL 0 x) = δL 0 (pderivL p x) + if 0 < p.1 then pderivL (p.1 - 1, p.2) x else 0 := by
  suffices h : ⁅pderivL p, δL 0⁆ = if 0 < p.1 then pderivL (p.1 - 1, p.2) else 0 by
    have hx := congrArg (fun E : Derivation ℚ L L => E x) h
    simp only [Derivation.commutator_apply] at hx
    split_ifs at hx ⊢
    · exact eq_add_of_sub_eq' hx
    · simp only [Derivation.zero_apply] at hx
      exact eq_add_of_sub_eq' hx
  apply derivation_L_ext
  intro q
  simp only [Derivation.commutator_apply, δL_zero_ι_X, pderivL_ι_X]
  have hzero : δL 0 (if q = p then (1 : L) else 0) = 0 := by
    split_ifs <;> simp
  rw [hzero, sub_zero]
  by_cases hp : 0 < p.1
  · rw [if_pos hp, pderivL_ι_X]
    have hiff : (q.1 + 1, q.2) = p ↔ q = (p.1 - 1, p.2) := by
      rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
      simp only [Prod.mk.injEq] at hp ⊢; omega
    simp [hiff]
  · rw [if_neg hp, Derivation.zero_apply]
    have hne : (q.1 + 1, q.2) ≠ p := by
      rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
      simp only [ne_eq, Prod.mk.injEq] at hp ⊢; omega
    simp [hne]

lemma comm_pderivL_δL_one (p : ℕ × ℕ) (x : L) :
    pderivL p (δL 1 x) = δL 1 (pderivL p x) + if 0 < p.2 then pderivL (p.1, p.2 - 1) x else 0 := by
  suffices h : ⁅pderivL p, δL 1⁆ = if 0 < p.2 then pderivL (p.1, p.2 - 1) else 0 by
    have hx := congrArg (fun E : Derivation ℚ L L => E x) h
    simp only [Derivation.commutator_apply] at hx
    split_ifs at hx ⊢
    · exact eq_add_of_sub_eq' hx
    · simp only [Derivation.zero_apply] at hx
      exact eq_add_of_sub_eq' hx
  apply derivation_L_ext
  intro q
  simp only [Derivation.commutator_apply, δL_one_ι_X, pderivL_ι_X]
  have hzero : δL 1 (if q = p then (1 : L) else 0) = 0 := by
    split_ifs <;> simp
  rw [hzero, sub_zero]
  by_cases hp : 0 < p.2
  · rw [if_pos hp, pderivL_ι_X]
    have hiff : (q.1, q.2 + 1) = p ↔ q = (p.1, p.2 - 1) := by
      rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
      simp only [Prod.mk.injEq] at hp ⊢; omega
    simp [hiff]
  · rw [if_neg hp, Derivation.zero_apply]
    have hne : (q.1, q.2 + 1) ≠ p := by
      rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
      simp only [ne_eq, Prod.mk.injEq] at hp ⊢; omega
    simp [hne]

/-! ### Section 3: Base field `K = ⊥`, generator `η`, and its Kolchin polynomial -/

noncomputable abbrev K : Subfield L := ⊥

lemma mem_K_iff (x : L) : x ∈ K ↔ ∃ q : ℚ, algebraMap ℚ L q = x := by
  constructor
  · intro hx
    have hle : K ≤ (algebraMap ℚ L).fieldRange := bot_le
    obtain ⟨q, hq⟩ := hle hx
    exact ⟨q, hq⟩
  · rintro ⟨q, rfl⟩
    have hq : algebraMap ℚ L q = (K.subtype.comp (algebraMap ℚ K)) q :=
      RingHom.congr_fun (Subsingleton.elim _ _) q
    rw [hq]
    exact (algebraMap ℚ K q).2

lemma δ_mem_K (i : Fin 2) {x : L} (hx : x ∈ K) : δ i x ∈ K := by
  obtain ⟨q, rfl⟩ := (mem_K_iff x).mp hx
  have h0 : δ i (algebraMap ℚ L q) = 0 := (δL i).map_algebraMap q
  rw [h0]
  exact K.zero_mem

noncomputable def η : Fin 1 → L := fun _ => ι (X (0, 0))

lemma iterDeriv_fin2 (α : Fin 2 → ℕ) (x : L) :
    iterDeriv δ α x = (δL 0)^[α 0] ((δL 1)^[α 1] x) := by
  unfold iterDeriv
  have hfr : List.finRange 2 = [0, 1] := by decide
  rw [hfr]
  rfl

lemma δL_zero_iterate_X (n a b : ℕ) : (δL 0)^[n] (ι (X (a, b))) = ι (X (a + n, b)) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, δL_zero_ι_X, ih]
    congr 1; congr 1; ext
    · simp; omega
    · rfl

lemma δL_one_iterate_X (n a b : ℕ) : (δL 1)^[n] (ι (X (a, b))) = ι (X (a, b + n)) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, δL_one_ι_X, ih]
    congr 1; congr 1; ext
    · rfl
    · simp; omega

lemma iterDeriv_η (α : Fin 2 → ℕ) :
    iterDeriv δ α (η 0) = ι (X (α 0, α 1)) := by
  rw [iterDeriv_fin2, η, δL_one_iterate_X, δL_zero_iterate_X]
  simp

lemma adjoin_allDerivs_η_eq_top : IntermediateField.adjoin K (allDerivs δ η) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hX : ∀ p : ℕ × ℕ, ι (X p) ∈ IntermediateField.adjoin K (allDerivs δ η) := by
    intro p
    apply IntermediateField.subset_adjoin
    refine ⟨0, ![p.1, p.2], ?_⟩
    rw [iterDeriv_η]
    simp
  have hR : ∀ a : R, ι a ∈ IntermediateField.adjoin K (allDerivs δ η) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C q =>
      rw [← algebraMap_rat_L]
      exact IntermediateField.algebraMap_mem (IntermediateField.adjoin K (allDerivs δ η))
        (⟨algebraMap ℚ L q, (mem_K_iff _).mpr ⟨q, rfl⟩⟩ : K)
    | add a b ha hb =>
      rw [map_add]; exact add_mem ha hb
    | mul_X a p ha =>
      rw [map_mul]; exact mul_mem ha (hX p)
  induction x using L_induction_on with
  | h a b =>
    rw [mkL_eq_div]
    exact div_mem (hR a) (hR (b : R))

/-! ### Section 4: Relating `AlgebraicIndependent ℚ` and `AlgebraicIndependent K`, plus `trdeg` -/

noncomputable def ratEquivK : ℚ ≃+* K :=
  RingEquiv.ofBijective (RingHom.codRestrict (algebraMap ℚ L) K (fun q => (mem_K_iff _).mpr ⟨q, rfl⟩))
    ⟨fun _ _ h => (algebraMap ℚ L).injective (congrArg Subtype.val h),
     fun ⟨x, hx⟩ => by
       obtain ⟨q, rfl⟩ := (mem_K_iff x).mp hx
       exact ⟨q, Subtype.ext rfl⟩⟩

lemma algebraicIndependent_K_of_rat {ι' : Type*} {f : ι' → L}
    (hf : AlgebraicIndependent ℚ f) : AlgebraicIndependent K f := by
  rw [algebraicIndependent_iff] at hf ⊢
  intro p hp
  let pQ : MvPolynomial ι' ℚ := MvPolynomial.map ratEquivK.symm.toRingHom p
  have hmap : MvPolynomial.aeval f pQ = MvPolynomial.aeval f p := by
    have hcomp :
        (MvPolynomial.aeval f : MvPolynomial ι' ℚ →ₐ[ℚ] L).toRingHom.comp
          (MvPolynomial.map ratEquivK.symm.toRingHom) =
        (MvPolynomial.aeval f : MvPolynomial ι' K →ₐ[K] L).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        change algebraMap ℚ L (ratEquivK.symm c) = (c : L)
        have h1 : ratEquivK (ratEquivK.symm c) = c := ratEquivK.apply_symm_apply c
        exact congrArg Subtype.val h1
      · intro i
        simp
    exact RingHom.congr_fun hcomp p
  have hpQ : pQ = 0 := hf pQ (hmap.trans hp)
  have hinj : Function.Injective (MvPolynomial.map (σ := ι') ratEquivK.symm.toRingHom) :=
    MvPolynomial.map_injective _ ratEquivK.symm.injective
  exact hinj (hpQ.trans (map_zero _).symm)

noncomputable def ιAlgHom : R →ₐ[ℚ] L where
  toRingHom := ι
  commutes' q := (algebraMap_rat_L q).symm

lemma algebraicIndependent_X_L : AlgebraicIndependent K (fun p : ℕ × ℕ => ι (X p)) := by
  apply algebraicIndependent_K_of_rat
  have h1 : AlgebraicIndependent ℚ (X (R := ℚ) (σ := ℕ × ℕ)) :=
    MvPolynomial.algebraicIndependent_X (ℕ × ℕ) ℚ
  exact h1.map' (f := ιAlgHom) ι_injective

def triFinset (t : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (t + 1) ×ˢ Finset.range (t + 1)).filter (fun p => p.1 + p.2 ≤ t)

lemma card_triFinset (t : ℕ) : (triFinset t).card = (t + 1) * (t + 2) / 2 := by
  induction t with
  | zero =>
    decide
  | succ t ih =>
    have hsplit : triFinset (t + 1) =
        triFinset t ∪ (Finset.range (t + 2)).image (fun i => (i, t + 1 - i)) := by
      ext ⟨a, b⟩
      simp only [triFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hle : a + b ≤ t
        · exact Or.inl ⟨⟨by omega, by omega⟩, hle⟩
        · exact Or.inr ⟨a, by omega, rfl, by omega⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨i, hi, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint (triFinset t) ((Finset.range (t + 2)).image (fun i => (i, t + 1 - i))) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [triFinset, Finset.mem_filter] at h1
      simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
      rcases h2 with ⟨i, hi, rfl, rfl⟩
      omega
    have hinj : Set.InjOn (fun i : ℕ => (i, t + 1 - i)) (Finset.range (t + 2) : Set ℕ) := by
      intro i _ j _ hij
      exact (Prod.mk.inj hij).1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injOn hinj,
      Finset.card_range]
    obtain ⟨m, hm⟩ := (Nat.even_mul_succ_self (t + 1)).two_dvd
    have h2 : (t + 1 + 1) * (t + 1 + 2) = 2 * (m + (t + 2)) := by linarith
    rw [hm, h2]
    omega

lemma derivsUpTo_η_eq (t : ℕ) :
    derivsUpTo δ η t = Set.range (fun p : triFinset t => ι (X p.1)) := by
  ext y
  simp only [derivsUpTo, Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, Prod.exists, triFinset,
    Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨a, α, hsum, rfl⟩
    have ha : a = 0 := Fin.eq_zero a
    subst ha
    rw [iterDeriv_η]
    have hsum' : α 0 + α 1 ≤ t := by simpa [Fin.sum_univ_two] using hsum
    exact ⟨α 0, α 1, ⟨⟨by omega, by omega⟩, hsum'⟩, rfl⟩
  · rintro ⟨a, b, ⟨⟨_, _⟩, hab⟩, rfl⟩
    refine ⟨0, ![a, b], ?_, ?_⟩
    · simpa [Fin.sum_univ_two] using hab
    · rw [iterDeriv_η]; simp

lemma trdeg_η (t : ℕ) :
    Algebra.trdeg K ↥(IntermediateField.adjoin K (derivsUpTo δ η t)) =
      (((t + 1) * (t + 2) / 2 : ℕ) : Cardinal) := by
  set E := IntermediateField.adjoin K (derivsUpTo δ η t)
  let x : triFinset t → E := fun p =>
    ⟨ι (X p.1), IntermediateField.subset_adjoin K _ (by rw [derivsUpTo_η_eq]; exact ⟨p, rfl⟩)⟩
  have hind : AlgebraicIndependent K x := by
    have hsub : AlgebraicIndependent K (fun p : triFinset t => ι (X p.1)) :=
      algebraicIndependent_X_L.comp Subtype.val Subtype.val_injective
    exact AlgebraicIndependent.of_comp (E.val) hsub
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) E := by
    let A : Subalgebra K E := Algebra.adjoin K (Set.range x)
    let F : IntermediateField K L :=
      { carrier := {z : L | ∃ u v : A, ((v : E) : L) ≠ 0 ∧ ((v : E) : L) * z = ((u : E) : L)}
        mul_mem' := by
          rintro z₁ z₂ ⟨u₁, v₁, hv₁, h₁⟩ ⟨u₂, v₂, hv₂, h₂⟩
          refine ⟨u₁ * u₂, v₁ * v₂, mul_ne_zero hv₁ hv₂, ?_⟩
          simp only [Subalgebra.coe_mul, IntermediateField.coe_mul]
          linear_combination ((v₂ : E) : L) * z₂ * h₁ + ((u₁ : E) : L) * h₂
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro z₁ z₂ ⟨u₁, v₁, hv₁, h₁⟩ ⟨u₂, v₂, hv₂, h₂⟩
          refine ⟨u₁ * v₂ + u₂ * v₁, v₁ * v₂, mul_ne_zero hv₁ hv₂, ?_⟩
          simp only [Subalgebra.coe_add, Subalgebra.coe_mul, IntermediateField.coe_add,
            IntermediateField.coe_mul]
          linear_combination ((v₂ : E) : L) * h₁ + ((v₁ : E) : L) * h₂
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        inv_mem' := by
          rintro z ⟨u, v, hv, h⟩
          by_cases hz : z = 0
          · subst hz; refine ⟨0, 1, one_ne_zero, by simp⟩
          · have hu : ((u : E) : L) ≠ 0 := by
              intro hu0
              rw [hu0] at h
              exact (mul_eq_zero.mp h).elim hv hz
            refine ⟨v, u, hu, ?_⟩
            rw [← h, mul_assoc, mul_inv_cancel₀ hz, mul_one]
        algebraMap_mem' := fun c => ⟨algebraMap K A c, 1, one_ne_zero, by simp⟩ }
    have hEF : E ≤ F := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [derivsUpTo_η_eq] at hz
      obtain ⟨p, rfl⟩ := hz
      exact ⟨⟨x p, Algebra.subset_adjoin ⟨p, rfl⟩⟩, 1, one_ne_zero, by simp [x]⟩
    constructor
    intro z
    obtain ⟨u, v, hv, huv⟩ := hEF z.2
    let p : Polynomial A := Polynomial.C v * Polynomial.X - Polynomial.C u
    have hp0 : p ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun q : Polynomial A => q.coeff 1) h0
      simp only [p, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
        mul_one, Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at hcoeff
      exact hv (by simp [hcoeff])
    refine ⟨p, hp0, ?_⟩
    have hsub : Polynomial.aeval z p = (v : E) * z - (u : E) := by
      simp [p]
    rw [hsub]
    apply Subtype.ext
    change ((v : E) : L) * (z : L) - ((u : E) : L) = 0
    exact sub_eq_zero.mpr huv
  have htb : IsTranscendenceBasis K x :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, halg⟩
  rw [← htb.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Fintype.card_coe, card_triFinset]

noncomputable def ωη : Polynomial ℚ :=
  Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (3 / 2 : ℚ) * Polynomial.X + 1

lemma isKolchinPoly_η : IsKolchinPoly K δ η ωη := by
  refine ⟨0, fun t _ => ⟨(t + 1) * (t + 2) / 2, trdeg_η t, ?_⟩⟩
  have heven : 2 ∣ (t + 1) * (t + 2) := (Nat.even_mul_succ_self (t + 1)).two_dvd
  obtain ⟨m, hm⟩ := heven
  have hdiv : (t + 1) * (t + 2) / 2 = m := by omega
  rw [hdiv]
  have hmQ : ((t : ℚ) + 1) * ((t : ℚ) + 2) = 2 * (m : ℚ) := by
    exact_mod_cast hm
  simp only [ωη, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  linarith

lemma degree_ωη : ωη.degree = (2 : WithBot ℕ) := by
  have hne : ωη ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial ℚ => p.eval 0) h0
    norm_num [ωη] at this
  have hnat : ωη.natDegree = 2 := by
    apply le_antisymm
    · unfold ωη; compute_degree!
    · apply Polynomial.le_natDegree_of_ne_zero
      norm_num [ωη, Polynomial.coeff_one]
  rw [Polynomial.degree_eq_natDegree hne, hnat]
  rfl

/-! ### Section 5: Every `f ∈ L \ K` has a nonzero partial derivative `pderivL p f ≠ 0` -/

lemma poly_eq_C_mul_of_deriv_mul_eq {F : Type*} [Field F] [CharZero F] :
    ∀ (d : ℕ) {A B : Polynomial F}, B ≠ 0 → B.natDegree ≤ d →
      A.derivative * B = A * B.derivative → ∃ c : F, A = Polynomial.C c * B := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro A B hB hBd h
    let Q := A / B
    let rem := A % B
    have hdiv : A = Q * B + rem := by
      have := EuclideanDomain.div_add_mod A B
      simpa [Q, rem, mul_comm] using this.symm
    have hQB : Q.derivative * B ^ 2 = rem * B.derivative - rem.derivative * B := by
      have hA' : A.derivative = Q.derivative * B + Q * B.derivative + rem.derivative := by
        rw [hdiv]
        simp [Polynomial.derivative_add, Polynomial.derivative_mul]
      have h1 : (Q.derivative * B + Q * B.derivative + rem.derivative) * B =
          (Q * B + rem) * B.derivative := by
        rw [← hA', ← hdiv]; exact h
      linear_combination h1
    have hQ' : Q.derivative = 0 := by
      by_contra hne
      have hB2 : B ^ 2 ≠ 0 := pow_ne_zero 2 hB
      have hdegL : 2 * B.natDegree ≤ (Q.derivative * B ^ 2).natDegree := by
        rw [Polynomial.natDegree_mul hne hB2, Polynomial.natDegree_pow]
        omega
      by_cases hrem : rem = 0
      · rw [hrem, Polynomial.derivative_zero] at hQB
        simp only [zero_mul, sub_zero] at hQB
        exact mul_ne_zero hne hB2 hQB
      · have hrem_lt : rem.natDegree < B.natDegree :=
          Polynomial.natDegree_lt_natDegree hrem (EuclideanDomain.mod_lt A hB)
        have h1 : (rem * B.derivative).natDegree < 2 * B.natDegree := by
          by_cases hB' : B.derivative = 0
          · rw [hB', mul_zero, Polynomial.natDegree_zero]; omega
          · rw [Polynomial.natDegree_mul hrem hB']
            have := Polynomial.natDegree_derivative_le B
            omega
        have h2 : (rem.derivative * B).natDegree < 2 * B.natDegree := by
          by_cases hrem' : rem.derivative = 0
          · rw [hrem', zero_mul, Polynomial.natDegree_zero]; omega
          · rw [Polynomial.natDegree_mul hrem' hB]
            have := Polynomial.natDegree_derivative_le rem
            omega
        have hdegR : (rem * B.derivative - rem.derivative * B).natDegree < 2 * B.natDegree :=
          lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt h1 h2)
        rw [hQB] at hdegL
        omega
    have hQdeg0 : Q.natDegree = 0 := Polynomial.derivative_eq_zero.mp hQ'
    let c : F := Q.coeff 0
    have hc : Q = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hQdeg0
    by_cases hrem : rem = 0
    · exact ⟨c, by rw [hdiv, hc, hrem, add_zero]⟩
    · have hrem_lt : rem.natDegree < B.natDegree :=
        Polynomial.natDegree_lt_natDegree hrem (EuclideanDomain.mod_lt A hB)
      have hrem_eq : B.derivative * rem = B * rem.derivative := by
        rw [hQ', zero_mul] at hQB
        linear_combination -hQB
      obtain ⟨e, he⟩ := ih rem.natDegree (lt_of_lt_of_le hrem_lt hBd) hrem le_rfl hrem_eq
      have hle : B.natDegree ≤ rem.natDegree := by
        rw [he]
        exact Polynomial.natDegree_C_mul_le e rem
      omega

lemma mvPoly_eq_C_mul_of_pderiv_mul_eq :
    ∀ (k : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ], Fintype.card σ = k →
      ∀ {a b : MvPolynomial σ ℚ}, b ≠ 0 →
        (∀ p : σ, MvPolynomial.pderiv p a * b = a * MvPolynomial.pderiv p b) →
        ∃ q : ℚ, a = MvPolynomial.C q * b := by
  intro k
  induction k with
  | zero =>
    intro σ _ _ hk a b hb _
    have : IsEmpty σ := Fintype.card_eq_zero_iff.mp hk
    let e := MvPolynomial.isEmptyAlgEquiv ℚ σ
    set qa := e a
    set qb := e b
    have ha : a = MvPolynomial.C qa := e.injective (by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl)
    have hbC : b = MvPolynomial.C qb := e.injective (by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl)
    have hb0 : qb ≠ 0 := by
      intro h0
      apply hb
      rw [hbC, h0, map_zero]
    refine ⟨qa / qb, ?_⟩
    rw [ha, hbC, ← map_mul, div_mul_cancel₀ _ hb0]
  | succ k ih =>
    intro σ _ _ hk a b hb hpd
    have hne : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨p₀⟩ := hne
    let σ' := {p : σ // p ≠ p₀}
    have hcard : Fintype.card σ' = k := by
      have := Fintype.card_subtype_compl (fun p : σ => p = p₀)
      simp only [Fintype.card_unique, hk] at this
      exact this
    let eqv : σ ≃ Option σ' :=
      { toFun := fun p => if h : p = p₀ then none else some ⟨p, h⟩
        invFun := fun o => o.elim p₀ Subtype.val
        left_inv := fun p => by by_cases h : p = p₀ <;> simp [h]
        right_inv := fun o => by
          cases o with
          | none => simp
          | some x => simp [x.2] }
    let e : MvPolynomial σ ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial σ' ℚ) :=
      (MvPolynomial.renameEquiv ℚ eqv).trans (MvPolynomial.optionEquivLeft ℚ σ')
    let emb : MvPolynomial σ' ℚ →ₐ[ℚ] MvPolynomial σ ℚ := MvPolynomial.rename Subtype.val
    have he_emb : ∀ u : MvPolynomial σ' ℚ, e (emb u) = Polynomial.C u := by
      intro u
      induction u using MvPolynomial.induction_on with
      | C q => simp [e, emb]
      | add u₁ u₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X u p hu =>
        simp only [map_mul, hu, emb, e, AlgEquiv.trans_apply, MvPolynomial.rename_X,
          MvPolynomial.renameEquiv_apply, MvPolynomial.optionEquivLeft_X_some, eqv,
          Equiv.coe_fn_mk, dif_neg p.2, Subtype.eta]
    have he_pderiv_p₀ : ∀ f : MvPolynomial σ ℚ, e (MvPolynomial.pderiv p₀ f) = (e f).derivative := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C q => simp [e]
      | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X f p hf =>
        simp only [MvPolynomial.pderiv_mul, map_add, map_mul, hf, Polynomial.derivative_mul]
        by_cases hp : p = p₀
        · subst hp
          have hX : e (X p) = Polynomial.X := by
            simp [e, eqv]
          rw [hX]
          simp
        · have hX : e (X p) = Polynomial.C (X ⟨p, hp⟩) := by
            simp [e, eqv, hp]
          rw [hX, MvPolynomial.pderiv_X_of_ne hp]
          simp
    let F' := FractionRing (MvPolynomial σ' ℚ)
    let φ : MvPolynomial σ' ℚ →+* F' := algebraMap (MvPolynomial σ' ℚ) F'
    have hφ_inj : Function.Injective φ := IsFractionRing.injective (MvPolynomial σ' ℚ) F'
    let A : Polynomial F' := (e a).map φ
    let B : Polynomial F' := (e b).map φ
    have hB : B ≠ 0 := by
      intro h0
      have heb0 : e b = 0 := Polynomial.map_injective φ hφ_inj (h0.trans (Polynomial.map_zero φ).symm)
      exact hb (e.injective (heb0.trans (map_zero _).symm))
    have hAB : A.derivative * B = A * B.derivative := by
      have h1 := congrArg (fun f => (e f).map φ) (hpd p₀)
      simp only [map_mul, Polynomial.map_mul, he_pderiv_p₀] at h1
      simpa only [A, B, Polynomial.derivative_map] using h1
    obtain ⟨c, hc⟩ := poly_eq_C_mul_of_deriv_mul_eq B.natDegree hB le_rfl hAB
    induction c using Localization.induction_on with
    | H uv =>
      rcases uv with ⟨u, v⟩
      have hv0 : (v : MvPolynomial σ' ℚ) ≠ 0 := nonZeroDivisors.ne_zero v.2
      have hcv : φ (v : MvPolynomial σ' ℚ) * Localization.mk u v = φ u := by
        rw [Localization.mk_eq_mk']
        exact IsLocalization.mk'_spec' F' u v
      have hCv : Polynomial.C (φ (v : MvPolynomial σ' ℚ)) * A = Polynomial.C (φ u) * B := by
        rw [hc, ← mul_assoc, ← Polynomial.C_mul, hcv]
      have hpoly : Polynomial.C (v : MvPolynomial σ' ℚ) * e a = Polynomial.C u * e b := by
        apply Polynomial.map_injective φ hφ_inj
        simpa [A, B, Polynomial.map_mul, Polynomial.map_C] using hCv
      have hba : emb (v : MvPolynomial σ' ℚ) * a = emb u * b := by
        apply e.injective
        simpa [map_mul, he_emb] using hpoly
      have hemb_inj : Function.Injective emb :=
        MvPolynomial.rename_injective Subtype.val Subtype.val_injective
      have hpderiv_emb : ∀ (p' : σ') (w : MvPolynomial σ' ℚ),
          MvPolynomial.pderiv p'.1 (emb w) = emb (MvPolynomial.pderiv p' w) := by
        intro p' w
        induction w using MvPolynomial.induction_on with
        | C q => simp [emb]
        | add w₁ w₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X w q hw =>
          simp only [map_mul, MvPolynomial.pderiv_mul, hw, emb, MvPolynomial.rename_X]
          by_cases hqp : q = p'
          · subst hqp; simp
          · have hne' : q.1 ≠ p'.1 := fun h => hqp (Subtype.ext h)
            simp [MvPolynomial.pderiv_X_of_ne hqp, MvPolynomial.pderiv_X_of_ne hne']
      have huv_pd : ∀ p' : σ',
          MvPolynomial.pderiv p' u * (v : MvPolynomial σ' ℚ) =
          u * MvPolynomial.pderiv p' (v : MvPolynomial σ' ℚ) := by
        intro p'
        have h1 := congrArg (MvPolynomial.pderiv p'.1) hba
        simp only [MvPolynomial.pderiv_mul, hpderiv_emb] at h1
        have h2 : emb (MvPolynomial.pderiv p' (v : MvPolynomial σ' ℚ)) * a * b =
            emb (MvPolynomial.pderiv p' u) * b ^ 2 := by
          linear_combination b * h1 - emb (v : MvPolynomial σ' ℚ) * hpd p'.1
            - MvPolynomial.pderiv p'.1 b * hba
        have h3 : emb (MvPolynomial.pderiv p' (v : MvPolynomial σ' ℚ) * u) * b ^ 2 =
            emb (MvPolynomial.pderiv p' u * (v : MvPolynomial σ' ℚ)) * b ^ 2 := by
          simp only [map_mul]
          linear_combination emb (v : MvPolynomial σ' ℚ) * h2
            - emb (MvPolynomial.pderiv p' (v : MvPolynomial σ' ℚ)) * b * hba
        have h4 := mul_right_cancel₀ (pow_ne_zero 2 hb) h3
        exact (hemb_inj h4).symm.trans (mul_comm _ _)
      obtain ⟨q, hq⟩ := ih hcard hv0 huv_pd
      refine ⟨q, ?_⟩
      have h5 : emb (v : MvPolynomial σ' ℚ) * a = emb (v : MvPolynomial σ' ℚ) * (MvPolynomial.C q * b) := by
        rw [hba, hq, map_mul]
        simp only [emb, MvPolynomial.rename_C]
        ring
      have hev0 : emb (v : MvPolynomial σ' ℚ) ≠ 0 :=
        fun h => hv0 (hemb_inj (h.trans (map_zero _).symm))
      exact mul_left_cancel₀ hev0 h5

lemma exists_pderivL_ne_zero {f : L} (hf : f ∉ K) : ∃ p : ℕ × ℕ, pderivL p f ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hf
  induction f using L_induction_on with
  | h a b =>
    have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.2
    let S : Finset (ℕ × ℕ) := a.vars ∪ (b : R).vars
    let emb : MvPolynomial S ℚ →ₐ[ℚ] R := MvPolynomial.rename Subtype.val
    have hlift : ∀ g : R, g.vars ⊆ S → ∃ g' : MvPolynomial S ℚ, emb g' = g := by
      intro g hg
      have hsupp : g ∈ MvPolynomial.supported ℚ (S : Set (ℕ × ℕ)) :=
        MvPolynomial.supported_mono (by intro x hx; exact hg hx) g.mem_supported_vars
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hsupp
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨MvPolynomial.X ⟨p, hp⟩, by simp [emb]⟩
      · intro q
        exact ⟨MvPolynomial.C q, by simp [emb]⟩
      · rintro _ _ _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
        exact ⟨g₁ + g₂, map_add emb g₁ g₂⟩
      · rintro _ _ _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
        exact ⟨g₁ * g₂, map_mul emb g₁ g₂⟩
    obtain ⟨a', ha'⟩ := hlift a Finset.subset_union_left
    obtain ⟨b', hb'⟩ := hlift (b : R) Finset.subset_union_right
    have hb'0 : b' ≠ 0 := fun h => hb0 (by rw [← hb', h, map_zero])
    have hemb_inj : Function.Injective emb :=
      MvPolynomial.rename_injective Subtype.val Subtype.val_injective
    have hpderiv_emb : ∀ (p : S) (w : MvPolynomial S ℚ),
        MvPolynomial.pderiv p.1 (emb w) = emb (MvPolynomial.pderiv p w) := by
      intro p w
      induction w using MvPolynomial.induction_on with
      | C q => simp [emb]
      | add w₁ w₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X w q hw =>
        simp only [map_mul, MvPolynomial.pderiv_mul, hw, emb, MvPolynomial.rename_X]
        by_cases hqp : q = p
        · subst hqp; simp
        · have hne' : q.1 ≠ p.1 := fun h => hqp (Subtype.ext h)
          simp [MvPolynomial.pderiv_X_of_ne hqp, MvPolynomial.pderiv_X_of_ne hne']
    have hpd : ∀ p : S, MvPolynomial.pderiv p a' * b' = a' * MvPolynomial.pderiv p b' := by
      intro p
      have h0 : pderivL p.1 (mkL a b) = 0 := hall p.1
      change extendFun (MvPolynomial.pderiv p.1) (mkL a b) = 0 at h0
      rw [extendFun_mkL, div_eq_zero_iff] at h0
      have hden : ι (b : R) ^ 2 ≠ 0 := pow_ne_zero 2 (ι_ne_zero hb0)
      have hnum : ι (MvPolynomial.pderiv p.1 a) * ι (b : R) -
          ι a * ι (MvPolynomial.pderiv p.1 (b : R)) = 0 := h0.resolve_right hden
      have hR : MvPolynomial.pderiv p.1 a * (b : R) = a * MvPolynomial.pderiv p.1 (b : R) := by
        apply ι_injective
        rw [map_mul, map_mul]
        exact sub_eq_zero.mp hnum
      apply hemb_inj
      simpa only [map_mul, ← hpderiv_emb, ha', hb'] using hR
    obtain ⟨q, hq⟩ := mvPoly_eq_C_mul_of_pderiv_mul_eq (Fintype.card S) rfl hb'0 hpd
    have hab : a = MvPolynomial.C q * (b : R) := by
      rw [← ha', ← hb', hq, map_mul]
      simp [emb]
    rw [mem_K_iff]
    refine ⟨q, ?_⟩
    rw [algebraMap_rat_L, mkL_eq_div, hab, map_mul, mul_div_cancel_right₀ _ (ι_ne_zero hb0)]

/-! ### Section 6: Lexicographic triangularity and algebraic independence of `{δ^α f}` -/

def lexLt (p q : ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

lemma lexLt_irrefl (p : ℕ × ℕ) : ¬ lexLt p p := by
  simp [lexLt]

lemma lexLt_trans {p q r : ℕ × ℕ} (h1 : lexLt p q) (h2 : lexLt q r) : lexLt p r := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;>
    simp only [lexLt] <;> omega

lemma lexLt_trichotomy (p q : ℕ × ℕ) : lexLt p q ∨ p = q ∨ lexLt q p := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  simp only [lexLt, Prod.mk.injEq]
  omega

lemma exists_lexMax (S : Finset (ℕ × ℕ)) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ p ∈ S, p ≠ m → lexLt p m := by
  induction S using Finset.induction_on with
  | empty => cases hS with | intro x hx => cases hx
  | @insert x s hx ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hmS, hm⟩ := ih hs
      rcases lexLt_trichotomy x m with hxm | rfl | hmx
      · refine ⟨m, Finset.mem_insert_of_mem hmS, fun p hp hpm => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hps
        · exact hxm
        · exact hm p hps hpm
      · exact (hx hmS).elim
      · refine ⟨x, Finset.mem_insert_self x s, fun p hp hpx => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hps
        · exact (hpx rfl).elim
        · by_cases hpm : p = m
          · subst hpm; exact hmx
          · exact lexLt_trans (hm p hps hpm) hmx
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨x, Finset.mem_singleton_self x, fun p hp hpx => (hpx (Finset.mem_singleton.mp hp)).elim⟩

lemma pderivL_eq_zero_of_notMem_vars (a : R) (b : nonZeroDivisors R) {p : ℕ × ℕ}
    (ha : p ∉ a.vars) (hb : p ∉ (b : R).vars) :
    pderivL p (mkL a b) = 0 := by
  change extendFun (MvPolynomial.pderiv p) (mkL a b) = 0
  rw [extendFun_mkL, MvPolynomial.pderiv_eq_zero_of_notMem_vars ha,
    MvPolynomial.pderiv_eq_zero_of_notMem_vars hb]
  simp

lemma exists_lexMax_pderivL {f : L} (hf : f ∉ K) :
    ∃ γ : ℕ × ℕ, pderivL γ f ≠ 0 ∧ ∀ β : ℕ × ℕ, lexLt γ β → pderivL β f = 0 := by
  classical
  obtain ⟨p₀, hp₀⟩ := exists_pderivL_ne_zero hf
  induction f using L_induction_on with
  | h a b =>
    let S : Finset (ℕ × ℕ) := (a.vars ∪ (b : R).vars).filter (fun p => pderivL p (mkL a b) ≠ 0)
    have hS : S.Nonempty := by
      refine ⟨p₀, Finset.mem_filter.mpr ⟨?_, hp₀⟩⟩
      by_contra hnot
      simp only [Finset.mem_union, not_or] at hnot
      exact hp₀ (pderivL_eq_zero_of_notMem_vars a b hnot.1 hnot.2)
    obtain ⟨γ, hγS, hγmax⟩ := exists_lexMax S hS
    refine ⟨γ, (Finset.mem_filter.mp hγS).2, fun β hγβ => ?_⟩
    by_contra hβ
    have hβS : β ∈ S := by
      refine Finset.mem_filter.mpr ⟨?_, hβ⟩
      by_contra hnot
      simp only [Finset.mem_union, not_or] at hnot
      exact hβ (pderivL_eq_zero_of_notMem_vars a b hnot.1 hnot.2)
    have hne : β ≠ γ := fun h => lexLt_irrefl γ (h ▸ hγβ)
    exact lexLt_irrefl γ (lexLt_trans hγβ (hγmax β hβS hne))

lemma step_δL_zero {h c : L} {μ : ℕ × ℕ}
    (hvan : ∀ β, lexLt μ β → pderivL β h = 0) (hdiag : pderivL μ h = c) :
    (∀ β, lexLt (μ.1 + 1, μ.2) β → pderivL β (δL 0 h) = 0) ∧
    pderivL (μ.1 + 1, μ.2) (δL 0 h) = c := by
  constructor
  · intro β hβ
    rw [comm_pderivL_δL_zero]
    have h1 : lexLt μ β := lexLt_trans (q := (μ.1 + 1, μ.2)) (Or.inl (Nat.lt_succ_self μ.1)) hβ
    rw [hvan β h1, map_zero, zero_add]
    split_ifs with hpos
    · apply hvan
      rcases μ with ⟨a, b⟩; rcases β with ⟨u, v⟩
      simp only [lexLt] at hβ ⊢; omega
    · rfl
  · rw [comm_pderivL_δL_zero]
    have h1 : lexLt μ (μ.1 + 1, μ.2) := Or.inl (Nat.lt_succ_self μ.1)
    rw [hvan _ h1, map_zero, zero_add]
    simp [hdiag]

lemma step_δL_one {h c : L} {μ : ℕ × ℕ}
    (hvan : ∀ β, lexLt μ β → pderivL β h = 0) (hdiag : pderivL μ h = c) :
    (∀ β, lexLt (μ.1, μ.2 + 1) β → pderivL β (δL 1 h) = 0) ∧
    pderivL (μ.1, μ.2 + 1) (δL 1 h) = c := by
  constructor
  · intro β hβ
    rw [comm_pderivL_δL_one]
    have h1 : lexLt μ β := lexLt_trans (q := (μ.1, μ.2 + 1)) (Or.inr ⟨rfl, Nat.lt_succ_self μ.2⟩) hβ
    rw [hvan β h1, map_zero, zero_add]
    split_ifs with hpos
    · apply hvan
      rcases μ with ⟨a, b⟩; rcases β with ⟨u, v⟩
      simp only [lexLt] at hβ ⊢; omega
    · rfl
  · rw [comm_pderivL_δL_one]
    have h1 : lexLt μ (μ.1, μ.2 + 1) := Or.inr ⟨rfl, Nat.lt_succ_self μ.2⟩
    rw [hvan _ h1, map_zero, zero_add]
    simp [hdiag]

lemma iter_δL_one_tri {h c : L} {μ : ℕ × ℕ}
    (hvan : ∀ β, lexLt μ β → pderivL β h = 0) (hdiag : pderivL μ h = c) (n : ℕ) :
    (∀ β, lexLt (μ.1, μ.2 + n) β → pderivL β ((δL 1)^[n] h) = 0) ∧
    pderivL (μ.1, μ.2 + n) ((δL 1)^[n] h) = c := by
  induction n with
  | zero => exact ⟨fun β hβ => hvan β (by simpa using hβ), by simpa using hdiag⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := step_δL_one ih.1 ih.2
    exact ⟨fun β hβ => this.1 β (by simpa [Nat.add_assoc] using hβ),
      by simpa [Nat.add_assoc] using this.2⟩

lemma iter_δL_zero_tri {h c : L} {μ : ℕ × ℕ}
    (hvan : ∀ β, lexLt μ β → pderivL β h = 0) (hdiag : pderivL μ h = c) (n : ℕ) :
    (∀ β, lexLt (μ.1 + n, μ.2) β → pderivL β ((δL 0)^[n] h) = 0) ∧
    pderivL (μ.1 + n, μ.2) ((δL 0)^[n] h) = c := by
  induction n with
  | zero => exact ⟨fun β hβ => hvan β (by simpa using hβ), by simpa using hdiag⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := step_δL_zero ih.1 ih.2
    exact ⟨fun β hβ => this.1 β (by simpa [Nat.add_assoc] using hβ),
      by simpa [Nat.add_assoc] using this.2⟩

lemma iterDeriv_tri {f c : L} {γ : ℕ × ℕ}
    (hvan : ∀ β, lexLt γ β → pderivL β f = 0) (hdiag : pderivL γ f = c) (α : Fin 2 → ℕ) :
    (∀ β, lexLt (γ.1 + α 0, γ.2 + α 1) β → pderivL β (iterDeriv δ α f) = 0) ∧
    pderivL (γ.1 + α 0, γ.2 + α 1) (iterDeriv δ α f) = c := by
  rw [iterDeriv_fin2]
  have h1 := iter_δL_one_tri hvan hdiag (α 1)
  exact iter_δL_zero_tri h1.1 h1.2 (α 0)

lemma derivation_aeval_supported (D : Derivation ℚ L L) {ι' : Type*} [DecidableEq ι']
    (g : ι' → L) (S : Finset ι') {P : MvPolynomial ι' ℚ}
    (hP : P ∈ MvPolynomial.supported ℚ (S : Set ι')) :
    D (MvPolynomial.aeval g P) =
      ∑ i ∈ S, MvPolynomial.aeval g (MvPolynomial.pderiv i P) * D (g i) := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨j, hj, rfl⟩
    simp only [MvPolynomial.aeval_X]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hij), map_zero, zero_mul]
    · intro hjS; exact (hjS hj).elim
  · intro q
    simp only [MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero,
      zero_mul, Finset.sum_const_zero]
    exact D.map_algebraMap q
  · intro P₁ P₂ _ _ h₁ h₂
    simp only [map_add, h₁, h₂, add_mul, Finset.sum_add_distrib]
  · intro P₁ P₂ _ _ h₁ h₂
    simp only [map_mul, D.leibniz, smul_eq_mul, h₁, h₂, MvPolynomial.pderiv_mul, map_add,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring

lemma pderiv_ne_zero_of_mem_vars {ι' : Type*} [DecidableEq ι'] {P : MvPolynomial ι' ℚ}
    {i : ι'} (hi : i ∈ P.vars) : MvPolynomial.pderiv i P ≠ 0 := by
  obtain ⟨m, hm, hmi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
  intro h0
  let m' : ι' →₀ ℕ := m - Finsupp.single i 1
  have hcoeff := congrArg (fun Q : MvPolynomial ι' ℚ => Q.coeff m') h0
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_pderiv] at hcoeff
  have hmi_pos : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmi)
  have hadd : m' + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hmi_pos)
  rw [hadd] at hcoeff
  have hm0 : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hcoeff_eq : m' i + 1 = m i := by
    simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  have hmi0 : ((m' i : ℚ) + 1) ≠ 0 := by
    have : ((m' i + 1 : ℕ) : ℚ) ≠ 0 := by
      rw [hcoeff_eq]
      exact Nat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hmi)
    simpa [Nat.cast_add, Nat.cast_one] using this
  exact mul_ne_zero hm0 hmi0 hcoeff

lemma totalDegree_pderiv_lt {ι' : Type*} [DecidableEq ι'] {P : MvPolynomial ι' ℚ}
    {i : ι'} (hi : i ∈ P.vars) : (MvPolynomial.pderiv i P).totalDegree < P.totalDegree := by
  have hpos : 0 < P.totalDegree := by
    rw [MvPolynomial.mem_vars_iff_mem_support] at hi
    obtain ⟨m, hm, hmi⟩ := hi
    have h1 : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmi)
    have h2 : m i ≤ m.sum (fun _ k => k) :=
      Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hmi
    have h3 : m.sum (fun _ k => k) ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
    omega
  have hle : (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hsupp : m + Finsupp.single i 1 ∈ P.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      simp [h0] at hm
    have h3 : (m + Finsupp.single i 1).sum (fun _ k => k) ≤ P.totalDegree :=
      MvPolynomial.le_totalDegree hsupp
    have hsum : (m + Finsupp.single i 1).sum (fun _ k => k) = m.sum (fun _ k => k) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    omega
  omega

lemma algebraicIndependent_iterDeriv {f : L} (hf : f ∉ K) :
    AlgebraicIndependent K (fun α : Fin 2 → ℕ => iterDeriv δ α f) := by
  apply algebraicIndependent_K_of_rat
  rw [algebraicIndependent_iff]
  obtain ⟨γ, hγne, hγvan⟩ := exists_lexMax_pderivL hf
  let g : (Fin 2 → ℕ) → L := fun α => iterDeriv δ α f
  suffices h : ∀ (d : ℕ) (P : MvPolynomial (Fin 2 → ℕ) ℚ),
      P.totalDegree ≤ d → MvPolynomial.aeval g P = 0 → P = 0 by
    intro P hP
    exact h P.totalDegree P le_rfl hP
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P hPd hP0
    by_contra hPne
    by_cases hvars : P.vars = ∅
    · have hC : P = MvPolynomial.C (P.coeff 0) :=
        MvPolynomial.vars_eq_empty_iff_eq_C.mp hvars
      have hc0 : P.coeff 0 ≠ 0 := fun h0 => hPne (by rw [hC, h0, map_zero])
      rw [hC, MvPolynomial.aeval_C] at hP0
      exact hc0 ((algebraMap ℚ L).injective (hP0.trans (map_zero _).symm))
    · have hne : P.vars.Nonempty := Finset.nonempty_iff_ne_empty.mpr hvars
      let pair : (Fin 2 → ℕ) → ℕ × ℕ := fun α => (α 0, α 1)
      have hpair_inj : Function.Injective pair := by
        intro α β h
        ext i; fin_cases i
        · exact (Prod.mk.inj h).1
        · exact (Prod.mk.inj h).2
      obtain ⟨m, hmImg, hmax⟩ := exists_lexMax (P.vars.image pair) (hne.image pair)
      obtain ⟨α₀, hα₀, hα₀m⟩ := Finset.mem_image.mp hmImg
      let β₀ : ℕ × ℕ := (γ.1 + α₀ 0, γ.2 + α₀ 1)
      have hderiv := derivation_aeval_supported (pderivL β₀) g P.vars P.mem_supported_vars
      rw [hP0, map_zero] at hderiv
      have hsum : ∑ i ∈ P.vars, MvPolynomial.aeval g (MvPolynomial.pderiv i P) * pderivL β₀ (g i) =
          MvPolynomial.aeval g (MvPolynomial.pderiv α₀ P) * pderivL γ f := by
        rw [Finset.sum_eq_single α₀]
        · rw [(iterDeriv_tri hγvan rfl α₀).2]
        · intro α hα hαne
          have hlt_pair : lexLt (pair α) (pair α₀) := by
            rw [hα₀m]
            exact hmax (pair α) (Finset.mem_image_of_mem pair hα)
              (fun heq => hαne (hpair_inj (heq.trans hα₀m.symm)))
          have hlt_shift : lexLt (γ.1 + α 0, γ.2 + α 1) β₀ := by
            rcases hlt_pair with h1 | ⟨h1, h2⟩
            · exact Or.inl (by dsimp [pair, β₀] at h1 ⊢; omega)
            · exact Or.inr ⟨by dsimp [pair, β₀] at h1 ⊢; omega, by dsimp [pair, β₀] at h2 ⊢; omega⟩
          rw [(iterDeriv_tri hγvan rfl α).1 β₀ hlt_shift, mul_zero]
        · intro hnot; exact (hnot hα₀).elim
      rw [hsum] at hderiv
      have hpd_zero : MvPolynomial.aeval g (MvPolynomial.pderiv α₀ P) = 0 :=
        (mul_eq_zero.mp hderiv.symm).resolve_right hγne
      have hlt_deg : (MvPolynomial.pderiv α₀ P).totalDegree < d :=
        lt_of_lt_of_le (totalDegree_pderiv_lt hα₀) hPd
      have hpd_eq0 : MvPolynomial.pderiv α₀ P = 0 :=
        ih _ hlt_deg _ le_rfl hpd_zero
      exact pderiv_ne_zero_of_mem_vars hα₀ hpd_eq0

/-! ### Section 7: Disproving `OMA.S_mo_29771.main` -/

lemma trdeg_bot_eq_zero : Algebra.trdeg K ↥(⊥ : IntermediateField K L) = 0 := by
  have heq : Algebra.trdeg K ↥(⊥ : IntermediateField K L) = Algebra.trdeg K K :=
    (IntermediateField.botEquiv K L).trdeg_eq
  rw [heq]
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (∅ : Set K)) K := by
    constructor
    intro c
    exact isAlgebraic_algebraMap (R := Algebra.adjoin K (∅ : Set K)) (A := K)
      ⟨c, Subalgebra.algebraMap_mem _ c⟩
  have hle : Algebra.trdeg K K ≤ #(∅ : Set K) := Algebra.IsAlgebraic.trdeg_le_cardinalMk K ∅
  simpa using hle

lemma iterDeriv_mem_K {x : L} (hx : x ∈ K) (α : Fin 2 → ℕ) : iterDeriv δ α x ∈ K := by
  rw [iterDeriv_fin2]
  have hiter : ∀ (i : Fin 2) (n : ℕ) {y : L}, y ∈ K → (δL i)^[n] y ∈ K := by
    intro i n
    induction n with
    | zero => intro y hy; exact hy
    | succ n ih =>
      intro y hy
      rw [Function.iterate_succ_apply']
      exact δ_mem_K i (ih hy)
  exact hiter 0 (α 0) (hiter 1 (α 1) hx)

lemma not_degree_one_of_quad_lower_bound {ω' : Polynomial ℚ} {T : ℕ}
    (hdeg : ω'.degree = (1 : WithBot ℕ))
    (hbound : ∀ t : ℕ, T ≤ t → (((t + 1) * (t + 2) / 2 : ℕ) : ℚ) ≤ ω'.eval (t : ℚ)) : False := by
  have hnat : ω'.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have heval : ∀ x : ℚ, ω'.eval x = ω'.coeff 0 + ω'.coeff 1 * x := by
    intro x
    have hrep : ω' = Polynomial.C (ω'.coeff 0) + Polynomial.C (ω'.coeff 1) * Polynomial.X := by
      ext n
      match n with
      | 0 => simp
      | 1 => simp
      | n + 2 =>
        have hgt : ω'.natDegree < n + 2 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    conv_lhs => rw [hrep]
    simp
  let M : ℕ := Nat.ceil (|ω'.coeff 0| + 2 * |ω'.coeff 1|)
  let t : ℕ := max T (M + 4)
  have htT : T ≤ t := le_max_left _ _
  have htM : (M : ℚ) + 4 ≤ (t : ℚ) := by exact_mod_cast le_max_right T (M + 4)
  have hM : |ω'.coeff 0| + 2 * |ω'.coeff 1| ≤ (M : ℚ) := Nat.le_ceil _
  have hb := hbound t htT
  rw [heval (t : ℚ)] at hb
  have heven : 2 ∣ (t + 1) * (t + 2) := (Nat.even_mul_succ_self (t + 1)).two_dvd
  obtain ⟨m, hm⟩ := heven
  have hdiv : (t + 1) * (t + 2) / 2 = m := by omega
  rw [hdiv] at hb
  have hmQ : ((t : ℚ) + 1) * ((t : ℚ) + 2) = 2 * (m : ℚ) := by exact_mod_cast hm
  have hc0 : ω'.coeff 0 ≤ |ω'.coeff 0| := le_abs_self _
  have hc1 : ω'.coeff 1 ≤ |ω'.coeff 1| := le_abs_self _
  have ht0 : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
  nlinarith [abs_nonneg (ω'.coeff 0), abs_nonneg (ω'.coeff 1)]

end OMA.P29771

open OMA.P29771 OMA.S_mo_29771 in
open scoped Cardinal in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_29771.main) := by
  intro hmain
  obtain ⟨s, ν, ω', hKol, hdeg⟩ :=
    hmain L 2 δ δ_comm K (fun i x hx => δ_mem_K i hx) 1 η adjoin_allDerivs_η_eq_top
      ωη 2 isKolchinPoly_η degree_ωη (by omega) 1 (by omega)
  obtain ⟨T, hT⟩ := hKol
  by_cases hallK : ∀ a : Fin s, ν a ∈ K
  · have hzero : ∀ t : ℕ, T ≤ t → ω'.eval (t : ℚ) = 0 := by
      intro t ht
      obtain ⟨d, hd_tr, hd_ev⟩ := hT t ht
      have hsub : derivsUpTo δ ν t ⊆ (K : Set L) := by
        rintro _ ⟨a, α, -, rfl⟩
        exact iterDeriv_mem_K (hallK a) α
      have hbot : IntermediateField.adjoin K (derivsUpTo δ ν t) = ⊥ := by
        rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
        intro y hy
        exact IntermediateField.algebraMap_mem (⊥ : IntermediateField K L) (⟨y, hsub hy⟩ : K)
      rw [hbot, trdeg_bot_eq_zero] at hd_tr
      have hd0 : d = 0 := by exact_mod_cast hd_tr.symm
      rw [hd_ev, hd0, Nat.cast_zero]
    have hnat : ω'.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
    have hne : ω' ≠ 0 := fun h0 => by simp [h0] at hdeg
    have hroots : ∀ n : ℕ, n ∈ Finset.Ico T (T + 2) → (n : ℚ) ∈ ω'.roots := by
      intro n hn
      rw [Polynomial.mem_roots hne]
      exact hzero n (Finset.mem_Ico.mp hn).1
    have hcard_le : (Finset.Ico T (T + 2)).card ≤ ω'.roots.card := by
      have hinj : Set.InjOn (fun n : ℕ => (n : ℚ)) (Finset.Ico T (T + 2) : Set ℕ) :=
        fun _ _ _ _ h => Nat.cast_injective h
      calc (Finset.Ico T (T + 2)).card
          = ((Finset.Ico T (T + 2)).image (fun n : ℕ => (n : ℚ))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ω'.roots.toFinset.card := Finset.card_le_card (by
            intro x hx
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
            exact Multiset.mem_toFinset.mpr (hroots n hn))
        _ ≤ ω'.roots.card := Multiset.toFinset_card_le _
    have hcard_roots : ω'.roots.card ≤ ω'.natDegree := Polynomial.card_roots' ω'
    simp only [Nat.card_Ico, add_tsub_cancel_left] at hcard_le
    omega
  · push Not at hallK
    obtain ⟨a₀, ha₀⟩ := hallK
    have hind := algebraicIndependent_iterDeriv ha₀
    apply not_degree_one_of_quad_lower_bound hdeg
    intro t ht
    obtain ⟨d, hd_tr, hd_ev⟩ := hT t ht
    let E := IntermediateField.adjoin K (derivsUpTo δ ν t)
    let x : triFinset t → E := fun p =>
      ⟨iterDeriv δ ![p.1.1, p.1.2] (ν a₀),
       IntermediateField.subset_adjoin K _ ⟨a₀, ![p.1.1, p.1.2], by
         have hp := (Finset.mem_filter.mp p.2).2
         simpa [Fin.sum_univ_two] using hp, rfl⟩⟩
    have hind_x : AlgebraicIndependent K x := by
      let embIdx : triFinset t → (Fin 2 → ℕ) := fun p => ![p.1.1, p.1.2]
      have hemb_inj : Function.Injective embIdx := by
        intro p q h
        apply Subtype.ext
        ext
        · exact congrFun h 0
        · exact congrFun h 1
      have hcomp : AlgebraicIndependent K (fun p : triFinset t => iterDeriv δ (embIdx p) (ν a₀)) :=
        hind.comp embIdx hemb_inj
      exact AlgebraicIndependent.of_comp E.val hcomp
    have hle : #(triFinset t) ≤ Algebra.trdeg K E := hind_x.cardinalMk_le_trdeg
    rw [Cardinal.mk_fintype, Fintype.card_coe, card_triFinset, hd_tr] at hle
    have hnat_le : (t + 1) * (t + 2) / 2 ≤ d := by exact_mod_cast hle
    rw [hd_ev]
    exact_mod_cast hnat_le
