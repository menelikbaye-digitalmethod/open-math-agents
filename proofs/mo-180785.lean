import OMAStatements.S_mo_180785

noncomputable section

namespace MO180785

open scoped PowerSeries LaurentSeries IntermediateField.algebraAdjoinAdjoin
open Cardinal TensorProduct CategoryTheory Abelian

abbrev PS := PowerSeries ℚ
abbrev L := LaurentSeries ℚ

abbrev T_PS : PS := PowerSeries.X
abbrev T_L : L := algebraMap PS L T_PS

lemma T_L_ne_zero : T_L ≠ 0 := by
  intro h
  have hinj : Function.Injective (algebraMap PS L) :=
    FaithfulSMul.algebraMap_injective PS L
  exact PowerSeries.X_ne_zero (hinj (by simp only [T_L, T_PS] at h; exact h.trans (map_zero _).symm))

def K₀ : IntermediateField ℚ L := IntermediateField.adjoin ℚ {T_L}

lemma cardinal_K₀_le : #K₀ ≤ ℵ₀ := by
  have h := IntermediateField.lift_cardinalMk_adjoin_le ℚ ({T_L} : Set L)
  simp only [lift_id, mk_fintype] at h
  have hQ : #ℚ ≤ ℵ₀ := mk_le_aleph0
  exact h.trans (sup_le (sup_le hQ (by simp)) le_rfl)

lemma aleph0_lt_cardinal_L : ℵ₀ < #L := by
  have h1 : ℵ₀ < #(ℕ → Bool) := by
    have := Cardinal.cantor ℵ₀
    simpa [Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat] using this
  let f : (ℕ → Bool) → PS := fun s => PowerSeries.mk fun n => if s n then 1 else 0
  have hf : Function.Injective f := by
    intro s t hst
    ext n
    have hcoeff := congrArg (PowerSeries.coeff n) hst
    simp only [f, PowerSeries.coeff_mk] at hcoeff
    cases hs : s n <;> cases ht : t n <;> simp_all
  have hinjL : Function.Injective (fun s => algebraMap PS L (f s)) :=
    (FaithfulSMul.algebraMap_injective PS L).comp hf
  exact h1.trans_le (Cardinal.mk_le_of_injective hinjL)

lemma exists_transcendenceBasis_two :
    ∃ (B_tr : Set L) (g₁ g₂ : B_tr),
      g₁ ≠ g₂ ∧ IsTranscendenceBasis K₀ ((↑) : B_tr → L) := by
  obtain ⟨B_tr, hB⟩ := exists_isTranscendenceBasis K₀ L
  have : Nonempty B_tr := by
    rw [hB.nonempty_iff_transcendental, Algebra.transcendental_iff_not_isAlgebraic]
    intro halg
    have : Module.IsTorsionFree K₀ L := DivisionSemiring.to_moduleIsTorsionFree
    have hcard : #L ≤ max #K₀ ℵ₀ := Algebra.IsAlgebraic.cardinalMk_le_max K₀ L
    have hle : #L ≤ ℵ₀ := hcard.trans (max_le cardinal_K₀_le le_rfl)
    exact aleph0_lt_cardinal_L.not_ge hle
  have hcardB : #L = #K₀ ⊔ #B_tr ⊔ ℵ₀ := by
    simpa using hB.lift_cardinalMk_eq_max_lift
  have hinfB : ℵ₀ < #B_tr := by
    by_contra hle
    have hle' : #B_tr ≤ ℵ₀ := not_lt.mp hle
    have hLle : #L ≤ ℵ₀ := by
      rw [hcardB]
      exact sup_le (sup_le cardinal_K₀_le hle') le_rfl
    exact aleph0_lt_cardinal_L.not_ge hLle
  have : Infinite B_tr := Cardinal.infinite_iff.mpr hinfB.le
  obtain ⟨g₁⟩ := ‹Nonempty B_tr›
  obtain ⟨g₂, hg₂⟩ := Infinite.exists_notMem_finset ({g₁} : Finset B_tr)
  refine ⟨B_tr, g₁, g₂, ?_, hB⟩
  intro h
  exact hg₂ (Finset.mem_singleton.mpr h.symm)

def trBasis : Set L := (exists_transcendenceBasis_two).choose
def g₁_elem : trBasis := (exists_transcendenceBasis_two).choose_spec.choose
def g₂_elem : trBasis := (exists_transcendenceBasis_two).choose_spec.choose_spec.choose

lemma g₁_ne_g₂ : g₁_elem ≠ g₂_elem :=
  (exists_transcendenceBasis_two).choose_spec.choose_spec.choose_spec.1

lemma hTrBasis : IsTranscendenceBasis K₀ ((↑) : trBasis → L) :=
  (exists_transcendenceBasis_two).choose_spec.choose_spec.choose_spec.2

def derivOfBasis (b : trBasis) : Derivation K₀ L L :=
  let A₀ := Algebra.adjoin K₀ (Set.range ((↑) : trBasis → L))
  let E := IntermediateField.adjoin K₀ (Set.range ((↑) : trBasis → L))
  have : IsFractionRing A₀ E := inferInstance
  have : Algebra.FormallyEtale A₀ E :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A₀)
  have : Algebra.IsAlgebraic E L := hTrBasis.isAlgebraic_field
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have : Algebra.IsSeparable E L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale E L := Algebra.FormallyEtale.of_isSeparable E L
  have : Algebra.FormallyEtale A₀ L := Algebra.FormallyEtale.comp A₀ E L
  let eAlg : MvPolynomial trBasis K₀ ≃ₐ[K₀] A₀ := hTrBasis.1.aevalEquiv
  let dMv : Derivation K₀ (MvPolynomial trBasis K₀) (MvPolynomial trBasis K₀) :=
    MvPolynomial.pderiv b
  let incl : A₀ →ₐ[K₀] L := IsScalarTower.toAlgHom K₀ A₀ L
  let dA₀ : Derivation K₀ A₀ L :=
    { toLinearMap := incl.toLinearMap.comp
        (eAlg.toLinearMap.comp (dMv.toLinearMap.comp eAlg.symm.toLinearMap))
      map_one_eq_zero' := by simp
      leibniz' x y := by
        change incl (eAlg (dMv (eAlg.symm (x * y)))) =
          x • incl (eAlg (dMv (eAlg.symm y))) + y • incl (eAlg (dMv (eAlg.symm x)))
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          map_add, map_mul, map_mul]
        simp only [AlgEquiv.apply_symm_apply, Algebra.smul_def, incl, IsScalarTower.coe_toAlgHom'] }
  let fKaehler : Ω[A₀⁄K₀] →ₗ[A₀] L := dA₀.liftKaehlerDifferential
  let fL : L ⊗[A₀] Ω[A₀⁄K₀] →ₗ[L] L := fKaehler.liftBaseChange L
  let fΩ : Ω[L⁄K₀] →ₗ[L] L :=
    fL.comp (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K₀ A₀ L).symm.toLinearMap
  KaehlerDifferential.linearMapEquivDerivation K₀ L fΩ

open Classical in
lemma derivOfBasis_apply_basis (b₁ b₂ : trBasis) :
    derivOfBasis b₁ (b₂ : L) = if b₁ = b₂ then 1 else 0 := by
  dsimp [derivOfBasis]
  rw [KaehlerDifferential.linearMapEquivDerivation_apply_apply]
  have hb₂ : (b₂ : L) ∈ Algebra.adjoin K₀ (Set.range ((↑) : trBasis → L)) :=
    Algebra.subset_adjoin ⟨b₂, rfl⟩
  have hval : (b₂ : L) = algebraMap (Algebra.adjoin K₀ (Set.range ((↑) : trBasis → L))) L
      ⟨b₂, hb₂⟩ := rfl
  rw [hval]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
  have hsymm : hTrBasis.1.aevalEquiv.symm ⟨(b₂ : L), hb₂⟩ = MvPolynomial.X b₂ := by
    apply hTrBasis.1.aevalEquiv.injective
    rw [AlgEquiv.apply_symm_apply]
    ext
    simp [AlgebraicIndependent.aevalEquiv]
  change (IsScalarTower.toAlgHom K₀ _ L)
    (hTrBasis.1.aevalEquiv (MvPolynomial.pderiv b₁ (hTrBasis.1.aevalEquiv.symm ⟨(b₂ : L), hb₂⟩))) = _
  rw [hsymm, MvPolynomial.pderiv_X]
  by_cases h : b₁ = b₂
  · subst h; simp
  · simp [h]

lemma exists_T_pow_mul_mem_PS (z : L) :
    ∃ (k : ℕ) (f : PS), PowerSeries.constantCoeff f = 0 ∧
      algebraMap PS L f = T_L ^ k * z := by
  obtain ⟨⟨n_ps, ⟨m, hm⟩⟩, hspec⟩ :=
    IsLocalization.surj (Submonoid.powers T_PS) z
  rcases hm with ⟨k, rfl⟩
  refine ⟨k + 1, T_PS * n_ps, ?_, ?_⟩
  · simp [T_PS, PowerSeries.constantCoeff_X]
  · simp only [T_L, map_mul, pow_succ', mul_assoc]
    congr 1
    rw [← map_pow]
    dsimp at hspec
    rw [LaurentSeries.coe_algebraMap, ← hspec, mul_comm]

def k₁ : ℕ := (exists_T_pow_mul_mem_PS (g₁_elem : L)).choose
def f₁ : PS := (exists_T_pow_mul_mem_PS (g₁_elem : L)).choose_spec.choose

lemma f₁_const : PowerSeries.constantCoeff f₁ = 0 :=
  (exists_T_pow_mul_mem_PS (g₁_elem : L)).choose_spec.choose_spec.1

lemma f₁_eq : algebraMap PS L f₁ = T_L ^ k₁ * (g₁_elem : L) :=
  (exists_T_pow_mul_mem_PS (g₁_elem : L)).choose_spec.choose_spec.2

def k₂ : ℕ := (exists_T_pow_mul_mem_PS (g₂_elem : L)).choose
def f₂ : PS := (exists_T_pow_mul_mem_PS (g₂_elem : L)).choose_spec.choose

lemma f₂_const : PowerSeries.constantCoeff f₂ = 0 :=
  (exists_T_pow_mul_mem_PS (g₂_elem : L)).choose_spec.choose_spec.1

lemma f₂_eq : algebraMap PS L f₂ = T_L ^ k₂ * (g₂_elem : L) :=
  (exists_T_pow_mul_mem_PS (g₂_elem : L)).choose_spec.choose_spec.2

def D₁ : Derivation K₀ L L := (T_L⁻¹ ^ k₁) • derivOfBasis g₁_elem
def D₂ : Derivation K₀ L L := (T_L⁻¹ ^ k₂) • derivOfBasis g₂_elem

lemma D₁_T_L : D₁ T_L = 0 := by
  have hmem : T_L ∈ K₀ := IntermediateField.subset_adjoin ℚ {T_L} rfl
  change D₁ (algebraMap K₀ L ⟨T_L, hmem⟩) = 0
  exact D₁.map_algebraMap ⟨T_L, hmem⟩

lemma D₂_T_L : D₂ T_L = 0 := by
  have hmem : T_L ∈ K₀ := IntermediateField.subset_adjoin ℚ {T_L} rfl
  change D₂ (algebraMap K₀ L ⟨T_L, hmem⟩) = 0
  exact D₂.map_algebraMap ⟨T_L, hmem⟩

lemma derivOfBasis_T_L_pow_mul (b : trBasis) (k : ℕ) (z : L) :
    derivOfBasis b (T_L ^ k * z) = T_L ^ k * derivOfBasis b z := by
  have hpow : T_L ^ k ∈ K₀ := pow_mem (IntermediateField.subset_adjoin ℚ {T_L} rfl) k
  have hzero : derivOfBasis b (algebraMap K₀ L ⟨T_L ^ k, hpow⟩) = 0 :=
    (derivOfBasis b).map_algebraMap ⟨T_L ^ k, hpow⟩
  have heq : T_L ^ k = algebraMap K₀ L ⟨T_L ^ k, hpow⟩ := rfl
  rw [heq, (derivOfBasis b).leibniz, hzero, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

lemma D₁_f₁ : D₁ (algebraMap PS L f₁) = 1 := by
  rw [f₁_eq, D₁]
  change (T_L⁻¹ ^ k₁) * derivOfBasis g₁_elem (T_L ^ k₁ * (g₁_elem : L)) = 1
  rw [derivOfBasis_T_L_pow_mul, derivOfBasis_apply_basis, if_pos rfl, mul_one,
    ← mul_pow, inv_mul_cancel₀ T_L_ne_zero, one_pow]

lemma D₁_f₂ : D₁ (algebraMap PS L f₂) = 0 := by
  rw [f₂_eq, D₁]
  change (T_L⁻¹ ^ k₁) * derivOfBasis g₁_elem (T_L ^ k₂ * (g₂_elem : L)) = 0
  rw [derivOfBasis_T_L_pow_mul, derivOfBasis_apply_basis, if_neg g₁_ne_g₂, mul_zero, mul_zero]

lemma D₂_f₁ : D₂ (algebraMap PS L f₁) = 0 := by
  rw [f₁_eq, D₂]
  change (T_L⁻¹ ^ k₂) * derivOfBasis g₂_elem (T_L ^ k₁ * (g₁_elem : L)) = 0
  rw [derivOfBasis_T_L_pow_mul, derivOfBasis_apply_basis, if_neg g₁_ne_g₂.symm, mul_zero, mul_zero]

lemma D₂_f₂ : D₂ (algebraMap PS L f₂) = 1 := by
  rw [f₂_eq, D₂]
  change (T_L⁻¹ ^ k₂) * derivOfBasis g₂_elem (T_L ^ k₂ * (g₂_elem : L)) = 1
  rw [derivOfBasis_T_L_pow_mul, derivOfBasis_apply_basis, if_pos rfl, mul_one,
    ← mul_pow, inv_mul_cancel₀ T_L_ne_zero, one_pow]

/-! ### Step 3: Ferrand-Raynaud subring `R` and its properties -/

def inPS (z : L) : Prop := z ∈ Set.range (algebraMap PS L)

lemma inPS_zero : inPS 0 := ⟨0, map_zero _⟩
lemma inPS_one : inPS 1 := ⟨1, map_one _⟩
lemma inPS_add {x y : L} (hx : inPS x) (hy : inPS y) : inPS (x + y) := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩; exact ⟨a + b, map_add (algebraMap PS L) a b⟩
lemma inPS_neg {x : L} (hx : inPS x) : inPS (-x) := by
  rcases hx with ⟨a, rfl⟩; exact ⟨-a, map_neg (algebraMap PS L) a⟩
lemma inPS_mul {x y : L} (hx : inPS x) (hy : inPS y) : inPS (x * y) := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩; exact ⟨a * b, map_mul (algebraMap PS L) a b⟩

def toPS (z : L) (hz : inPS z) : PS := hz.choose

@[simp]
lemma algebraMap_toPS {z : L} (hz : inPS z) : algebraMap PS L (toPS z hz) = z :=
  hz.choose_spec

lemma toPS_algebraMap (p : PS) (hp : inPS (algebraMap PS L p)) : toPS (algebraMap PS L p) hp = p :=
  FaithfulSMul.algebraMap_injective PS L (algebraMap_toPS hp)

lemma D₁_C (c : ℚ) : D₁ (algebraMap PS L (PowerSeries.C c)) = 0 := by
  have hmem : algebraMap PS L (PowerSeries.C c) ∈ K₀ := by
    change HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C c) ∈ K₀
    rw [HahnSeries.ofPowerSeries_C]
    exact (algebraMap ℚ K₀ c).2
  change D₁ (algebraMap K₀ L ⟨algebraMap PS L (PowerSeries.C c), hmem⟩) = 0
  exact D₁.map_algebraMap _

lemma D₂_C (c : ℚ) : D₂ (algebraMap PS L (PowerSeries.C c)) = 0 := by
  have hmem : algebraMap PS L (PowerSeries.C c) ∈ K₀ := by
    change HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C c) ∈ K₀
    rw [HahnSeries.ofPowerSeries_C]
    exact (algebraMap ℚ K₀ c).2
  change D₂ (algebraMap K₀ L ⟨algebraMap PS L (PowerSeries.C c), hmem⟩) = 0
  exact D₂.map_algebraMap _

def R : Subring PS where
  carrier := {g : PS | inPS (D₁ (algebraMap PS L g)) ∧ inPS (D₂ (algebraMap PS L g))}
  zero_mem' := by simp [inPS_zero]
  one_mem' := by simp [inPS_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add]
    exact ⟨inPS_add ha.1 hb.1, inPS_add ha.2 hb.2⟩
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, map_neg]
    exact ⟨inPS_neg ha.1, inPS_neg ha.2⟩
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul, Derivation.leibniz, smul_eq_mul]
    exact ⟨inPS_add (inPS_mul ⟨a, rfl⟩ hb.1) (inPS_mul ⟨b, rfl⟩ ha.1),
      inPS_add (inPS_mul ⟨a, rfl⟩ hb.2) (inPS_mul ⟨b, rfl⟩ ha.2)⟩

def qToR : ℚ →+* R where
  toFun c := ⟨PowerSeries.C c,
    ⟨by rw [D₁_C]; exact inPS_zero, by rw [D₂_C]; exact inPS_zero⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

instance : Algebra ℚ R := qToR.toAlgebra

lemma algebraMap_Q_R_val (c : ℚ) : ((algebraMap ℚ R c : R) : PS) = PowerSeries.C c := rfl

def T_R : R := ⟨T_PS, ⟨by rw [D₁_T_L]; exact inPS_zero, by rw [D₂_T_L]; exact inPS_zero⟩⟩
def f₁_R : R := ⟨f₁, ⟨by rw [D₁_f₁]; exact inPS_one, by rw [D₂_f₁]; exact inPS_zero⟩⟩
def f₂_R : R := ⟨f₂, ⟨by rw [D₁_f₂]; exact inPS_zero, by rw [D₂_f₂]; exact inPS_one⟩⟩

lemma T_R_ne_zero : T_R ≠ 0 := by
  intro h
  exact PowerSeries.X_ne_zero (congrArg Subtype.val h)

lemma D_inv_of_unit (D : Derivation K₀ L L) (u : PSˣ) :
    D (algebraMap PS L (↑u⁻¹ : PS)) =
      -(algebraMap PS L (↑u⁻¹ : PS)) ^ 2 * D (algebraMap PS L (u : PS)) := by
  have hmul : (u : PS) * (↑u⁻¹ : PS) = 1 := u.mul_inv
  have hD : D (algebraMap PS L ((u : PS) * (↑u⁻¹ : PS))) = 0 := by
    rw [hmul, map_one, D.map_one_eq_zero]
  rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
  have h1 : algebraMap PS L (u : PS) * D (algebraMap PS L (↑u⁻¹ : PS)) =
      -(algebraMap PS L (↑u⁻¹ : PS) * D (algebraMap PS L (u : PS))) :=
    eq_neg_of_add_eq_zero_left hD
  have hinv : algebraMap PS L (↑u⁻¹ : PS) * algebraMap PS L (u : PS) = 1 := by
    rw [← map_mul, u.inv_mul, map_one]
  calc
    D (algebraMap PS L (↑u⁻¹ : PS))
      = (algebraMap PS L (↑u⁻¹ : PS) * algebraMap PS L (u : PS)) *
          D (algebraMap PS L (↑u⁻¹ : PS)) := by rw [hinv, one_mul]
    _ = algebraMap PS L (↑u⁻¹ : PS) *
          (algebraMap PS L (u : PS) * D (algebraMap PS L (↑u⁻¹ : PS))) := by ring
    _ = algebraMap PS L (↑u⁻¹ : PS) *
          (-(algebraMap PS L (↑u⁻¹ : PS) * D (algebraMap PS L (u : PS)))) := by rw [h1]
    _ = -(algebraMap PS L (↑u⁻¹ : PS)) ^ 2 * D (algebraMap PS L (u : PS)) := by ring

lemma isUnit_R_iff (g : R) : IsUnit g ↔ PowerSeries.constantCoeff g.1 ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have hu : IsUnit (u.1 : PS) :=
      ⟨⟨u.1.1, u⁻¹.1.1, congrArg Subtype.val u.mul_inv, congrArg Subtype.val u.inv_mul⟩, rfl⟩
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero] at hu
    exact hu h0
  · intro h0
    have hu : IsUnit g.1 := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0)
    obtain ⟨u, hu_eq⟩ := hu
    have hmem : (↑u⁻¹ : PS) ∈ R := by
      have hsq : inPS ((algebraMap PS L (↑u⁻¹ : PS)) ^ 2) := ⟨↑u⁻¹ * ↑u⁻¹, by rw [map_mul, sq]⟩
      have h1 : inPS (D₁ (algebraMap PS L (↑u⁻¹ : PS))) := by
        rw [D_inv_of_unit]
        exact inPS_mul (inPS_neg hsq) (by simpa [hu_eq] using g.2.1)
      have h2 : inPS (D₂ (algebraMap PS L (↑u⁻¹ : PS))) := by
        rw [D_inv_of_unit]
        exact inPS_mul (inPS_neg hsq) (by simpa [hu_eq] using g.2.2)
      exact ⟨h1, h2⟩
    refine ⟨⟨g, ⟨↑u⁻¹, hmem⟩, ?_, ?_⟩, rfl⟩
    · exact Subtype.ext (by change g.1 * ↑u⁻¹ = 1; rw [← hu_eq, u.mul_inv])
    · exact Subtype.ext (by change ↑u⁻¹ * g.1 = 1; rw [← hu_eq, u.inv_mul])

instance : IsLocalRing R :=
  IsLocalRing.of_nonunits_add fun {a b} ha hb => by
    rw [mem_nonunits_iff, isUnit_R_iff, not_not] at ha hb ⊢
    simp [ha, hb]

lemma mem_maximalIdeal_R_iff (g : R) :
    g ∈ IsLocalRing.maximalIdeal R ↔ PowerSeries.constantCoeff g.1 = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_R_iff, not_not]

abbrev C₀ := TrivSqZeroExt PS (Fin 2 → PS)

def T_C₀ : C₀ := TrivSqZeroExt.inl T_PS

def ι₀ : R →ₐ[ℚ] C₀ where
  toFun g := TrivSqZeroExt.inl g.1 +
    TrivSqZeroExt.inr (fun i : Fin 2 =>
      if i.1 = 0 then toPS (D₁ (algebraMap PS L g.1)) g.2.1
      else toPS (D₂ (algebraMap PS L g.1)) g.2.2)
  map_one' := by
    apply TrivSqZeroExt.ext
    · simp
    · funext i; fin_cases i <;>
      · apply FaithfulSMul.algebraMap_injective PS L; simp [algebraMap_toPS]
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · simp
    · funext i
      fin_cases i
      · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          zero_add, add_zero, TrivSqZeroExt.snd_mul, Pi.smul_apply, op_smul_eq_smul,
          Pi.add_apply, Pi.zero_apply, ↓reduceIte]
        apply FaithfulSMul.algebraMap_injective PS L
        simp only [map_add, map_mul, algebraMap_toPS, Subring.coe_mul, Derivation.leibniz,
          smul_eq_mul]
      · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          zero_add, add_zero, TrivSqZeroExt.snd_mul, Pi.smul_apply, op_smul_eq_smul,
          Pi.add_apply, Pi.zero_apply, Nat.one_ne_zero, ↓reduceIte]
        apply FaithfulSMul.algebraMap_injective PS L
        simp only [map_add, map_mul, algebraMap_toPS, Subring.coe_mul, Derivation.leibniz,
          smul_eq_mul]
  map_zero' := by
    apply TrivSqZeroExt.ext
    · simp
    · funext i; fin_cases i <;>
      · apply FaithfulSMul.algebraMap_injective PS L; simp [algebraMap_toPS]
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · simp
    · funext i
      fin_cases i
      · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          zero_add, Pi.add_apply, Pi.zero_apply, ↓reduceIte]
        apply FaithfulSMul.algebraMap_injective PS L
        simp only [map_add, algebraMap_toPS, Subring.coe_add]
      · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          zero_add, Pi.add_apply, Pi.zero_apply, Nat.one_ne_zero, ↓reduceIte]
        apply FaithfulSMul.algebraMap_injective PS L
        simp only [map_add, algebraMap_toPS, Subring.coe_add]
  commutes' c := by
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      change ((algebraMap ℚ R c : R) : PS) = (algebraMap ℚ C₀ c).fst
      rw [algebraMap_Q_R_val, Algebra.algebraMap_eq_smul_one, TrivSqZeroExt.fst_smul,
        TrivSqZeroExt.fst_one, Algebra.smul_def, mul_one, PowerSeries.algebraMap_eq]
    · funext i
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        Algebra.algebraMap_eq_smul_one, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_one, smul_zero,
        Pi.zero_apply]
      fin_cases i
      · simp only [↓reduceIte]
        apply FaithfulSMul.algebraMap_injective PS L
        rw [algebraMap_toPS, map_zero, algebraMap_Q_R_val]
        exact D₁_C c
      · simp only [Nat.one_ne_zero, ↓reduceIte]
        apply FaithfulSMul.algebraMap_injective PS L
        rw [algebraMap_toPS, map_zero, algebraMap_Q_R_val]
        exact D₂_C c

lemma ι₀_T_R : ι₀ T_R = T_C₀ := by
  apply TrivSqZeroExt.ext
  · simp [ι₀, T_R, T_C₀]
  · funext i
    simp only [ι₀, T_R, T_C₀, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, Pi.zero_apply]
    fin_cases i
    · simp only [↓reduceIte]
      apply FaithfulSMul.algebraMap_injective PS L
      rw [algebraMap_toPS, map_zero]; exact D₁_T_L
    · simp only [Nat.one_ne_zero, ↓reduceIte]
      apply FaithfulSMul.algebraMap_injective PS L
      rw [algebraMap_toPS, map_zero]; exact D₂_T_L

lemma ι₀_f₁_R : ι₀ f₁_R = TrivSqZeroExt.inl f₁ + TrivSqZeroExt.inr ![1, 0] := by
  apply TrivSqZeroExt.ext
  · simp [ι₀, f₁_R]
  · funext i
    simp only [ι₀, f₁_R, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    fin_cases i
    · dsimp; apply FaithfulSMul.algebraMap_injective PS L; rw [algebraMap_toPS, map_one]; exact D₁_f₁
    · dsimp; apply FaithfulSMul.algebraMap_injective PS L; rw [algebraMap_toPS, map_zero]; exact D₂_f₁

lemma ι₀_f₂_R : ι₀ f₂_R = TrivSqZeroExt.inl f₂ + TrivSqZeroExt.inr ![0, 1] := by
  apply TrivSqZeroExt.ext
  · simp [ι₀, f₂_R]
  · funext i
    simp only [ι₀, f₂_R, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    fin_cases i
    · dsimp; apply FaithfulSMul.algebraMap_injective PS L; rw [algebraMap_toPS, map_zero]; exact D₁_f₂
    · dsimp; apply FaithfulSMul.algebraMap_injective PS L; rw [algebraMap_toPS, map_one]; exact D₂_f₂

lemma mem_span_T_C₀_pow (m : ℕ) (z : C₀) :
    z ∈ Ideal.span {T_C₀} ^ m ↔
      T_PS ^ m ∣ z.fst ∧ ∀ i, T_PS ^ m ∣ z.snd i := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hpow : T_C₀ ^ m = TrivSqZeroExt.inl (T_PS ^ m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, T_C₀, pow_succ, TrivSqZeroExt.inl_mul]
  rw [hpow]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨⟨w.fst, by simp⟩, fun i => ⟨w.snd i, by simp [TrivSqZeroExt.snd_mul]⟩⟩
  · rintro ⟨⟨a, ha⟩, hb⟩
    choose b hb_eq using hb
    refine ⟨TrivSqZeroExt.inl a + TrivSqZeroExt.inr b, ?_⟩
    apply TrivSqZeroExt.ext
    · simp [ha]
    · funext i; simp [hb_eq i, TrivSqZeroExt.snd_mul]

lemma ι₀_mem_span_T_C₀_pow_iff (m : ℕ) (g : R) :
    ι₀ g ∈ Ideal.span {T_C₀} ^ m ↔ g ∈ Ideal.span {T_R} ^ m := by
  rw [mem_span_T_C₀_pow, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨⟨h, hg⟩, hdvd⟩
    dsimp [ι₀] at hg
    rw [add_zero] at hg
    have hpow : T_L ^ m ∈ K₀ := pow_mem (IntermediateField.subset_adjoin ℚ {T_L} rfl) m
    have hD₁ : D₁ (algebraMap PS L g.1) = T_L ^ m * D₁ (algebraMap PS L h) := by
      have hg' : algebraMap PS L g.1 = algebraMap K₀ L ⟨T_L ^ m, hpow⟩ * algebraMap PS L h := by
        rw [hg, map_mul, map_pow]; rfl
      rw [hg', D₁.leibniz, D₁.map_algebraMap, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
      rfl
    have hD₂ : D₂ (algebraMap PS L g.1) = T_L ^ m * D₂ (algebraMap PS L h) := by
      have hg' : algebraMap PS L g.1 = algebraMap K₀ L ⟨T_L ^ m, hpow⟩ * algebraMap PS L h := by
        rw [hg, map_mul, map_pow]; rfl
      rw [hg', D₂.leibniz, D₂.map_algebraMap, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
      rfl
    have hmem : h ∈ R := by
      obtain ⟨q₁, hq₁⟩ := hdvd 0
      obtain ⟨q₂, hq₂⟩ := hdvd 1
      have hq₁' : toPS (D₁ (algebraMap PS L g.1)) g.2.1 = T_PS ^ m * q₁ := by
        simpa [ι₀] using hq₁
      have hq₂' : toPS (D₂ (algebraMap PS L g.1)) g.2.2 = T_PS ^ m * q₂ := by
        simpa [ι₀] using hq₂
      have h1 : D₁ (algebraMap PS L h) = algebraMap PS L q₁ := by
        have hEq : T_L ^ m * D₁ (algebraMap PS L h) = T_L ^ m * algebraMap PS L q₁ := by
          rw [← hD₁, ← algebraMap_toPS g.2.1, hq₁', map_mul, map_pow]
        exact mul_left_cancel₀ (pow_ne_zero m T_L_ne_zero) hEq
      have h2 : D₂ (algebraMap PS L h) = algebraMap PS L q₂ := by
        have hEq : T_L ^ m * D₂ (algebraMap PS L h) = T_L ^ m * algebraMap PS L q₂ := by
          rw [← hD₂, ← algebraMap_toPS g.2.2, hq₂', map_mul, map_pow]
        exact mul_left_cancel₀ (pow_ne_zero m T_L_ne_zero) hEq
      exact ⟨⟨q₁, h1.symm⟩, ⟨q₂, h2.symm⟩⟩
    exact ⟨⟨h, hmem⟩, Subtype.ext hg⟩
  · rintro ⟨w, rfl⟩
    have h1 : ι₀ (T_R ^ m * w) = T_C₀ ^ m * ι₀ w := by
      rw [map_mul, map_pow, ι₀_T_R]
    have h2 : T_C₀ ^ m * ι₀ w ∈ Ideal.span {T_C₀} ^ m := by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨ι₀ w, rfl⟩
    rw [h1]
    exact (mem_span_T_C₀_pow m (T_C₀ ^ m * ι₀ w)).mp h2

lemma ι₀_surjective_mod (m : ℕ) (z : C₀) :
    ∃ g : R, z - ι₀ g ∈ Ideal.span {T_C₀} ^ m := by
  induction m generalizing z with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    have h1 : ∀ w : C₀, ∃ g₀ : R, w - ι₀ g₀ ∈ Ideal.span {T_C₀} ^ 1 := by
      intro w
      let c₀ := PowerSeries.constantCoeff w.fst
      let a₁ := PowerSeries.constantCoeff (w.snd 0)
      let a₂ := PowerSeries.constantCoeff (w.snd 1)
      let g₀ : R := algebraMap ℚ R c₀ + algebraMap ℚ R a₁ * f₁_R + algebraMap ℚ R a₂ * f₂_R
      refine ⟨g₀, ?_⟩
      rw [mem_span_T_C₀_pow, pow_one]
      have hι : ι₀ g₀ = algebraMap ℚ C₀ c₀ +
          algebraMap ℚ C₀ a₁ * (TrivSqZeroExt.inl f₁ + TrivSqZeroExt.inr ![1, 0]) +
          algebraMap ℚ C₀ a₂ * (TrivSqZeroExt.inl f₂ + TrivSqZeroExt.inr ![0, 1]) := by
        simp [g₀, ι₀_f₁_R, ι₀_f₂_R]
      refine ⟨?_, ?_⟩
      · rw [PowerSeries.X_dvd_iff, TrivSqZeroExt.fst_sub, hι]
        simp [Algebra.algebraMap_eq_smul_one, TrivSqZeroExt.fst_smul, f₁_const, f₂_const, c₀]
      · intro i
        rw [PowerSeries.X_dvd_iff, TrivSqZeroExt.snd_sub, hι]
        fin_cases i
        · simp [Algebra.algebraMap_eq_smul_one, TrivSqZeroExt.snd_smul, a₁]
        · simp [Algebra.algebraMap_eq_smul_one, TrivSqZeroExt.snd_smul, a₂]
    obtain ⟨g₀, hg₀⟩ := h1 z
    rw [pow_one, Ideal.mem_span_singleton] at hg₀
    obtain ⟨w, hw⟩ := hg₀
    obtain ⟨g', hg'⟩ := ih w
    refine ⟨g₀ + T_R * g', ?_⟩
    have hdiff : z - ι₀ (g₀ + T_R * g') = T_C₀ * (w - ι₀ g') := by
      rw [map_add, map_mul, ι₀_T_R]
      have hz : z = ι₀ g₀ + T_C₀ * w := eq_add_of_sub_eq' hw
      rw [hz]
      ring
    rw [hdiff, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hg'
    obtain ⟨u, hu⟩ := hg'
    exact ⟨u, by rw [hu, pow_succ', mul_assoc]⟩

def quotEquiv (m : ℕ) :
    (R ⧸ Ideal.span {T_R} ^ m) ≃ₐ[ℚ] (C₀ ⧸ Ideal.span {T_C₀} ^ m) :=
  let f : R →ₐ[ℚ] (C₀ ⧸ Ideal.span {T_C₀} ^ m) :=
    (Ideal.Quotient.mkₐ ℚ (Ideal.span {T_C₀} ^ m)).comp ι₀
  have hker : Ideal.span {T_R} ^ m = RingHom.ker f.toRingHom := by
    ext g
    simp [f, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem, ι₀_mem_span_T_C₀_pow_iff]
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨g, hg⟩ := ι₀_surjective_mod m z
    refine ⟨g, ?_⟩
    change Ideal.Quotient.mk _ (ι₀ g) = Ideal.Quotient.mk _ z
    rw [eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact hg
  (Ideal.quotientEquivAlgOfEq ℚ hker).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)

lemma quotEquiv_mk (m : ℕ) (g : R) :
    quotEquiv m (Ideal.Quotient.mk (Ideal.span {T_R} ^ m) g) =
      Ideal.Quotient.mk (Ideal.span {T_C₀} ^ m) (ι₀ g) :=
  rfl

lemma finite_PS_quot (m : ℕ) :
    Module.Finite ℚ (PS ⧸ Ideal.span {T_PS} ^ m) := by
  let f : (Fin m → ℚ) →ₗ[ℚ] (PS ⧸ Ideal.span {T_PS} ^ m) :=
    { toFun v := Ideal.Quotient.mk _ (∑ i : Fin m, PowerSeries.C (v i) * T_PS ^ (i : ℕ))
      map_add' u v := by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, map_sum]
      map_smul' c v := by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        change Ideal.Quotient.mkₐ ℚ (Ideal.span {T_PS} ^ m) _ =
          c • Ideal.Quotient.mkₐ ℚ (Ideal.span {T_PS} ^ m) _
        rw [← map_smul (Ideal.Quotient.mkₐ ℚ (Ideal.span {T_PS} ^ m))]
        refine congrArg (Ideal.Quotient.mk (Ideal.span {T_PS} ^ m)) ?_
        rw [Algebra.smul_def, PowerSeries.algebraMap_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, ← mul_assoc] }
  refine Module.Finite.of_surjective f ?_
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨fun i => PowerSeries.coeff (i : ℕ) p, ?_⟩
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ p
  rw [eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  intro n hn
  simp only [map_sub, map_sum, PowerSeries.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single ⟨n, hn⟩]
  · simp
  · intro b _ hne
    have hne' : n ≠ (b : ℕ) := fun h => hne (Fin.ext h.symm)
    simp [hne']
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma finite_C₀_quot (m : ℕ) :
    Module.Finite ℚ (C₀ ⧸ Ideal.span {T_C₀} ^ m) := by
  let Q := PS ⧸ Ideal.span {T_PS} ^ m
  have : Module.Finite ℚ Q := finite_PS_quot m
  let mapQ : Q → Q → Q → (C₀ ⧸ Ideal.span {T_C₀} ^ m) :=
    fun x y z => Quotient.liftOn x (fun a => Quotient.liftOn y (fun b => Quotient.liftOn z
      (fun c => Ideal.Quotient.mk (Ideal.span {T_C₀} ^ m)
        (TrivSqZeroExt.inl a + TrivSqZeroExt.inr ![b, c]))
      (fun c₁ c₂ hc => by
        have hsound : Ideal.Quotient.mk (Ideal.span {T_PS} ^ m) c₁ =
            Ideal.Quotient.mk (Ideal.span {T_PS} ^ m) c₂ := Quotient.sound hc
        have hc0 : c₁ - c₂ ∈ Ideal.span {T_PS} ^ m := Ideal.Quotient.eq.mp hsound
        rw [Ideal.Quotient.eq, mem_span_T_C₀_pow]
        have hc' : T_PS ^ m ∣ (c₁ - c₂) := by
          simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hc0
        refine ⟨by simp, fun i => ?_⟩
        fin_cases i
        · simp
        · simpa using hc'))
      (fun b₁ b₂ hb => by
        induction z using Quotient.inductionOn' with | _ c =>
        have hsound : Ideal.Quotient.mk (Ideal.span {T_PS} ^ m) b₁ =
            Ideal.Quotient.mk (Ideal.span {T_PS} ^ m) b₂ := Quotient.sound hb
        have hb0 : b₁ - b₂ ∈ Ideal.span {T_PS} ^ m := Ideal.Quotient.eq.mp hsound
        change Ideal.Quotient.mk (Ideal.span {T_C₀} ^ m) (TrivSqZeroExt.inl a + TrivSqZeroExt.inr ![b₁, c]) =
          Ideal.Quotient.mk (Ideal.span {T_C₀} ^ m) (TrivSqZeroExt.inl a + TrivSqZeroExt.inr ![b₂, c])
        rw [Ideal.Quotient.eq, mem_span_T_C₀_pow]
        have hb' : T_PS ^ m ∣ (b₁ - b₂) := by
          simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hb0
        refine ⟨by simp, fun i => ?_⟩
        fin_cases i
        · simpa using hb'
        · simp))
      (fun a₁ a₂ ha => by
        induction y using Quotient.inductionOn' with | _ b =>
        induction z using Quotient.inductionOn' with | _ c =>
        have hsound : Ideal.Quotient.mk (Ideal.span {T_PS} ^ m) a₁ =
            Ideal.Quotient.mk (Ideal.span {T_PS} ^ m) a₂ := Quotient.sound ha
        have ha0 : a₁ - a₂ ∈ Ideal.span {T_PS} ^ m := Ideal.Quotient.eq.mp hsound
        change Ideal.Quotient.mk (Ideal.span {T_C₀} ^ m) (TrivSqZeroExt.inl a₁ + TrivSqZeroExt.inr ![b, c]) =
          Ideal.Quotient.mk (Ideal.span {T_C₀} ^ m) (TrivSqZeroExt.inl a₂ + TrivSqZeroExt.inr ![b, c])
        rw [Ideal.Quotient.eq, mem_span_T_C₀_pow]
        have ha' : T_PS ^ m ∣ (a₁ - a₂) := by
          simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] using ha0
        refine ⟨by simpa using ha', fun i => ?_⟩
        fin_cases i <;> simp)
  let f : (Q × Q × Q) →ₗ[ℚ] (C₀ ⧸ Ideal.span {T_C₀} ^ m) :=
    { toFun p := mapQ p.1 p.2.1 p.2.2
      map_add' x y := by
        rcases x with ⟨a₁, b₁, c₁⟩
        rcases y with ⟨a₂, b₂, c₂⟩
        induction a₁ using Quotient.inductionOn' with | _ a₁ =>
        induction b₁ using Quotient.inductionOn' with | _ b₁ =>
        induction c₁ using Quotient.inductionOn' with | _ c₁ =>
        induction a₂ using Quotient.inductionOn' with | _ a₂ =>
        induction b₂ using Quotient.inductionOn' with | _ b₂ =>
        induction c₂ using Quotient.inductionOn' with | _ c₂ =>
        change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ + Ideal.Quotient.mk _ _
        rw [← map_add]
        congr 1
        apply TrivSqZeroExt.ext
        · simp
        · funext i; fin_cases i <;> simp
      map_smul' r x := by
        rcases x with ⟨a, b, c⟩
        induction a using Quotient.inductionOn' with | _ a =>
        induction b using Quotient.inductionOn' with | _ b =>
        induction c using Quotient.inductionOn' with | _ c =>
        change Ideal.Quotient.mkₐ ℚ (Ideal.span {T_C₀} ^ m) _ =
          r • Ideal.Quotient.mkₐ ℚ (Ideal.span {T_C₀} ^ m) _
        rw [← map_smul (Ideal.Quotient.mkₐ ℚ (Ideal.span {T_C₀} ^ m))]
        congr 1
        apply TrivSqZeroExt.ext
        · simp [TrivSqZeroExt.fst_smul]
        · funext i
          fin_cases i <;> simp [TrivSqZeroExt.snd_smul] }
  refine Module.Finite.of_surjective f ?_
  intro y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨(Ideal.Quotient.mk _ z.fst, Ideal.Quotient.mk _ (z.snd 0),
    Ideal.Quotient.mk _ (z.snd 1)), ?_⟩
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ z
  congr 1
  apply TrivSqZeroExt.ext
  · simp
  · funext i; fin_cases i <;> simp

lemma finite_R_quot (m : ℕ) :
    Module.Finite ℚ (R ⧸ Ideal.span {T_R} ^ m) :=
  have : Module.Finite ℚ (C₀ ⧸ Ideal.span {T_C₀} ^ m) := finite_C₀_quot m
  Module.Finite.equiv (quotEquiv m).symm.toLinearEquiv

lemma exists_dvd_T_pow {g : R} (hg : g ≠ 0) :
    ∃ n : ℕ, T_R ^ (2 * n) ∈ Ideal.span {g} := by
  have hg_ps : g.1 ≠ 0 := fun h => hg (Subtype.ext h)
  let n := g.1.order.toNat
  let u := PowerSeries.Unit_of_divided_by_X_pow_order g.1
  have hu : g.1 = T_PS ^ n * (u : PS) := by
    rw [PowerSeries.Unit_of_divided_by_X_pow_order_nonzero hg_ps]
    exact (PowerSeries.X_pow_order_mul_divXPowOrder (f := g.1)).symm
  let h_ps : PS := T_PS ^ n * (↑u⁻¹ : PS)
  have hD₁ : D₁ (algebraMap PS L h_ps) =
      -(algebraMap PS L (↑u⁻¹ : PS)) ^ 2 * D₁ (algebraMap PS L g.1) := by
    have hpow : T_L ^ n ∈ K₀ := pow_mem (IntermediateField.subset_adjoin ℚ {T_L} rfl) n
    have hmul : algebraMap PS L h_ps =
        algebraMap K₀ L ⟨T_L ^ n, hpow⟩ * algebraMap PS L (↑u⁻¹ : PS) := by
      simp [h_ps, T_L]
    have hmul_g : algebraMap PS L g.1 =
        algebraMap K₀ L ⟨T_L ^ n, hpow⟩ * algebraMap PS L (u : PS) := by
      rw [hu, map_mul, map_pow]; rfl
    rw [hmul, D₁.leibniz, D₁.map_algebraMap, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    rw [D_inv_of_unit D₁ u, hmul_g, D₁.leibniz, D₁.map_algebraMap, smul_eq_mul, smul_eq_mul,
      mul_zero, add_zero]
    change T_L ^ n * (-(algebraMap PS L (↑u⁻¹ : PS)) ^ 2 * D₁ (algebraMap PS L (u : PS))) =
      -(algebraMap PS L (↑u⁻¹ : PS)) ^ 2 * (T_L ^ n * D₁ (algebraMap PS L (u : PS)))
    ring
  have hD₂ : D₂ (algebraMap PS L h_ps) =
      -(algebraMap PS L (↑u⁻¹ : PS)) ^ 2 * D₂ (algebraMap PS L g.1) := by
    have hpow : T_L ^ n ∈ K₀ := pow_mem (IntermediateField.subset_adjoin ℚ {T_L} rfl) n
    have hmul : algebraMap PS L h_ps =
        algebraMap K₀ L ⟨T_L ^ n, hpow⟩ * algebraMap PS L (↑u⁻¹ : PS) := by
      simp [h_ps, T_L]
    have hmul_g : algebraMap PS L g.1 =
        algebraMap K₀ L ⟨T_L ^ n, hpow⟩ * algebraMap PS L (u : PS) := by
      rw [hu, map_mul, map_pow]; rfl
    rw [hmul, D₂.leibniz, D₂.map_algebraMap, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    rw [D_inv_of_unit D₂ u, hmul_g, D₂.leibniz, D₂.map_algebraMap, smul_eq_mul, smul_eq_mul,
      mul_zero, add_zero]
    change T_L ^ n * (-(algebraMap PS L (↑u⁻¹ : PS)) ^ 2 * D₂ (algebraMap PS L (u : PS))) =
      -(algebraMap PS L (↑u⁻¹ : PS)) ^ 2 * (T_L ^ n * D₂ (algebraMap PS L (u : PS)))
    ring
  have hmem : h_ps ∈ R := by
    have hsq : inPS ((algebraMap PS L (↑u⁻¹ : PS)) ^ 2) := ⟨↑u⁻¹ * ↑u⁻¹, by rw [map_mul, sq]⟩
    refine ⟨?_, ?_⟩
    · rw [hD₁]; exact inPS_mul (inPS_neg hsq) g.2.1
    · rw [hD₂]; exact inPS_mul (inPS_neg hsq) g.2.2
  refine ⟨n, Ideal.mem_span_singleton.mpr ⟨⟨h_ps, hmem⟩, Subtype.ext ?_⟩⟩
  calc
    (T_R ^ (2 * n) : R).1 = T_PS ^ (2 * n) := rfl
    _ = T_PS ^ n * (T_PS ^ n * 1) := by rw [two_mul, pow_add]; ring
    _ = T_PS ^ n * (T_PS ^ n * ((u : PS) * (↑u⁻¹ : PS))) := by rw [u.mul_inv]
    _ = (T_PS ^ n * (u : PS)) * (T_PS ^ n * (↑u⁻¹ : PS)) := by ring
    _ = g.1 * h_ps := by rw [← hu]

open Classical in
instance : IsNoetherianRing R := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases hbot : I = ⊥
  · subst hbot; exact Submodule.fg_bot
  obtain ⟨g, hgI, hg0⟩ : ∃ g ∈ I, g ≠ 0 := by
    by_contra h
    push Not at h
    exact hbot (le_antisymm (fun x hx => h x hx) bot_le)
  obtain ⟨n, hn⟩ := exists_dvd_T_pow hg0
  let J : Ideal R := Ideal.span {T_R} ^ (2 * n)
  have hJI : J ≤ I := by
    dsimp [J]
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    exact ((Ideal.span_singleton_le_iff_mem I).mpr hgI) hn
  have : Module.Finite ℚ (R ⧸ J) := finite_R_quot (2 * n)
  have : IsNoetherian ℚ (R ⧸ J) := isNoetherian_of_isNoetherianRing_of_finite ℚ (R ⧸ J)
  let I' : Submodule ℚ (R ⧸ J) :=
    { carrier := (I.map (Ideal.Quotient.mk J) : Set (R ⧸ J))
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      smul_mem' c x hx := by
        rw [SetLike.mem_coe, ← algebraMap_smul R c x, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
        exact (I.map (Ideal.Quotient.mk J)).smul_mem (algebraMap ℚ R c) hx }
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I'
  choose pre hpre using fun (x : s) =>
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (by
      have hx : (x : R ⧸ J) ∈ I' := hs ▸ Submodule.subset_span x.2
      exact hx)
  let gens : Finset R := insert (T_R ^ (2 * n)) (s.attach.image pre)
  let K : Ideal R := Ideal.span (gens : Set R)
  have hKI : K ≤ I := by
    rw [Ideal.span_le]
    rintro z hz
    rw [Finset.mem_coe] at hz
    rcases Finset.mem_insert.mp hz with rfl | hmem
    · exact ((Ideal.span_singleton_le_iff_mem I).mpr hgI) hn
    · rcases Finset.mem_image.mp hmem with ⟨y, _, rfl⟩
      exact (hpre y).1
  have hJK : J ≤ K := by
    dsimp [J]
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  refine ⟨gens, le_antisymm ?_ ?_⟩
  · simpa [K] using hKI
  · intro x hx
    have hx' : Ideal.Quotient.mk J x ∈ I' := Ideal.mem_map_of_mem _ hx
    rw [← SetLike.mem_coe, ← hs] at hx'
    rw [SetLike.mem_coe, Submodule.mem_span_finset] at hx'
    obtain ⟨c, -, hc⟩ := hx'
    let x0 : R := ∑ y : s, algebraMap ℚ R (c y.1) * pre y
    have hx0K : x0 ∈ K := by
      refine Ideal.sum_mem K fun y _ => Ideal.mul_mem_left K _ ?_
      exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨y, Finset.mem_attach _ _, rfl⟩)))
    have hdiff : x - x0 ∈ J := by
      rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← hc]
      simp only [x0, map_sum, map_mul]
      symm
      rw [← Finset.sum_attach s (fun y => c y • y)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [(hpre y).2, ← algebraMap_smul R (c y) (y : R ⧸ J), Algebra.smul_def,
        Ideal.Quotient.algebraMap_eq]
    have hx_mem : x ∈ K := by
      have : x = (x - x0) + x0 := by ring
      rw [this]
      exact K.add_mem (hJK hdiff) hx0K
    simpa [K] using hx_mem

lemma f₁_sq_mem_span_T_R : f₁_R * f₁_R ∈ Ideal.span {T_R} := by
  rw [Ideal.mem_span_singleton]
  have hdvd₁ : T_PS ∣ f₁ := PowerSeries.X_dvd_iff.mpr f₁_const
  obtain ⟨u, hu⟩ := hdvd₁
  have hmul_ps : f₁ * f₁ = T_PS * (T_PS * (u * u)) := by rw [hu]; ring
  let w : PS := T_PS * (u * u)
  have hpow : T_L ∈ K₀ := IntermediateField.subset_adjoin ℚ {T_L} rfl
  have hD₁ : D₁ (algebraMap PS L w) = 2 * algebraMap PS L u := by
    have heq : algebraMap PS L (f₁ * f₁) = algebraMap K₀ L ⟨T_L, hpow⟩ * algebraMap PS L w := by
      rw [hmul_ps, map_mul]; rfl
    have h1 : D₁ (algebraMap PS L (f₁ * f₁)) = T_L * D₁ (algebraMap PS L w) := by
      rw [heq, D₁.leibniz, D₁.map_algebraMap, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]; rfl
    have h2 : D₁ (algebraMap PS L (f₁ * f₁)) = 2 * (T_L * algebraMap PS L u) := by
      rw [map_mul, D₁.leibniz, D₁_f₁]
      simp only [smul_eq_mul, mul_one, ← two_mul, hu, map_mul]
    have h3 : T_L * D₁ (algebraMap PS L w) = T_L * (2 * algebraMap PS L u) := by
      rw [← h1, h2]; ring
    exact mul_left_cancel₀ T_L_ne_zero h3
  have hD₂ : D₂ (algebraMap PS L w) = 0 := by
    have heq : algebraMap PS L (f₁ * f₁) = algebraMap K₀ L ⟨T_L, hpow⟩ * algebraMap PS L w := by
      rw [hmul_ps, map_mul]; rfl
    have h1 : D₂ (algebraMap PS L (f₁ * f₁)) = T_L * D₂ (algebraMap PS L w) := by
      rw [heq, D₂.leibniz, D₂.map_algebraMap, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]; rfl
    have h2 : D₂ (algebraMap PS L (f₁ * f₁)) = 0 := by
      rw [map_mul, D₂.leibniz, D₂_f₁]
      simp only [smul_eq_mul, mul_zero, add_zero]
    have h3 : T_L * D₂ (algebraMap PS L w) = T_L * 0 := by rw [← h1, h2, mul_zero]
    exact mul_left_cancel₀ T_L_ne_zero h3
  have hw : w ∈ R := ⟨⟨2 * u, by rw [hD₁, map_mul, map_ofNat]⟩, ⟨0, by rw [hD₂, map_zero]⟩⟩
  exact ⟨⟨w, hw⟩, Subtype.ext hmul_ps⟩

lemma f₁_mul_f₂_mem_span_T_R : f₁_R * f₂_R ∈ Ideal.span {T_R} := by
  rw [Ideal.mem_span_singleton]
  obtain ⟨u₁, hu₁⟩ := PowerSeries.X_dvd_iff.mpr f₁_const
  obtain ⟨u₂, hu₂⟩ := PowerSeries.X_dvd_iff.mpr f₂_const
  have hmul_ps : f₁ * f₂ = T_PS * (T_PS * (u₁ * u₂)) := by rw [hu₁, hu₂]; ring
  let w : PS := T_PS * (u₁ * u₂)
  have hpow : T_L ∈ K₀ := IntermediateField.subset_adjoin ℚ {T_L} rfl
  have hD₁ : D₁ (algebraMap PS L w) = algebraMap PS L u₂ := by
    have heq : algebraMap PS L (f₁ * f₂) = algebraMap K₀ L ⟨T_L, hpow⟩ * algebraMap PS L w := by
      rw [hmul_ps, map_mul]; rfl
    have h1 : D₁ (algebraMap PS L (f₁ * f₂)) = T_L * D₁ (algebraMap PS L w) := by
      rw [heq, D₁.leibniz, D₁.map_algebraMap, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]; rfl
    have h2 : D₁ (algebraMap PS L (f₁ * f₂)) = T_L * algebraMap PS L u₂ := by
      rw [map_mul, D₁.leibniz, D₁_f₁, D₁_f₂]
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hu₂, map_mul]
    exact mul_left_cancel₀ T_L_ne_zero (h1.symm.trans h2)
  have hD₂ : D₂ (algebraMap PS L w) = algebraMap PS L u₁ := by
    have heq : algebraMap PS L (f₁ * f₂) = algebraMap K₀ L ⟨T_L, hpow⟩ * algebraMap PS L w := by
      rw [hmul_ps, map_mul]; rfl
    have h1 : D₂ (algebraMap PS L (f₁ * f₂)) = T_L * D₂ (algebraMap PS L w) := by
      rw [heq, D₂.leibniz, D₂.map_algebraMap, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]; rfl
    have h2 : D₂ (algebraMap PS L (f₁ * f₂)) = T_L * algebraMap PS L u₁ := by
      rw [map_mul, D₂.leibniz, D₂_f₁, D₂_f₂]
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero, hu₁, map_mul]
    exact mul_left_cancel₀ T_L_ne_zero (h1.symm.trans h2)
  have hw : w ∈ R := ⟨⟨u₂, hD₁.symm⟩, ⟨u₁, hD₂.symm⟩⟩
  exact ⟨⟨w, hw⟩, Subtype.ext hmul_ps⟩

lemma f₂_sq_mem_span_T_R : f₂_R * f₂_R ∈ Ideal.span {T_R} := by
  rw [Ideal.mem_span_singleton]
  obtain ⟨u, hu⟩ := PowerSeries.X_dvd_iff.mpr f₂_const
  have hmul_ps : f₂ * f₂ = T_PS * (T_PS * (u * u)) := by rw [hu]; ring
  let w : PS := T_PS * (u * u)
  have hpow : T_L ∈ K₀ := IntermediateField.subset_adjoin ℚ {T_L} rfl
  have hD₁ : D₁ (algebraMap PS L w) = 0 := by
    have heq : algebraMap PS L (f₂ * f₂) = algebraMap K₀ L ⟨T_L, hpow⟩ * algebraMap PS L w := by
      rw [hmul_ps, map_mul]; rfl
    have h1 : D₁ (algebraMap PS L (f₂ * f₂)) = T_L * D₁ (algebraMap PS L w) := by
      rw [heq, D₁.leibniz, D₁.map_algebraMap, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]; rfl
    have h2 : D₁ (algebraMap PS L (f₂ * f₂)) = 0 := by
      rw [map_mul, D₁.leibniz, D₁_f₂]
      simp only [smul_eq_mul, mul_zero, add_zero]
    exact mul_left_cancel₀ T_L_ne_zero (by rw [← h1, h2, mul_zero])
  have hD₂ : D₂ (algebraMap PS L w) = 2 * algebraMap PS L u := by
    have heq : algebraMap PS L (f₂ * f₂) = algebraMap K₀ L ⟨T_L, hpow⟩ * algebraMap PS L w := by
      rw [hmul_ps, map_mul]; rfl
    have h1 : D₂ (algebraMap PS L (f₂ * f₂)) = T_L * D₂ (algebraMap PS L w) := by
      rw [heq, D₂.leibniz, D₂.map_algebraMap, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]; rfl
    have h2 : D₂ (algebraMap PS L (f₂ * f₂)) = 2 * (T_L * algebraMap PS L u) := by
      rw [map_mul, D₂.leibniz, D₂_f₂]
      simp only [smul_eq_mul, mul_one, ← two_mul, hu, map_mul]
    exact mul_left_cancel₀ T_L_ne_zero (by rw [← h1, h2]; ring)
  have hw : w ∈ R := ⟨⟨0, by rw [hD₁, map_zero]⟩, ⟨2 * u, by rw [hD₂, map_mul, map_ofNat]⟩⟩
  exact ⟨⟨w, hw⟩, Subtype.ext hmul_ps⟩

lemma ringKrullDim_R : ringKrullDim R = 1 := by
  rw [ringKrullDim_eq_one_iff_of_isLocalRing_isDomain]
  refine ⟨?_, fun x hx => ?_⟩
  · intro hfield
    have hT : IsUnit T_R := isUnit_iff_exists_inv.mpr (hfield.mul_inv_cancel T_R_ne_zero)
    rw [isUnit_R_iff] at hT
    exact hT (by simp [T_R, T_PS, PowerSeries.constantCoeff_X])
  · obtain ⟨n, hn⟩ := exists_dvd_T_pow hx
    have hTrad : T_R ∈ Ideal.radical (Ideal.span {x}) := ⟨2 * n, hn⟩
    intro y hy
    rw [mem_maximalIdeal_R_iff] at hy
    let a₁ := PowerSeries.constantCoeff (toPS (D₁ (algebraMap PS L y.1)) y.2.1)
    let a₂ := PowerSeries.constantCoeff (toPS (D₂ (algebraMap PS L y.1)) y.2.2)
    let z : R := y - (algebraMap ℚ R a₁ * f₁_R + algebraMap ℚ R a₂ * f₂_R)
    have hz : z ∈ Ideal.span {T_R} := by
      rw [← pow_one (Ideal.span {T_R}), ← ι₀_mem_span_T_C₀_pow_iff, mem_span_T_C₀_pow, pow_one]
      have hι : ι₀ z = ι₀ y - (algebraMap ℚ C₀ a₁ * (TrivSqZeroExt.inl f₁ + TrivSqZeroExt.inr ![1, 0]) +
          algebraMap ℚ C₀ a₂ * (TrivSqZeroExt.inl f₂ + TrivSqZeroExt.inr ![0, 1])) := by
        simp [z, ι₀_f₁_R, ι₀_f₂_R]
      refine ⟨?_, ?_⟩
      · rw [PowerSeries.X_dvd_iff, hι, TrivSqZeroExt.fst_sub]
        simp [ι₀, hy, f₁_const, f₂_const, Algebra.algebraMap_eq_smul_one, TrivSqZeroExt.fst_smul]
      · intro i
        rw [PowerSeries.X_dvd_iff, hι, TrivSqZeroExt.snd_sub]
        fin_cases i
        · simp [ι₀, a₁, Algebra.algebraMap_eq_smul_one, TrivSqZeroExt.snd_smul]
        · simp [ι₀, a₂, Algebra.algebraMap_eq_smul_one, TrivSqZeroExt.snd_smul]
    have hy_eq : y = algebraMap ℚ R a₁ * f₁_R + algebraMap ℚ R a₂ * f₂_R + z := by
      simp [z]
    have hy2 : y ^ 2 ∈ Ideal.span {T_R} := by
      rw [hy_eq, pow_two]
      have h1 : (algebraMap ℚ R a₁ * f₁_R + algebraMap ℚ R a₂ * f₂_R) *
          (algebraMap ℚ R a₁ * f₁_R + algebraMap ℚ R a₂ * f₂_R) ∈ Ideal.span {T_R} := by
        have hexp : (algebraMap ℚ R a₁ * f₁_R + algebraMap ℚ R a₂ * f₂_R) *
            (algebraMap ℚ R a₁ * f₁_R + algebraMap ℚ R a₂ * f₂_R) =
            (algebraMap ℚ R a₁)^2 * (f₁_R * f₁_R) +
            2 * algebraMap ℚ R a₁ * algebraMap ℚ R a₂ * (f₁_R * f₂_R) +
            (algebraMap ℚ R a₂)^2 * (f₂_R * f₂_R) := by ring
        rw [hexp]
        exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ f₁_sq_mem_span_T_R)
          (Ideal.mul_mem_left _ _ f₁_mul_f₂_mem_span_T_R))
          (Ideal.mul_mem_left _ _ f₂_sq_mem_span_T_R)
      have h2 : (algebraMap ℚ R a₁ * f₁_R + algebraMap ℚ R a₂ * f₂_R + z) *
          (algebraMap ℚ R a₁ * f₁_R + algebraMap ℚ R a₂ * f₂_R + z) =
          (algebraMap ℚ R a₁ * f₁_R + algebraMap ℚ R a₂ * f₂_R) *
          (algebraMap ℚ R a₁ * f₁_R + algebraMap ℚ R a₂ * f₂_R) +
          (2 * (algebraMap ℚ R a₁ * f₁_R + algebraMap ℚ R a₂ * f₂_R) + z) * z := by ring
      rw [h2]
      exact Ideal.add_mem _ h1 (Ideal.mul_mem_left _ _ hz)
    have hTle : Ideal.span {T_R} ≤ Ideal.radical (Ideal.span {x}) :=
      (Ideal.span_singleton_le_iff_mem _).mpr hTrad
    rw [← Ideal.radical_idem (Ideal.span {x})]
    exact ⟨2, hTle hy2⟩

instance : IsAdicComplete (Ideal.span {T_C₀}) C₀ :=
  have hPS : IsAdicComplete (Ideal.span {T_PS}) PS := inferInstance
  { haus' := by
      intro z hz
      have hdiv : ∀ m : ℕ, T_PS ^ m ∣ z.fst ∧ ∀ i, T_PS ^ m ∣ z.snd i := by
        intro m
        rw [← mem_span_T_C₀_pow]
        have hzm := hz m
        rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at hzm
        exact hzm
      have hfst : z.fst = 0 := by
        apply hPS.toIsHausdorff.haus'
        intro m
        rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton]
        exact (hdiv m).1
      have hsnd : ∀ i, z.snd i = 0 := by
        intro i
        apply hPS.toIsHausdorff.haus'
        intro m
        rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton]
        exact (hdiv m).2 i
      apply TrivSqZeroExt.ext
      · exact hfst
      · funext i; exact hsnd i
    prec' := by
      intro f hf
      have hfst : ∃ L0 : PS, ∀ m, (f m).fst ≡ L0 [SMOD (Ideal.span {T_PS} ^ m • ⊤ : Ideal PS)] := by
        apply hPS.toIsPrecomplete.prec
        intro m n hmn
        have h := hf hmn
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_span_T_C₀_pow] at h
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton]
        exact h.1
      have hsnd : ∀ i : Fin 2,
          ∃ Li : PS, ∀ m, (f m).snd i ≡ Li [SMOD (Ideal.span {T_PS} ^ m • ⊤ : Ideal PS)] := by
        intro i
        apply hPS.toIsPrecomplete.prec
        intro m n hmn
        have h := hf hmn
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_span_T_C₀_pow] at h
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton]
        exact h.2 i
      obtain ⟨L0, hL0⟩ := hfst
      choose Lsnd hLsnd using hsnd
      refine ⟨TrivSqZeroExt.inl L0 + TrivSqZeroExt.inr Lsnd, fun m => ?_⟩
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_span_T_C₀_pow]
      refine ⟨?_, fun i => ?_⟩
      · have h := hL0 m
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton] at h
        simpa using h
      · have h := hLsnd i m
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton] at h
        simpa using h }

instance : Algebra R C₀ := ι₀.toRingHom.toAlgebra

def adicCompletionEquivC₀ :
    AdicCompletion (Ideal.span {T_R}) R ≃ₐ[R] C₀ :=
  let toC₀ : AdicCompletion (Ideal.span {T_R}) R →+* C₀ :=
    IsAdicComplete.liftRingHom (Ideal.span {T_C₀})
      (fun m => (quotEquiv m).toRingHom.comp (AdicCompletion.evalₐ (Ideal.span {T_R}) m).toRingHom)
      (fun {m n} hle => by
        ext x
        change Ideal.Quotient.factorPow (Ideal.span {T_C₀}) hle
          ((quotEquiv n) (AdicCompletion.evalₐ (Ideal.span {T_R}) n x)) =
          (quotEquiv m) (AdicCompletion.evalₐ (Ideal.span {T_R}) m x)
        have hval : AdicCompletion.evalₐ (Ideal.span {T_R}) m x =
            Ideal.Quotient.factorPow (Ideal.span {T_R}) hle
              (AdicCompletion.evalₐ (Ideal.span {T_R}) n x) := by
          have hx := x.property hle
          have h : (Ideal.span {T_R} ^ m • ⊤ : Ideal R) = Ideal.span {T_R} ^ m := by ext; simp
          have hn : (Ideal.span {T_R} ^ n • ⊤ : Ideal R) = Ideal.span {T_R} ^ n := by ext; simp
          change (Ideal.quotientEquivAlgOfEq R h) (x.val m) =
            Ideal.Quotient.factorPow (Ideal.span {T_R}) hle
              ((Ideal.quotientEquivAlgOfEq R hn) (x.val n))
          rw [← hx]
          change (Ideal.quotientEquivAlgOfEq R h) (Submodule.factorPow _ _ hle (x.val n)) = _
          induction x.val n using Quotient.inductionOn' with | _ r =>
          rfl
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
          (AdicCompletion.evalₐ (Ideal.span {T_R}) n x)
        rw [hval, ← hr]
        change Ideal.Quotient.factorPow (Ideal.span {T_C₀}) hle
          ((quotEquiv n) (Ideal.Quotient.mk _ r)) =
          (quotEquiv m) (Ideal.Quotient.mk _ r)
        rw [quotEquiv_mk, quotEquiv_mk]
        rfl)
  let fromC₀ : C₀ →+* AdicCompletion (Ideal.span {T_R}) R :=
    AdicCompletion.liftRingHom (Ideal.span {T_R})
      (fun m => (quotEquiv m).symm.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {T_C₀} ^ m)))
      (fun {m n} hle => by
        ext z
        obtain ⟨g, hg⟩ := ι₀_surjective_mod n z
        have hg' : Ideal.Quotient.mk (Ideal.span {T_C₀} ^ n) z =
            Ideal.Quotient.mk (Ideal.span {T_C₀} ^ n) (ι₀ g) := by
          rw [eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
          simpa using neg_mem hg
        have hgm : Ideal.Quotient.mk (Ideal.span {T_C₀} ^ m) z =
            Ideal.Quotient.mk (Ideal.span {T_C₀} ^ m) (ι₀ g) := by
          rw [eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
          exact Ideal.pow_le_pow_right hle (by simpa using neg_mem hg)
        change Ideal.Quotient.factorPow (Ideal.span {T_R}) hle
          ((quotEquiv n).symm (Ideal.Quotient.mk (Ideal.span {T_C₀} ^ n) z)) =
          (quotEquiv m).symm (Ideal.Quotient.mk (Ideal.span {T_C₀} ^ m) z)
        rw [hg', hgm, ← quotEquiv_mk n g, ← quotEquiv_mk m g,
          AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
        rfl)
  have hleft : ∀ x, fromC₀ (toC₀ x) = x := by
    intro x
    refine AdicCompletion.ext_evalₐ fun m => ?_
    rw [AdicCompletion.evalₐ_liftRingHom]
    have hmk : Ideal.Quotient.mk (Ideal.span {T_C₀} ^ m) (toC₀ x) =
        quotEquiv m (AdicCompletion.evalₐ (Ideal.span {T_R}) m x) :=
      IsAdicComplete.mk_liftRingHom _ _ _ m x
    change (quotEquiv m).symm (Ideal.Quotient.mk (Ideal.span {T_C₀} ^ m) (toC₀ x)) = _
    rw [hmk, AlgEquiv.symm_apply_apply]
  have hright : ∀ z, toC₀ (fromC₀ z) = z := by
    intro z
    have hcomp : toC₀.comp fromC₀ = RingHom.id C₀ := by
      apply DFunLike.coe_injective
      apply IsHausdorff.funext' (Ideal.span {T_C₀})
      intro m z'
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
      rw [IsAdicComplete.mk_liftRingHom]
      change (quotEquiv m) (AdicCompletion.evalₐ (Ideal.span {T_R}) m (fromC₀ z')) = _
      rw [AdicCompletion.evalₐ_liftRingHom]
      change (quotEquiv m) ((quotEquiv m).symm (Ideal.Quotient.mk (Ideal.span {T_C₀} ^ m) z')) = _
      rw [AlgEquiv.apply_symm_apply]
    exact congrArg (fun f => f z) hcomp
  { toFun := toC₀
    invFun := fromC₀
    left_inv := hleft
    right_inv := hright
    map_mul' := toC₀.map_mul
    map_add' := toC₀.map_add
    commutes' r := by
      have hcomp : toC₀.comp (algebraMap R (AdicCompletion (Ideal.span {T_R}) R)) =
          algebraMap R C₀ := by
        apply DFunLike.coe_injective
        apply IsHausdorff.funext' (Ideal.span {T_C₀})
        intro m r'
        simp only [RingHom.coe_comp, Function.comp_apply]
        rw [IsAdicComplete.mk_liftRingHom]
        change (quotEquiv m)
          (AdicCompletion.evalₐ (Ideal.span {T_R}) m
            (algebraMap R (AdicCompletion (Ideal.span {T_R}) R) r')) =
          Ideal.Quotient.mk (Ideal.span {T_C₀} ^ m) (ι₀ r')
        rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, quotEquiv_mk]
        rfl
      exact congrArg (fun f => f r) hcomp }

abbrev F₀ := TrivSqZeroExt L (Fin 2 → L)

def C₀ToF₀ : C₀ →+* F₀ where
  toFun z := TrivSqZeroExt.inl (algebraMap PS L z.fst) +
    TrivSqZeroExt.inr (fun i => algebraMap PS L (z.snd i))
  map_one' := by
    apply TrivSqZeroExt.ext
    · simp
    · funext i; simp
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · simp
    · funext i; simp [TrivSqZeroExt.snd_mul]
  map_zero' := by
    apply TrivSqZeroExt.ext
    · simp
    · funext i; simp
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · simp
    · funext i; simp

instance : Algebra C₀ F₀ := C₀ToF₀.toAlgebra

lemma isLocalization_away_T_C₀_F₀ : IsLocalization.Away T_C₀ F₀ := by
  refine IsLocalization.Away.mk T_C₀ ?_ ?_ ?_
  · refine ⟨⟨TrivSqZeroExt.inl T_L, TrivSqZeroExt.inl T_L⁻¹, ?_, ?_⟩, ?_⟩
    · apply TrivSqZeroExt.ext
      · simp
      · funext i; simp
    · apply TrivSqZeroExt.ext
      · simp
      · funext i; simp
    · apply TrivSqZeroExt.ext
      · simp [RingHom.algebraMap_toAlgebra, C₀ToF₀, T_C₀, T_L]
      · funext i; simp [RingHom.algebraMap_toAlgebra, C₀ToF₀, T_C₀]
  · intro z
    obtain ⟨⟨a0, ⟨m0, hm0⟩⟩, h0⟩ := IsLocalization.surj (Submonoid.powers T_PS) z.fst
    rcases hm0 with ⟨k0, rfl⟩
    obtain ⟨⟨a1, ⟨m1, hm1⟩⟩, h1⟩ := IsLocalization.surj (Submonoid.powers T_PS) (z.snd 0)
    rcases hm1 with ⟨k1, rfl⟩
    obtain ⟨⟨a2, ⟨m2, hm2⟩⟩, h2⟩ := IsLocalization.surj (Submonoid.powers T_PS) (z.snd 1)
    rcases hm2 with ⟨k2, rfl⟩
    let k := k0 + k1 + k2
    let p0 : PS := T_PS ^ (k1 + k2) * a0
    let p1 : PS := T_PS ^ (k0 + k2) * a1
    let p2 : PS := T_PS ^ (k0 + k1) * a2
    refine ⟨k, (TrivSqZeroExt.inl p0 + TrivSqZeroExt.inr ![p1, p2] : C₀), ?_⟩
    have hC : (algebraMap C₀ F₀ T_C₀) ^ k = TrivSqZeroExt.inl (T_L ^ k) := by
      rw [← map_pow]
      apply TrivSqZeroExt.ext
      · simp [RingHom.algebraMap_toAlgebra, C₀ToF₀, T_C₀, T_L]
      · funext j; simp [RingHom.algebraMap_toAlgebra, C₀ToF₀, T_C₀]
    apply TrivSqZeroExt.ext
    · change (z * (algebraMap C₀ F₀ T_C₀) ^ k).fst = (algebraMap C₀ F₀ _).fst
      rw [hC]
      simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, RingHom.algebraMap_toAlgebra,
        C₀ToF₀, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inr, add_zero]
      dsimp at h0
      rw [← LaurentSeries.coe_algebraMap] at h0
      calc
        z.fst * T_L ^ k = (z.fst * algebraMap PS L (T_PS ^ k0)) * T_L ^ (k1 + k2) := by
          rw [show k = k0 + (k1 + k2) from by ring, pow_add, map_pow]; ring
        _ = algebraMap PS L a0 * algebraMap PS L (T_PS ^ (k1 + k2)) := by
          rw [h0, map_pow]
        _ = algebraMap PS L p0 := by simp [p0, mul_comm]
    · funext i
      change (z * (algebraMap C₀ F₀ T_C₀) ^ k).snd i = (algebraMap C₀ F₀ _).snd i
      rw [hC, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_zero,
        zero_add, op_smul_eq_smul, Pi.smul_apply, smul_eq_mul]
      simp only [RingHom.algebraMap_toAlgebra, C₀ToF₀, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        zero_add]
      fin_cases i
      · dsimp at h1
        rw [← LaurentSeries.coe_algebraMap] at h1
        calc
          T_L ^ k * z.snd 0 = (z.snd 0 * algebraMap PS L (T_PS ^ k1)) * T_L ^ (k0 + k2) := by
            rw [show k = k1 + (k0 + k2) from by ring, pow_add, map_pow]; ring
          _ = algebraMap PS L a1 * algebraMap PS L (T_PS ^ (k0 + k2)) := by
            rw [h1, map_pow]
          _ = algebraMap PS L p1 := by simp [p1, mul_comm]
      · dsimp at h2
        rw [← LaurentSeries.coe_algebraMap] at h2
        calc
          T_L ^ k * z.snd 1 = (z.snd 1 * algebraMap PS L (T_PS ^ k2)) * T_L ^ (k0 + k1) := by
            rw [show k = k2 + (k0 + k1) from by ring, pow_add, map_pow]; ring
          _ = algebraMap PS L a2 * algebraMap PS L (T_PS ^ (k0 + k1)) := by
            rw [h2, map_pow]
          _ = algebraMap PS L p2 := by simp [p2, mul_comm]
  · intro a b hab
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, one_mul]
    apply TrivSqZeroExt.ext
    · apply FaithfulSMul.algebraMap_injective PS L
      simpa [RingHom.algebraMap_toAlgebra, C₀ToF₀] using congrArg TrivSqZeroExt.fst hab
    · funext i
      apply FaithfulSMul.algebraMap_injective PS L
      simpa [RingHom.algebraMap_toAlgebra, C₀ToF₀] using congrArg (fun z => z.snd i) hab

lemma isField_localization_away_T_R : IsField (Localization.Away T_R) := by
  refine { exists_pair_ne := ?_, mul_comm := mul_comm, mul_inv_cancel := ?_ }
  · refine ⟨0, 1, ?_⟩
    intro h
    have hinj : Function.Injective (algebraMap R (Localization.Away T_R)) := by
      refine IsLocalization.injective (M := Submonoid.powers T_R) (Localization.Away T_R) ?_
      rintro x ⟨k, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k T_R_ne_zero)
    exact zero_ne_one (hinj (by simpa using h))
  · intro z hz
    obtain ⟨⟨g, ⟨m, k, rfl⟩⟩, hmk⟩ := IsLocalization.surj (Submonoid.powers T_R) z
    have hg0 : g ≠ 0 := by
      rintro rfl
      apply hz
      dsimp at hmk
      rw [map_zero] at hmk
      have hunit : IsUnit (algebraMap R (Localization.Away T_R) (T_R ^ k)) := by
        rw [map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit T_R).pow k
      exact hunit.mul_left_eq_zero.mp hmk
    obtain ⟨n, hn⟩ := exists_dvd_T_pow hg0
    rw [Ideal.mem_span_singleton] at hn
    obtain ⟨h, hh⟩ := hn
    have hz_eq : z = algebraMap R (Localization.Away T_R) g *
        (IsLocalization.Away.invSelf T_R) ^ k := by
      dsimp at hmk
      have hinv : algebraMap R (Localization.Away T_R) (T_R ^ k) *
          (IsLocalization.Away.invSelf T_R) ^ k = 1 := by
        rw [map_pow, ← mul_pow]
        have : algebraMap R (Localization.Away T_R) T_R * IsLocalization.Away.invSelf T_R = 1 := by
          simp [IsLocalization.Away.invSelf]
        rw [this, one_pow]
      calc
        z = z * (algebraMap R (Localization.Away T_R) (T_R ^ k) *
            (IsLocalization.Away.invSelf T_R) ^ k) := by rw [hinv, mul_one]
        _ = (z * algebraMap R (Localization.Away T_R) (T_R ^ k)) *
            (IsLocalization.Away.invSelf T_R) ^ k := by ring
        _ = algebraMap R (Localization.Away T_R) g *
            (IsLocalization.Away.invSelf T_R) ^ k := by rw [hmk]
    have hunit_g : IsUnit (algebraMap R (Localization.Away T_R) g) := by
      have hunit_T : IsUnit (algebraMap R (Localization.Away T_R) (T_R ^ (2 * n))) := by
        rw [map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit T_R).pow (2 * n)
      rw [hh, map_mul] at hunit_T
      exact isUnit_of_mul_isUnit_left hunit_T
    have hunit_invSelf : IsUnit (IsLocalization.Away.invSelf T_R) :=
      ⟨⟨IsLocalization.Away.invSelf T_R, algebraMap R (Localization.Away T_R) T_R,
        by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf T_R,
        IsLocalization.Away.mul_invSelf T_R⟩, rfl⟩
    have hunit_z : IsUnit z := by
      rw [hz_eq]
      exact hunit_g.mul (hunit_invSelf.pow k)
    obtain ⟨u, hu⟩ := hunit_z
    exact ⟨(↑u⁻¹ : Localization.Away T_R), by rw [← hu, u.mul_inv]⟩

/-! ### Step 4: Homological algebra helper lemmas -/

section HomologicalHelpers

lemma hasInjectiveDimensionLE_of_forall_ideal_ext :
    ∀ (d : ℕ) (S : Type u) [CommRing S] (E : ModuleCat.{u} S),
      (∀ (J : Ideal S), Subsingleton (Ext (ModuleCat.of S (S ⧸ J)) E (d + 1))) →
      HasInjectiveDimensionLE E d := by
  intro d
  induction d with
  | zero =>
    intro S _ E hExt
    rw [HasInjectiveDimensionLE, zero_add, ← injective_iff_hasInjectiveDimensionLT_one,
      ← Module.injective_iff_injective_object]
    apply Module.Baer.injective
    rw [Module.Baer.iff_surjective]
    intro J g
    let sc := (Submodule.mkQ J).shortComplexKer
    have hsc : sc.ShortExact := LinearMap.shortExact_shortComplexKer (Submodule.mkQ_surjective J)
    let eKer : LinearMap.ker (Submodule.mkQ J) ≃ₗ[S] J :=
      LinearEquiv.ofEq _ _ (Submodule.ker_mkQ J)
    let g' : sc.X₁ ⟶ E := ModuleCat.ofHom (g.comp eKer.toLinearMap)
    have hsub : Subsingleton (Ext sc.X₃ E 1) := hExt J
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hsc E (Ext.mk₀ g') (by rfl)
      (Subsingleton.elim _ _)
    obtain ⟨f', rfl⟩ := Ext.homEquiv₀.symm.surjective x₂
    refine ⟨f'.hom, ?_⟩
    have hcomp : sc.f ≫ f' = g' := by
      apply (Ext.mk₀_bijective sc.X₁ E).injective
      simpa [Ext.mk₀_comp_mk₀] using hx₂
    ext ⟨x, hx⟩
    have hx' : x ∈ LinearMap.ker (Submodule.mkQ J) := (Submodule.ker_mkQ J).symm ▸ hx
    have heq := congrArg (fun φ => (ConcreteCategory.hom φ) ⟨x, hx'⟩) hcomp
    exact heq
  | succ d ih =>
    intro S _ E hExt
    obtain ⟨I, hIinj, f, hmono⟩ := EnoughInjectives.presentation E
    let T := ShortComplex.mk f (Limits.cokernel.π f) (Limits.cokernel.condition f)
    have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel f }
    rw [HasInjectiveDimensionLE, ← hT.hasInjectiveDimensionLT_X₃_iff d hIinj]
    refine ih S T.X₃ fun J => ⟨fun e₁ e₂ => ?_⟩
    suffices ∀ e : Ext (ModuleCat.of S (S ⧸ J)) T.X₃ (d + 1), e = 0 by
      rw [this e₁, this e₂]
    intro e
    have hzero : e.comp hT.extClass rfl = 0 := by
      have : Subsingleton (Ext (ModuleCat.of S (S ⧸ J)) T.X₁ (d + 1 + 1)) := hExt J
      exact Subsingleton.elim _ _
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of S (S ⧸ J)) hT e rfl hzero
    have hx₂0 : x₂ = 0 := Ext.eq_zero_of_injective x₂
    rw [← hx₂, hx₂0, Ext.zero_comp]

lemma subsingleton_ext_of_subsingleton {S : Type u} [CommRing S] (X Y : ModuleCat.{u} S)
    [Subsingleton X] (i : ℕ) : Subsingleton (Ext X Y i) := by
  refine ⟨fun e₁ e₂ => ?_⟩
  suffices ∀ e : Ext X Y i, e = 0 by rw [this e₁, this e₂]
  intro e
  have hid : (𝟙 X : X ⟶ X) = 0 := by
    ext x
    exact Subsingleton.elim _ _
  calc
    e = (Ext.mk₀ (𝟙 X)).comp e (zero_add i) := (Ext.mk₀_id_comp e).symm
    _ = (Ext.mk₀ (0 : X ⟶ X)).comp e (zero_add i) := by rw [hid]
    _ = 0 := by simp [Ext.mk₀_zero, Ext.zero_comp]

lemma prod_maximalSpectrum_le_jacobson {S : Type u} [CommRing S] [Finite (MaximalSpectrum S)] :
    let _ := Fintype.ofFinite (MaximalSpectrum S)
    (∏ m : MaximalSpectrum S, m.1) ≤ Ideal.jacobson (⊥ : Ideal S) := by
  classical
  let _ := Fintype.ofFinite (MaximalSpectrum S)
  rw [Ideal.jacobson, le_sInf_iff]
  rintro M ⟨_, hM⟩
  have hmem : (⟨M, hM⟩ : MaximalSpectrum S) ∈ (Finset.univ : Finset (MaximalSpectrum S)) :=
    Finset.mem_univ _
  have hprod : ∀ (s : Finset (MaximalSpectrum S)) (m : MaximalSpectrum S),
      m ∈ s → (∏ k ∈ s, k.1) ≤ m.1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro m hm; simp at hm
    | @insert a s ha ih =>
      intro m hm
      rw [Finset.prod_insert ha]
      rcases Finset.mem_insert.mp hm with rfl | hms
      · exact (Ideal.mul_le_left : m.1 * (∏ k ∈ s, k.1) ≤ m.1)
      · exact (Ideal.mul_le_right : a.1 * (∏ k ∈ s, k.1) ≤ ∏ k ∈ s, k.1).trans (ih m hms)
  exact hprod Finset.univ ⟨M, hM⟩ hmem

lemma isPrime_prod_le {S : Type u} [CommRing S] {P : Ideal S} (hP : P.IsPrime)
    {ι : Type*} (s : Finset ι) (f : ι → Ideal S) (h : (∏ i ∈ s, f i) ≤ P) :
    ∃ i ∈ s, f i ≤ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top, top_le_iff] at h
    exact absurd h hP.ne_top
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hP.mul_le.mp h with haP | hsP
    · exact ⟨a, Finset.mem_insert_self _ _, haP⟩
    · obtain ⟨i, hi, hiP⟩ := ih hsP
      exact ⟨i, Finset.mem_insert_of_mem hi, hiP⟩

lemma hasInjectiveDimensionLE_of_semilocal_ext_maximal {S : Type u} [CommRing S]
    [IsNoetherianRing S] [Finite (MaximalSpectrum S)] (E : ModuleCat.{u} S)
    [Module.Finite S E] (d : ℕ)
    (hMax : ∀ (M : Ideal S) [M.IsMaximal] (i : ℕ), d + 1 ≤ i →
      Subsingleton (Ext (ModuleCat.of S (S ⧸ M)) E i)) :
    HasInjectiveDimensionLE E d := by
  apply hasInjectiveDimensionLE_of_forall_ideal_ext d S E
  intro J0
  by_contra hnot
  let bad : Set (Ideal S) :=
    {J | ∃ i : ℕ, d + 1 ≤ i ∧ ¬ Subsingleton (Ext (ModuleCat.of S (S ⧸ J)) E i)}
  have hne : bad.Nonempty := ⟨J0, d + 1, le_rfl, hnot⟩
  obtain ⟨J, hJbad, hJmax⟩ := WellFounded.has_min (inferInstance : IsNoetherian S S).wf bad hne
  change Ideal S at J
  have hmax : ∀ K : Ideal S, J < K → ∀ i ≥ d + 1,
      Subsingleton (Ext (ModuleCat.of S (S ⧸ K)) E i) := by
    intro K hJK i hi
    by_contra hK
    exact hJmax K ⟨i, hi, hK⟩ hJK
  have hJne_top : J ≠ ⊤ := by
    intro htop
    subst htop
    obtain ⟨i, hi, hnoti⟩ := hJbad
    have : Subsingleton (S ⧸ (⊤ : Ideal S)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    exact hnoti (subsingleton_ext_of_subsingleton (ModuleCat.of S (S ⧸ (⊤ : Ideal S))) E i)
  have hJprime : Ideal.IsPrime J := by
    refine ⟨hJne_top, fun {a b} hab => ?_⟩
    by_contra hneither
    rw [not_or] at hneither
    rcases hneither with ⟨ha, hb⟩
    let K₁ : Ideal S := J.colon (Ideal.span {a})
    let K₂ : Ideal S := J ⊔ Ideal.span {a}
    have hJK₁ : J < K₁ := by
      refine lt_of_le_of_ne (fun x hx => ?_) (fun heq => ?_)
      · rw [Submodule.mem_colon_span_singleton, smul_eq_mul]
        exact J.mul_mem_right a hx
      · have hbK₁ : b ∈ K₁ := by
          rw [Submodule.mem_colon_span_singleton, smul_eq_mul, mul_comm]
          exact hab
        rw [← heq] at hbK₁
        exact hb hbK₁
    have hJK₂ : J < K₂ := by
      refine lt_of_le_of_ne le_sup_left (fun heq => ?_)
      have haK₂ : a ∈ K₂ := Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
      rw [← heq] at haK₂
      exact ha haK₂
    let f_lin : (S ⧸ K₁) →ₗ[S] (S ⧸ J) :=
      Submodule.liftQ K₁ ((Submodule.mkQ J).comp (LinearMap.lsmul S S a)) (by
        intro x hx
        rw [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
          LinearMap.lsmul_apply, smul_eq_mul, Submodule.Quotient.mk_eq_zero, mul_comm]
        exact (Submodule.mem_colon_span_singleton.mp hx))
    let g_lin : (S ⧸ J) →ₗ[S] (S ⧸ K₂) :=
      Submodule.factor (le_sup_left : J ≤ K₂)
    let sc : ShortComplex (ModuleCat.{u} S) :=
      ShortComplex.mk (ModuleCat.ofHom f_lin) (ModuleCat.ofHom g_lin) (by
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun x => ?_
        induction x using Quotient.inductionOn' with | _ r =>
        change g_lin (f_lin (Submodule.Quotient.mk r)) = 0
        change Submodule.Quotient.mk (p := K₂) (a * r) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩))
    have hsc : sc.ShortExact := by
      apply ModuleCat.shortComplex_shortExact
      · intro x
        induction x using Quotient.inductionOn' with | _ r =>
        change g_lin (Submodule.Quotient.mk r) = 0 ↔
          ∃ y, f_lin y = Submodule.Quotient.mk r
        constructor
        · intro hr
          change Submodule.Quotient.mk (p := K₂) r = 0 at hr
          rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at hr
          obtain ⟨j, hj, s, hs, hjs⟩ := hr
          rw [Ideal.mem_span_singleton] at hs
          obtain ⟨t, rfl⟩ := hs
          refine ⟨Submodule.Quotient.mk t, ?_⟩
          change Submodule.Quotient.mk (p := J) (a * t) = Submodule.Quotient.mk r
          rw [Submodule.Quotient.eq, ← hjs]
          have : a * t - (j + a * t) = -j := by ring
          rw [this]
          exact J.neg_mem hj
        · rintro ⟨y, hy⟩
          induction y using Quotient.inductionOn' with | _ t =>
          have hy' : Submodule.Quotient.mk (p := J) (a * t) = Submodule.Quotient.mk r := hy
          rw [Submodule.Quotient.eq] at hy'
          change Submodule.Quotient.mk (p := K₂) r = 0
          rw [Submodule.Quotient.mk_eq_zero]
          have : r = (r - a * t) + a * t := by ring
          rw [this]
          exact K₂.add_mem (Ideal.mem_sup_left (J.neg_mem hy' |> fun h => by simpa using h))
            (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨t, rfl⟩))
      · intro y₁ y₂ hy
        induction y₁ using Quotient.inductionOn' with | _ t₁ =>
        induction y₂ using Quotient.inductionOn' with | _ t₂ =>
        change Submodule.Quotient.mk (p := J) (a * t₁) = Submodule.Quotient.mk (a * t₂) at hy
        rw [Submodule.Quotient.eq] at hy
        change Submodule.Quotient.mk (p := K₁) t₁ = Submodule.Quotient.mk t₂
        rw [Submodule.Quotient.eq, Submodule.mem_colon_span_singleton, smul_eq_mul]
        have : (t₁ - t₂) * a = a * t₁ - a * t₂ := by ring
        rw [this]
        exact hy
      · intro z
        induction z using Quotient.inductionOn' with | _ r =>
        exact ⟨Submodule.Quotient.mk r, rfl⟩
    obtain ⟨i, hi, hnoti⟩ := hJbad
    have hK₁ : Subsingleton (Ext sc.X₁ E i) := hmax K₁ hJK₁ i hi
    have hK₂ : Subsingleton (Ext sc.X₃ E i) := hmax K₂ hJK₂ i hi
    apply hnoti
    refine ⟨fun e₁ e₂ => ?_⟩
    suffices ∀ e : Ext sc.X₂ E i, e = 0 by rw [this e₁, this e₂]
    intro e
    have hf : (Ext.mk₀ sc.f).comp e (zero_add i) = 0 := Subsingleton.elim _ _
    obtain ⟨e', he'⟩ := Ext.contravariant_sequence_exact₂ hsc E e hf
    have he'0 : e' = 0 := Subsingleton.elim _ _
    rw [← he', he'0, Ext.comp_zero]
  have hJnotMax : ¬ Ideal.IsMaximal J := by
    intro hM
    obtain ⟨i, hi, hnoti⟩ := hJbad
    exact hnoti (@hMax J hM i hi)
  have hJac_not_le : ¬ Ideal.jacobson (⊥ : Ideal S) ≤ J := by
    intro hle
    classical
    let _ := Fintype.ofFinite (MaximalSpectrum S)
    have hprod : (∏ m : MaximalSpectrum S, m.1) ≤ J :=
      prod_maximalSpectrum_le_jacobson.trans hle
    obtain ⟨m, _, hmJ⟩ := isPrime_prod_le hJprime Finset.univ (fun m : MaximalSpectrum S => m.1) hprod
    have heq : J = m.1 := (m.2.eq_of_le hJne_top hmJ).symm
    exact hJnotMax (heq ▸ m.2)
  rw [SetLike.not_le_iff_exists] at hJac_not_le
  obtain ⟨x, hxJac, hxJ⟩ := hJac_not_le
  let K : Ideal S := J ⊔ Ideal.span {x}
  have hJK : J < K := lt_of_le_of_ne le_sup_left fun heq =>
    hxJ (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))
  let f_lin : (S ⧸ J) →ₗ[S] (S ⧸ J) := x • LinearMap.id
  let g_lin : (S ⧸ J) →ₗ[S] (S ⧸ K) := Submodule.factor (le_sup_left : J ≤ K)
  let sc : ShortComplex (ModuleCat.{u} S) :=
    ShortComplex.mk (ModuleCat.ofHom f_lin) (ModuleCat.ofHom g_lin) (by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun z => ?_
      induction z using Quotient.inductionOn' with | _ r =>
      change Submodule.Quotient.mk (p := K) (x * r) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩))
  have hsc : sc.ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · intro z
      induction z using Quotient.inductionOn' with | _ r =>
      change g_lin (Submodule.Quotient.mk r) = 0 ↔ ∃ y, f_lin y = Submodule.Quotient.mk r
      constructor
      · intro hr
        change Submodule.Quotient.mk (p := K) r = 0 at hr
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at hr
        obtain ⟨j, hj, s, hs, hjs⟩ := hr
        rw [Ideal.mem_span_singleton] at hs
        obtain ⟨t, rfl⟩ := hs
        refine ⟨Submodule.Quotient.mk t, ?_⟩
        change Submodule.Quotient.mk (p := J) (x * t) = Submodule.Quotient.mk r
        rw [Submodule.Quotient.eq, ← hjs]
        have : x * t - (j + x * t) = -j := by ring
        rw [this]
        exact J.neg_mem hj
      · rintro ⟨y, hy⟩
        induction y using Quotient.inductionOn' with | _ t =>
        have hy' : Submodule.Quotient.mk (p := J) (x * t) = Submodule.Quotient.mk r := hy
        rw [Submodule.Quotient.eq] at hy'
        change Submodule.Quotient.mk (p := K) r = 0
        rw [Submodule.Quotient.mk_eq_zero]
        have : r = (r - x * t) + x * t := by ring
        rw [this]
        exact K.add_mem (Ideal.mem_sup_left (J.neg_mem hy' |> fun h => by simpa using h))
          (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨t, rfl⟩))
    · intro y₁ y₂ hy
      induction y₁ using Quotient.inductionOn' with | _ t₁ =>
      induction y₂ using Quotient.inductionOn' with | _ t₂ =>
      change Submodule.Quotient.mk (p := J) (x * t₁) = Submodule.Quotient.mk (x * t₂) at hy
      rw [Submodule.Quotient.eq] at hy
      change Submodule.Quotient.mk (p := J) t₁ = Submodule.Quotient.mk t₂
      rw [Submodule.Quotient.eq]
      have hmul : x * (t₁ - t₂) ∈ J := by simpa [mul_sub] using hy
      rcases hJprime.mem_or_mem hmul with hx' | ht'
      · exact absurd hx' hxJ
      · exact ht'
    · intro z
      induction z using Quotient.inductionOn' with | _ r =>
      exact ⟨Submodule.Quotient.mk r, rfl⟩
  obtain ⟨i, hi, hnoti⟩ := hJbad
  have hK : Subsingleton (Ext sc.X₃ E (1 + i)) := hmax K hJK (1 + i) (by omega)
  have : Module.Finite S (Ext (ModuleCat.of S (S ⧸ J)) E i) :=
    ModuleCat.finite_ext S (ModuleCat.of S (S ⧸ J)) E i
  have hle : (⊤ : Submodule S (Ext (ModuleCat.of S (S ⧸ J)) E i)) ≤
      (Ideal.span {x}) • (⊤ : Submodule S (Ext (ModuleCat.of S (S ⧸ J)) E i)) := by
    intro e _
    have hzero : hsc.extClass.comp e (rfl : 1 + i = 1 + i) = 0 := Subsingleton.elim _ _
    obtain ⟨e', he'⟩ := Ext.contravariant_sequence_exact₁ hsc E e rfl hzero
    have he'_smul : (Ext.mk₀ sc.f).comp e' (zero_add i) = x • e' := by
      have hf : sc.f = x • 𝟙 (ModuleCat.of S (S ⧸ J)) := by
        apply ModuleCat.hom_ext
        ext
        rfl
      rw [hf, Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]
    rw [← he', he'_smul]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) trivial
  have hbot : (⊤ : Submodule S (Ext (ModuleCat.of S (S ⧸ J)) E i)) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {x}) ⊤ Module.Finite.fg_top hle
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxJac))
  apply hnoti
  refine ⟨fun e₁ e₂ => ?_⟩
  have he₁ : e₁ ∈ (⊥ : Submodule S (Ext (ModuleCat.of S (S ⧸ J)) E i)) := hbot ▸ trivial
  have he₂ : e₂ ∈ (⊥ : Submodule S (Ext (ModuleCat.of S (S ⧸ J)) E i)) := hbot ▸ trivial
  rw [Submodule.mem_bot] at he₁ he₂
  rw [he₁, he₂]

def homBaseChange {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B']
    (M : Type u) [AddCommGroup M] [Module B M] :
    B' ⊗[B] (M →ₗ[B] B) →ₗ[B'] (B' ⊗[B] M →ₗ[B'] B') :=
  AlgebraTensorModule.lift
    { toFun b' :=
        { toFun f := b' • ((AlgebraTensorModule.rid B B' B').toLinearMap.comp (f.baseChange B'))
          map_add' f₁ f₂ := by
            apply LinearMap.ext
            intro x
            induction x using TensorProduct.induction_on with
            | zero => simp
            | tmul b'' m =>
              simp only [LinearMap.smul_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
                Function.comp_apply, LinearMap.baseChange_tmul, LinearMap.add_apply, map_add,
                AlgebraTensorModule.rid_tmul, Algebra.smul_def]
              ring
            | add x y hx hy =>
              simp only [map_add] at hx hy ⊢
              rw [hx, hy]
          map_smul' r f := by
            apply LinearMap.ext
            intro x
            induction x using TensorProduct.induction_on with
            | zero => simp
            | tmul b'' m =>
              simp only [LinearMap.smul_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
                Function.comp_apply, LinearMap.baseChange_tmul, smul_eq_mul, RingHom.id_apply,
                map_mul, AlgebraTensorModule.rid_tmul, smul_eq_mul, Algebra.smul_def]
              ring
            | add x y hx hy =>
              simp only [map_add] at hx hy ⊢
              rw [hx, hy] }
      map_add' b₁ b₂ := by
        apply LinearMap.ext; intro f
        apply LinearMap.ext; intro x
        simp [add_smul]
      map_smul' r b' := by
        apply LinearMap.ext; intro f
        apply LinearMap.ext; intro x
        simp [mul_smul] }

lemma homBaseChange_tmul {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B']
    (M : Type u) [AddCommGroup M] [Module B M] (b' b'' : B') (f : M →ₗ[B] B) (m : M) :
    homBaseChange M (b' ⊗ₜ[B] f) (b'' ⊗ₜ[B] m) = b' * (b'' * algebraMap B B' (f m)) := by
  simp only [homBaseChange, AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.baseChange_tmul, AlgebraTensorModule.rid_tmul, Algebra.smul_def,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

lemma homBaseChange_naturality {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B']
    {M N : Type u} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (g : M →ₗ[B] N) (u : B' ⊗[B] (N →ₗ[B] B)) :
    homBaseChange M (LinearMap.lTensor B' (LinearMap.lcomp B B g) u) =
      (homBaseChange N u).comp (g.baseChange B') := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul b' f =>
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b'' m => simp [homBaseChange_tmul]
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [hx, hy]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy, LinearMap.add_comp]

lemma homBaseChange_bijective_fin {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B']
    (n : ℕ) : Function.Bijective (homBaseChange (B := B) (B' := B') (Fin n → B)) := by
  let inv : (B' ⊗[B] (Fin n → B) →ₗ[B'] B') →ₗ[B'] (B' ⊗[B] ((Fin n → B) →ₗ[B] B)) :=
    { toFun φ := ∑ i : Fin n, φ (1 ⊗ₜ[B] Pi.single i 1) ⊗ₜ[B] LinearMap.proj i
      map_add' φ₁ φ₂ := by
        simp only [LinearMap.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' c φ := by
        simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
          TensorProduct.smul_tmul'] }
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun u => ?_, fun φ => ?_⟩
  · induction u using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul b' f =>
      simp only [inv, LinearMap.coe_mk, AddHom.coe_mk, homBaseChange_tmul, one_mul]
      have hf : f = ∑ i : Fin n, f (Pi.single i 1) • LinearMap.proj i := by
        apply LinearMap.ext
        intro v
        calc
          f v = f (∑ i : Fin n, v i • Pi.single i 1) := by
            congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]
          _ = ∑ i : Fin n, v i * f (Pi.single i 1) := by
            simp [map_sum, map_smul, smul_eq_mul]
          _ = ∑ i : Fin n, f (Pi.single i 1) * v i := by
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
          _ = (∑ i : Fin n, f (Pi.single i 1) • LinearMap.proj i) v := by
            simp [LinearMap.coe_sum, Finset.sum_apply, smul_eq_mul]
      conv_rhs => rw [hf, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm b', ← Algebra.smul_def, TensorProduct.smul_tmul]
    | add x y hx hy => simp [map_add, hx, hy]
  · apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b' v =>
      simp only [inv, LinearMap.coe_mk, AddHom.coe_mk, map_sum, LinearMap.sum_apply,
        homBaseChange_tmul, LinearMap.proj_apply]
      have hv : v = ∑ i : Fin n, v i • Pi.single i 1 := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv, TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        φ (1 ⊗ₜ[B] Pi.single i 1) * (b' * algebraMap B B' (v i))
            = (b' * algebraMap B B' (v i)) • φ (1 ⊗ₜ[B] Pi.single i 1) := by
              rw [smul_eq_mul, mul_comm]
        _ = φ ((b' * algebraMap B B' (v i)) • (1 ⊗ₜ[B] Pi.single i 1)) := (map_smul _ _ _).symm
        _ = φ ((algebraMap B B' (v i) * b') ⊗ₜ[B] Pi.single i 1) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm b']
        _ = φ (b' ⊗ₜ[B] (v i • Pi.single i 1)) := by
            rw [← Algebra.smul_def, TensorProduct.smul_tmul]
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [hx, hy]

lemma homBaseChange_surjective_of_finite {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B']
    [IsNoetherianRing B] [Module.Flat B B'] (K : Type u) [AddCommGroup K] [Module B K]
    [Module.Finite B K] :
    Function.Surjective (homBaseChange (B := B) (B' := B') K) := by
  obtain ⟨a, f₁, hf₁_surj⟩ := Module.Finite.exists_fin' B K
  have : Module.Finite B (LinearMap.ker f₁) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker f₁))
  obtain ⟨b, g, hg_surj⟩ := Module.Finite.exists_fin' B (LinearMap.ker f₁)
  let f₂ : (Fin b → B) →ₗ[B] (Fin a → B) := (LinearMap.ker f₁).subtype.comp g
  have hf_exact : LinearMap.ker f₁ = LinearMap.range f₂ := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hg_surj ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      exact (g y).2
  have hf_exact' : Function.Exact (LinearMap.lcomp B B f₁) (LinearMap.lcomp B B f₂) := by
    intro φ
    constructor
    · intro hφ
      have hker : LinearMap.range f₂ ≤ LinearMap.ker φ := by
        rintro _ ⟨y, rfl⟩
        exact congrArg (fun ψ => ψ y) hφ
      have hker' : LinearMap.ker f₁ ≤ LinearMap.ker φ :=
        (hf_exact.symm ▸ hker)
      let ψ : K →ₗ[B] B :=
        (Submodule.liftQ (LinearMap.ker f₁) φ hker').comp
          (f₁.quotKerEquivOfSurjective hf₁_surj).symm.toLinearMap
      refine ⟨ψ, ?_⟩
      apply LinearMap.ext
      intro x
      change Submodule.liftQ (LinearMap.ker f₁) φ hker'
          ((f₁.quotKerEquivOfSurjective hf₁_surj).symm (f₁ x)) = φ x
      have hq : (f₁.quotKerEquivOfSurjective hf₁_surj).symm (f₁ x) = Submodule.Quotient.mk x := by
        apply (f₁.quotKerEquivOfSurjective hf₁_surj).injective
        simp
      rw [hq, Submodule.liftQ_apply]
    · rintro ⟨ψ, rfl⟩
      apply LinearMap.ext
      intro y
      change ψ (f₁ (f₂ y)) = 0
      have hmem : f₂ y ∈ LinearMap.range f₂ := ⟨y, rfl⟩
      rw [← hf_exact] at hmem
      exact (congrArg ψ hmem).trans (map_zero ψ)
  have hB'_exact : Function.Exact
      (LinearMap.lTensor B' (LinearMap.lcomp B B f₁))
      (LinearMap.lTensor B' (LinearMap.lcomp B B f₂)) :=
    Module.Flat.lTensor_exact B' hf_exact'
  intro φ
  let ψ : B' ⊗[B] (Fin a → B) →ₗ[B'] B' := φ.comp (f₁.baseChange B')
  obtain ⟨u, hu⟩ := (homBaseChange_bijective_fin (B := B) (B' := B') a).2 ψ
  have hu2 : LinearMap.lTensor B' (LinearMap.lcomp B B f₂) u = 0 := by
    apply (homBaseChange_bijective_fin (B := B) (B' := B') b).1
    rw [map_zero, homBaseChange_naturality f₂ u, hu]
    apply LinearMap.ext
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b' v =>
      change φ ((f₁.baseChange B') ((f₂.baseChange B') (b' ⊗ₜ v))) = 0
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
      have h0 : f₁ (f₂ v) = 0 := by
        have hmem : f₂ v ∈ LinearMap.range f₂ := ⟨v, rfl⟩
        rw [← hf_exact] at hmem
        exact hmem
      rw [h0, TensorProduct.tmul_zero, map_zero]
    | add x y hx hy =>
      simp only [LinearMap.comp_apply, map_add] at hx hy ⊢
      rw [hx, hy]
  obtain ⟨v, hv⟩ := (hB'_exact u).mp hu2
  refine ⟨v, ?_⟩
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b' k =>
    obtain ⟨w, rfl⟩ := hf₁_surj k
    have h1 : homBaseChange K v (b' ⊗ₜ f₁ w) =
        (homBaseChange K v).comp (f₁.baseChange B') (b' ⊗ₜ w) := by
      simp [LinearMap.baseChange_tmul]
    rw [h1, ← homBaseChange_naturality f₁ v, hv, hu]
    simp [ψ, LinearMap.baseChange_tmul]
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    rw [hx, hy]

lemma subsingleton_ext_baseChange_of_flat :
    ∀ (k : ℕ) {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B']
      [IsNoetherianRing B] [Module.Flat B B']
      (N : Type u) [AddCommGroup N] [Module B N] [Module.Finite B N],
      Subsingleton (Ext (ModuleCat.of B N) (ModuleCat.of B B) (k + 1)) →
      Subsingleton (Ext (ModuleCat.of B' (B' ⊗[B] N)) (ModuleCat.of B' B') (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro B B' _ _ _ _ _ N _ _ _ hExt
    obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' B N
    let sc : ShortComplex (ModuleCat.{u} B) := p.shortComplexKer
    have hsc : sc.ShortExact := LinearMap.shortExact_shortComplexKer hp
    let K := LinearMap.ker p
    have hKfin : Module.Finite B K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    let inc : K →ₗ[B] (Fin m → B) := K.subtype
    have hsurjB : Function.Surjective (LinearMap.lcomp B B inc) := by
      intro g
      have hex : hsc.extClass.comp (Ext.mk₀ (ModuleCat.ofHom g)) (add_zero 1) = 0 :=
        Subsingleton.elim _ _
      obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hsc (ModuleCat.of B B)
        (Ext.mk₀ (ModuleCat.ofHom g)) (add_zero 1) hex
      obtain ⟨f', rfl⟩ := Ext.homEquiv₀.symm.surjective x₂
      refine ⟨f'.hom, ?_⟩
      have hcomp : sc.f ≫ f' = ModuleCat.ofHom g := by
        apply (Ext.mk₀_bijective sc.X₁ (ModuleCat.of B B)).injective
        simpa [Ext.mk₀_comp_mk₀] using hx₂
      exact congrArg ConcreteCategory.hom hcomp
    have hsurjB' : Function.Surjective (LinearMap.lcomp B' B' (inc.baseChange B')) := by
      intro φ
      obtain ⟨u, hu⟩ := homBaseChange_surjective_of_finite (B := B) (B' := B') K φ
      have hsurj_comp : Function.Surjective
          (LinearMap.lTensor B' (LinearMap.lcomp B B inc)) :=
        LinearMap.lTensor_surjective B' hsurjB
      obtain ⟨w, hw⟩ := hsurj_comp u
      refine ⟨homBaseChange (Fin m → B) w, ?_⟩
      change (homBaseChange (Fin m → B) w).comp (inc.baseChange B') = φ
      rw [← homBaseChange_naturality inc w, hw, hu]
    let sc' : ShortComplex (ModuleCat.{u} B') :=
      ShortComplex.mk (ModuleCat.ofHom (inc.baseChange B')) (ModuleCat.ofHom (p.baseChange B'))
        (by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul b' y => simp [inc, LinearMap.baseChange_tmul]
          | add x y hx hy =>
            simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
              Function.comp_apply, map_add] at hx hy ⊢
            rw [hx, hy])
    have hsc' : sc'.ShortExact := by
      apply ModuleCat.shortComplex_shortExact
      · exact Module.Flat.lTensor_exact B' p.exact_subtype_ker_map
      · exact Module.Flat.lTensor_preserves_injective_linearMap inc K.injective_subtype
      · exact LinearMap.lTensor_surjective B' hp
    have hF_proj : Projective sc'.X₂ :=
      ModuleCat.projective_of_free ((Pi.basisFun B (Fin m)).baseChange B')
    refine ⟨fun e₁ e₂ => ?_⟩
    suffices ∀ e : Ext sc'.X₃ (ModuleCat.of B' B') 1, e = 0 by rw [this e₁, this e₂]
    intro e
    have hzero : (Ext.mk₀ sc'.g).comp e (zero_add 1) = 0 := Ext.eq_zero_of_projective _
    obtain ⟨e₁, he₁⟩ := Ext.contravariant_sequence_exact₃ hsc' (ModuleCat.of B' B') e hzero
      (add_zero 1)
    obtain ⟨g₀, rfl⟩ := (Ext.mk₀_bijective sc'.X₁ (ModuleCat.of B' B')).2 e₁
    obtain ⟨f₀, hf₀⟩ := hsurjB' g₀.hom
    have hf₀' : (Ext.mk₀ sc'.f).comp (Ext.mk₀ (ModuleCat.ofHom f₀)) (zero_add 0) = Ext.mk₀ g₀ := by
      rw [Ext.mk₀_comp_mk₀]
      congr 1
      apply ModuleCat.hom_ext
      exact hf₀
    rw [← he₁, ← hf₀', hsc'.extClass_comp_assoc]
  | succ k ih =>
    intro B B' _ _ _ _ _ N _ _ _ hExt
    obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' B N
    let sc : ShortComplex (ModuleCat.{u} B) := p.shortComplexKer
    have hsc : sc.ShortExact := LinearMap.shortExact_shortComplexKer hp
    let K := LinearMap.ker p
    have hKfin : Module.Finite B K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    let inc : K →ₗ[B] (Fin m → B) := K.subtype
    have hExtK : Subsingleton (Ext (ModuleCat.of B K) (ModuleCat.of B B) (k + 1)) := by
      refine ⟨fun e₁ e₂ => ?_⟩
      suffices ∀ e : Ext sc.X₁ (ModuleCat.of B B) (k + 1), e = 0 by rw [this e₁, this e₂]
      intro e
      have hzero : hsc.extClass.comp e (add_comm 1 (k + 1)) = 0 := Subsingleton.elim _ _
      obtain ⟨e₂, he₂⟩ := Ext.contravariant_sequence_exact₁ hsc (ModuleCat.of B B) e
        (add_comm 1 (k + 1)) hzero
      have he₂0 : e₂ = 0 := Ext.eq_zero_of_projective e₂
      rw [← he₂, he₂0, Ext.comp_zero]
    have hExtK' : Subsingleton (Ext (ModuleCat.of B' (B' ⊗[B] K)) (ModuleCat.of B' B') (k + 1)) :=
      ih K hExtK
    let sc' : ShortComplex (ModuleCat.{u} B') :=
      ShortComplex.mk (ModuleCat.ofHom (inc.baseChange B')) (ModuleCat.ofHom (p.baseChange B'))
        (by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul b' y => simp [inc, LinearMap.baseChange_tmul]
          | add x y hx hy =>
            simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
              Function.comp_apply, map_add] at hx hy ⊢
            rw [hx, hy])
    have hsc' : sc'.ShortExact := by
      apply ModuleCat.shortComplex_shortExact
      · exact Module.Flat.lTensor_exact B' p.exact_subtype_ker_map
      · exact Module.Flat.lTensor_preserves_injective_linearMap inc K.injective_subtype
      · exact LinearMap.lTensor_surjective B' hp
    have hF_proj : Projective sc'.X₂ :=
      ModuleCat.projective_of_free ((Pi.basisFun B (Fin m)).baseChange B')
    refine ⟨fun e₁ e₂ => ?_⟩
    suffices ∀ e : Ext sc'.X₃ (ModuleCat.of B' B') (k + 2), e = 0 by rw [this e₁, this e₂]
    intro e
    have hzero : (Ext.mk₀ sc'.g).comp e (zero_add (k + 2)) = 0 := Ext.eq_zero_of_projective _
    obtain ⟨e₁, he₁⟩ := Ext.contravariant_sequence_exact₃ hsc' (ModuleCat.of B' B') e hzero
      (add_comm 1 (k + 1))
    have he₁0 : e₁ = 0 := Subsingleton.elim _ _
    rw [← he₁, he₁0, Ext.comp_zero]

lemma localizedModule_self_hasInjectiveDimensionLE_iff {S : Type u} [CommRing S]
    (M : Submonoid S) (n : ℕ) :
    HasInjectiveDimensionLE (ModuleCat.of (Localization M) (Localization M)) n ↔
      HasInjectiveDimensionLE ((ModuleCat.of S S).localizedModule M) n := by
  let _ : Small.{u} (Localization M) := small_of_surjective Localization.mkHom_surjective
  let f : S →ₗ[S] Localization M := Algebra.linearMap S (Localization M)
  have hf : IsLocalizedModule M f := inferInstance
  let g : S →ₗ[S] ((ModuleCat.of S S).localizedModule M) :=
    (ModuleCat.of S S).localizedModuleMkLinearMap M
  have hg : IsLocalizedModule M g := ModuleCat.localizedModule_isLocalizedModule _ _
  let toLoc : Localization M →ₗ[Localization M] ((ModuleCat.of S S).localizedModule M) :=
    IsLocalizedModule.mapExtendScalars M f g (Localization M) LinearMap.id
  let ofLoc : ((ModuleCat.of S S).localizedModule M) →ₗ[Localization M] Localization M :=
    IsLocalizedModule.mapExtendScalars M g f (Localization M) LinearMap.id
  have hleft : Function.LeftInverse ofLoc toLoc := by
    intro x
    have hcomp : ((ofLoc.restrictScalars S).comp (toLoc.restrictScalars S)).comp f = f := by
      apply LinearMap.ext; intro s
      simp [ofLoc, toLoc]
    have hlin : (ofLoc.restrictScalars S).comp (toLoc.restrictScalars S) =
        (LinearMap.id : Localization M →ₗ[Localization M] Localization M).restrictScalars S :=
      IsLocalizedModule.linearMap_ext M f f hcomp
    exact LinearMap.congr_fun hlin x
  have hright : Function.RightInverse ofLoc toLoc := by
    intro y
    have hcomp : ((toLoc.restrictScalars S).comp (ofLoc.restrictScalars S)).comp g = g := by
      apply LinearMap.ext; intro s
      simp [ofLoc, toLoc]
    have hlin : (toLoc.restrictScalars S).comp (ofLoc.restrictScalars S) =
        (LinearMap.id : ((ModuleCat.of S S).localizedModule M) →ₗ[Localization M]
          ((ModuleCat.of S S).localizedModule M)).restrictScalars S :=
      IsLocalizedModule.linearMap_ext M g g hcomp
    exact LinearMap.congr_fun hlin y
  let e : Localization M ≃ₗ[Localization M] ((ModuleCat.of S S).localizedModule M) :=
    LinearEquiv.ofLinearMap toLoc ofLoc
      (LinearMap.ext hright) (LinearMap.ext hleft)
  exact (ModuleCat.hasInjectiveDimensionLE_iff_of_linearEquiv.{u, u} e.symm n).symm

universe u

abbrev TSZ (k : Type u) [Field k] : Type u := TrivSqZeroExt k (Fin 2 → k)

structure KMod (k : Type u) : Type u where
  mk :: val : k

instance (k : Type u) [Add k] : Add (KMod k) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance (k : Type u) [Zero k] : Zero (KMod k) := ⟨⟨0⟩⟩
instance (k : Type u) [Neg k] : Neg (KMod k) := ⟨fun x => ⟨-x.val⟩⟩

instance (k : Type u) [Field k] : AddCommGroup (KMod k) where
  add_assoc x y z := congrArg KMod.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg KMod.mk (zero_add x.val)
  add_zero x := congrArg KMod.mk (add_zero x.val)
  neg_add_cancel x := congrArg KMod.mk (neg_add_cancel x.val)
  add_comm x y := congrArg KMod.mk (add_comm x.val y.val)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance (k : Type u) [Field k] : Module k (KMod k) where
  smul a x := ⟨a * x.val⟩
  one_smul x := congrArg KMod.mk (one_mul x.val)
  mul_smul a b x := congrArg KMod.mk (mul_assoc a b x.val)
  smul_zero a := congrArg KMod.mk (mul_zero a)
  smul_add a x y := congrArg KMod.mk (mul_add a x.val y.val)
  add_smul a b x := congrArg KMod.mk (add_mul a b x.val)
  zero_smul x := congrArg KMod.mk (zero_mul x.val)

def fstTSZ (k : Type u) [Field k] : TSZ k →+* k :=
  { toFun x := x.fst
    map_one' := rfl
    map_mul' _ _ := rfl
    map_zero' := rfl
    map_add' _ _ := rfl }

instance (k : Type u) [Field k] : Module (TSZ k) (KMod k) :=
  Module.compHom (KMod k) (fstTSZ k)

instance (k : Type u) [Field k] : IsScalarTower k (TSZ k) (KMod k) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

def eTSZ_equiv (k : Type u) [Field k] : TSZ k ≃ₗ[k] (Fin 3 → k) :=
  { toFun x := fun i => if i.1 = 0 then x.fst else if i.1 = 1 then x.snd ⟨0, by decide⟩
      else x.snd ⟨1, by decide⟩
    invFun v := ⟨v ⟨0, by decide⟩,
      fun i => if i.1 = 0 then v ⟨1, by decide⟩ else v ⟨2, by decide⟩⟩
    map_add' x y := by
      funext i
      dsimp only [Pi.add_apply]
      change (if i.1 = 0 then x.fst + y.fst
        else if i.1 = 1 then x.snd ⟨0, by decide⟩ + y.snd ⟨0, by decide⟩
        else x.snd ⟨1, by decide⟩ + y.snd ⟨1, by decide⟩) =
        (if i.1 = 0 then x.fst else if i.1 = 1 then x.snd ⟨0, by decide⟩
          else x.snd ⟨1, by decide⟩) +
        (if i.1 = 0 then y.fst else if i.1 = 1 then y.snd ⟨0, by decide⟩
          else y.snd ⟨1, by decide⟩)
      split_ifs <;> rfl
    map_smul' a x := by
      funext i
      dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
      change (if i.1 = 0 then a * x.fst
        else if i.1 = 1 then a * x.snd ⟨0, by decide⟩
        else a * x.snd ⟨1, by decide⟩) =
        a * (if i.1 = 0 then x.fst else if i.1 = 1 then x.snd ⟨0, by decide⟩
          else x.snd ⟨1, by decide⟩)
      split_ifs <;> rfl
    left_inv x := by
      apply TrivSqZeroExt.ext
      · rfl
      · funext i; fin_cases i <;> rfl
    right_inv v := by
      funext i; fin_cases i <;> rfl }

def eKModTSZ_equiv (k : Type u) [Field k] : (KMod k →ₗ[TSZ k] TSZ k) ≃ₗ[k] (Fin 2 → k) :=
  { toFun φ := fun i => (φ ⟨1⟩).snd i
    invFun v :=
      { toFun m := TrivSqZeroExt.inr fun i => m.val * v i
        map_add' m₁ m₂ := by
          apply TrivSqZeroExt.ext
          · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr, add_zero]
          · funext i
            rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inr,
              TrivSqZeroExt.snd_inr]
            dsimp only [Pi.add_apply]
            change (m₁.val + m₂.val) * v i = m₁.val * v i + m₂.val * v i
            ring
        map_smul' c m := by
          rw [RingHom.id_apply, smul_eq_mul]
          apply TrivSqZeroExt.ext
          · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, mul_zero]
          · funext i
            rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
              TrivSqZeroExt.snd_inr]
            dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              MulOpposite.smul_eq_mul_unop]
            rw [MulOpposite.unop_op, mul_zero, add_zero]
            change (c.fst * m.val) * v i = c.fst * (m.val * v i)
            ring }
    map_add' φ₁ φ₂ := by funext i; rfl
    map_smul' a φ := by
      funext i
      dsimp only [RingHom.id_apply, Pi.smul_apply]
      rw [LinearMap.smul_apply, smul_eq_mul]
      rfl
    left_inv φ := by
      apply LinearMap.ext
      intro m
      have hfst : ∀ j : Fin 2, (φ ⟨1⟩).fst * ((Pi.single j (1 : k) : Fin 2 → k) j) = 0 := by
        intro j
        let ej : Fin 2 → k := Pi.single j 1
        have hz : (TrivSqZeroExt.inr ej : TSZ k) • (⟨1⟩ : KMod k) = 0 :=
          congrArg KMod.mk (by
            change TrivSqZeroExt.fst (TrivSqZeroExt.inr ej) * 1 = 0
            rw [TrivSqZeroExt.fst_inr, zero_mul])
        have h0 := congrArg (fun z : TSZ k => z.snd j)
          ((φ.map_smul (TrivSqZeroExt.inr ej) ⟨1⟩).symm.trans (by rw [hz, map_zero]))
        simp only [smul_eq_mul] at h0 ⊢
        have h1 : TrivSqZeroExt.snd ((TrivSqZeroExt.inr ej : TSZ k) • φ ⟨1⟩) j =
            (φ ⟨1⟩).fst * ej j := by
          rw [smul_eq_mul]
          change (TrivSqZeroExt.inr ej * φ ⟨1⟩).snd j = _
          simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
            zero_smul, zero_add, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
            MulOpposite.unop_op]
          exact mul_comm _ _
        exact h1.symm.trans h0
      have hfst0 : (φ ⟨1⟩).fst = 0 := by
        have h := hfst ⟨0, by decide⟩
        rw [Pi.single_eq_same, mul_one] at h
        exact h
      have hm : m = m.val • (⟨1⟩ : KMod k) :=
        congrArg KMod.mk (mul_one m.val).symm
      calc
        _ = TrivSqZeroExt.inr fun i => m.val * (φ ⟨1⟩).snd i := rfl
        _ = algebraMap k (TSZ k) m.val • φ ⟨1⟩ := by
            rw [smul_eq_mul, TrivSqZeroExt.algebraMap_eq_inl]
            apply TrivSqZeroExt.ext
            · rw [TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
                hfst0, mul_zero]
            · funext i
              rw [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
                TrivSqZeroExt.snd_inl, smul_zero, add_zero, Pi.smul_apply, smul_eq_mul,
                mul_comm]
        _ = φ (algebraMap k (TSZ k) m.val • (⟨1⟩ : KMod k)) := (φ.map_smul _ _).symm
        _ = φ m := by
            rw [IsScalarTower.algebraMap_smul (TSZ k) m.val, ← hm]
    right_inv v := by
      funext i
      change (TrivSqZeroExt.inr fun j => (1 : k) * v j).snd i = v i
      rw [TrivSqZeroExt.snd_inr, one_mul] }

def f_TSZ_lin (k : Type u) [Field k] : (KMod k × KMod k) →ₗ[TSZ k] TSZ k :=
  { toFun p := TrivSqZeroExt.inr fun i => if i.1 = 0 then p.1.val else p.2.val
    map_add' p q := by
      apply TrivSqZeroExt.ext
      · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr, add_zero]
      · funext i
        rcases p with ⟨⟨p₁⟩, ⟨p₂⟩⟩
        rcases q with ⟨⟨q₁⟩, ⟨q₂⟩⟩
        simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr]
        change (if i.1 = 0 then p₁ + q₁ else p₂ + q₂) =
          (if i.1 = 0 then p₁ else p₂) + (if i.1 = 0 then q₁ else q₂)
        split_ifs <;> rfl
    map_smul' c p := by
      rw [RingHom.id_apply, smul_eq_mul]
      apply TrivSqZeroExt.ext
      · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, mul_zero]
      · funext i
        rcases p with ⟨⟨p₁⟩, ⟨p₂⟩⟩
        rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr]
        change (if i.1 = 0 then (c • KMod.mk p₁).val else (c • KMod.mk p₂).val) =
          (c.fst • fun i => if i.1 = 0 then p₁ else p₂) i +
            (MulOpposite.op (0 : k) • c.snd) i
        simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop]
        rw [MulOpposite.unop_op, mul_zero, add_zero]
        change (if i.1 = 0 then c.fst * p₁ else c.fst * p₂) = _
        split_ifs <;> rfl }

def g_TSZ_lin (k : Type u) [Field k] : TSZ k →ₗ[TSZ k] KMod k :=
  { toFun x := ⟨x.fst⟩
    map_add' _ _ := rfl
    map_smul' c x := by
      change KMod.mk (c.fst * x.fst) = ⟨c.fst * x.fst⟩
      rfl }

lemma f_TSZ_lin_injective (k : Type u) [Field k] : Function.Injective (f_TSZ_lin k) := by
  intro p q hpq
  have h1 := congrArg (fun z : TSZ k => z.snd ⟨0, by decide⟩) hpq
  have h2 := congrArg (fun z : TSZ k => z.snd ⟨1, by decide⟩) hpq
  dsimp [f_TSZ_lin] at h1 h2
  ext <;> [exact congrArg KMod.mk h1; exact congrArg KMod.mk h2]

lemma g_TSZ_lin_surjective (k : Type u) [Field k] : Function.Surjective (g_TSZ_lin k) := fun m =>
  ⟨TrivSqZeroExt.inl m.val, by cases m; rfl⟩

lemma fg_TSZ_lin_exact (k : Type u) [Field k] : Function.Exact (f_TSZ_lin k) (g_TSZ_lin k) := by
  intro x
  constructor
  · intro hx
    have hfst : x.fst = 0 := congrArg (fun m : KMod k => m.val) hx
    refine ⟨(⟨x.snd ⟨0, by decide⟩⟩, ⟨x.snd ⟨1, by decide⟩⟩), ?_⟩
    apply TrivSqZeroExt.ext
    · exact hfst.symm
    · funext i
      fin_cases i <;> rfl
  · rintro ⟨p, rfl⟩
    rfl

def homX2EquivK {k : Type u} [Field k] {S₀ : Type u} [CommRing S₀] [Algebra (TSZ k) S₀]
    [Algebra k S₀] [IsScalarTower k (TSZ k) S₀] [SMulCommClass S₀ k S₀]
    (r : ℕ) (e : S₀ ≃ₗ[TSZ k] (Fin r → TSZ k)) :
    ((S₀ ⊗[TSZ k] TSZ k) →ₗ[S₀] S₀) ≃ₗ[k] (Fin r × Fin 3 → k) :=
  let e1 : ((S₀ ⊗[TSZ k] TSZ k) →ₗ[S₀] S₀) ≃ₗ[k] (S₀ →ₗ[S₀] S₀) :=
    (LinearEquiv.congrLeft S₀ S₀ (AlgebraTensorModule.rid (TSZ k) S₀ S₀)).restrictScalars k
  let e2 : (S₀ →ₗ[S₀] S₀) ≃ₗ[k] S₀ :=
    (LinearMap.ringLmapEquivSelf S₀ S₀ S₀).restrictScalars k
  let e3 : S₀ ≃ₗ[k] (Fin r → TSZ k) := e.restrictScalars k
  let e4 : (Fin r → TSZ k) ≃ₗ[k] (Fin r → (Fin 3 → k)) :=
    LinearEquiv.piCongrRight fun _ => eTSZ_equiv k
  let e5 : (Fin r → (Fin 3 → k)) ≃ₗ[k] (Fin r × Fin 3 → k) :=
    { toFun f := fun p => f p.1 p.2
      invFun g := fun a b => g (a, b)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  (((e1.trans e2).trans e3).trans e4).trans e5

def homAdjEquivK {k : Type u} [Field k] {S₀ : Type u} [CommRing S₀] [Algebra (TSZ k) S₀]
    [Algebra k S₀] [IsScalarTower k (TSZ k) S₀] [SMulCommClass S₀ k S₀]
    [SMulCommClass (TSZ k) k S₀] :
    ((S₀ ⊗[TSZ k] (KMod k × KMod k)) →ₗ[S₀] S₀) ≃ₗ[k]
      ((KMod k × KMod k) →ₗ[TSZ k] S₀) :=
  (LinearMap.liftBaseChangeEquiv S₀ (R := TSZ k) (M := KMod k × KMod k) (N := S₀)).symm.restrictScalars k

def homProdEquivK {k : Type u} [Field k] {S₀ : Type u} [CommRing S₀] [Algebra (TSZ k) S₀]
    [Algebra k S₀] [IsScalarTower k (TSZ k) S₀] [SMulCommClass S₀ k S₀]
    [SMulCommClass (TSZ k) k S₀] :
    ((KMod k × KMod k) →ₗ[TSZ k] S₀) ≃ₗ[k]
      (KMod k →ₗ[TSZ k] S₀) × (KMod k →ₗ[TSZ k] S₀) :=
  { toFun ψ := (ψ.comp (LinearMap.inl (TSZ k) (KMod k) (KMod k)),
      ψ.comp (LinearMap.inr (TSZ k) (KMod k) (KMod k)))
    invFun pair :=
      { toFun p := pair.1 p.1 + pair.2 p.2
        map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
        map_smul' c p := by
          simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add] }
    map_add' ψ₁ ψ₂ := rfl
    map_smul' a ψ := rfl
    left_inv ψ := by
      apply LinearMap.ext; intro ⟨m₁, m₂⟩
      change ψ (m₁, 0) + ψ (0, m₂) = ψ (m₁, m₂)
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    right_inv pair := by
      ext m <;> [change pair.1 m + pair.2 0 = pair.1 m;
        change pair.1 0 + pair.2 m = pair.2 m] <;> simp only [map_zero, add_zero, zero_add] }

def homRightSEquivK {k : Type u} [Field k] {S₀ : Type u} [CommRing S₀] [Algebra (TSZ k) S₀]
    [Algebra k S₀] [IsScalarTower k (TSZ k) S₀] [SMulCommClass S₀ k S₀]
    [SMulCommClass (TSZ k) k S₀]
    (r : ℕ) (e : S₀ ≃ₗ[TSZ k] (Fin r → TSZ k)) :
    (KMod k →ₗ[TSZ k] S₀) ≃ₗ[k] (Fin r → (KMod k →ₗ[TSZ k] TSZ k)) :=
  { toFun ψ := fun i => (LinearMap.proj i).comp (e.toLinearMap.comp ψ)
    invFun f := e.symm.toLinearMap.comp (LinearMap.pi fun i => f i)
    map_add' ψ₁ ψ₂ := by
      funext i; apply LinearMap.ext; intro m
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.proj_apply,
        Pi.add_apply, LinearMap.add_apply, map_add]
    map_smul' a ψ := by
      funext i; apply LinearMap.ext; intro m
      rw [RingHom.id_apply, Pi.smul_apply, LinearMap.coe_comp, LinearMap.coe_comp,
        Function.comp_apply, Function.comp_apply, LinearMap.proj_apply, LinearMap.smul_apply,
        LinearMap.smul_apply]
      change e (a • ψ m) i = a • e (ψ m) i
      rw [← IsScalarTower.algebraMap_smul (TSZ k) a (ψ m), map_smul, Pi.smul_apply,
        IsScalarTower.algebraMap_smul]
    left_inv ψ := by
      apply LinearMap.ext; intro m
      change e.symm (fun i => e (ψ m) i) = ψ m
      exact e.symm_apply_apply (ψ m)
    right_inv f := by
      funext i; apply LinearMap.ext; intro m
      change e (e.symm (fun j => f j m)) i = f i m
      rw [e.apply_symm_apply] }

def homX1EquivK {k : Type u} [Field k] {S₀ : Type u} [CommRing S₀] [Algebra (TSZ k) S₀]
    [Algebra k S₀] [IsScalarTower k (TSZ k) S₀] [SMulCommClass S₀ k S₀]
    [SMulCommClass (TSZ k) k S₀]
    (r : ℕ) (e : S₀ ≃ₗ[TSZ k] (Fin r → TSZ k)) :
    ((S₀ ⊗[TSZ k] (KMod k × KMod k)) →ₗ[S₀] S₀) ≃ₗ[k] (Fin 2 × (Fin r × Fin 2) → k) :=
  let eSide : (KMod k →ₗ[TSZ k] S₀) ≃ₗ[k] (Fin r × Fin 2 → k) :=
    let eR : (Fin r → (KMod k →ₗ[TSZ k] TSZ k)) ≃ₗ[k] (Fin r → (Fin 2 → k)) :=
      LinearEquiv.piCongrRight fun _ => eKModTSZ_equiv k
    let eF : (Fin r → (Fin 2 → k)) ≃ₗ[k] (Fin r × Fin 2 → k) :=
      { toFun f := fun p => f p.1 p.2
        invFun g := fun a b => g (a, b)
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        left_inv _ := rfl
        right_inv _ := rfl }
    ((homRightSEquivK r e).trans eR).trans eF
  let ePair : ((KMod k →ₗ[TSZ k] S₀) × (KMod k →ₗ[TSZ k] S₀)) ≃ₗ[k]
      ((Fin r × Fin 2 → k) × (Fin r × Fin 2 → k)) :=
    LinearEquiv.prodCongr eSide eSide
  let eJoin : ((Fin r × Fin 2 → k) × (Fin r × Fin 2 → k)) ≃ₗ[k]
      (Fin 2 × (Fin r × Fin 2) → k) :=
    { toFun p := fun q => if q.1.1 = 0 then p.1 q.2 else p.2 q.2
      invFun g := (fun x => g (⟨0, by decide⟩, x), fun x => g (⟨1, by decide⟩, x))
      map_add' _ _ := by
        funext q
        dsimp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
        split_ifs <;> rfl
      map_smul' _ _ := by
        funext q
        dsimp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]
        split_ifs <;> rfl
      left_inv _ := rfl
      right_inv g := by
        funext ⟨i, x⟩
        fin_cases i <;> rfl }
  ((homAdjEquivK.trans homProdEquivK).trans ePair).trans eJoin

lemma ext_one_subsingleton_of_shortExact {S₀ : Type u} [CommRing S₀]
    (sc_S : ShortComplex (ModuleCat.{u} S₀)) (hsc_S : sc_S.ShortExact)
    (hX₂_proj : Projective sc_S.X₂) (i₁ : sc_S.X₃ ⟶ sc_S.X₁) (p₁ : sc_S.X₁ ⟶ sc_S.X₃)
    (hip : i₁ ≫ p₁ = 𝟙 sc_S.X₃) :
    ∀ k : ℕ, Subsingleton (Ext sc_S.X₃ (ModuleCat.of S₀ S₀) (k + 1)) →
      Subsingleton (Ext sc_S.X₃ (ModuleCat.of S₀ S₀) 1) := by
  intro k
  induction k with
  | zero => exact fun h => h
  | succ k ih =>
    intro hk2
    apply ih
    refine ⟨fun e₁ e₂ => ?_⟩
    suffices ∀ e : Ext sc_S.X₃ (ModuleCat.of S₀ S₀) (k + 1), e = 0 by rw [this e₁, this e₂]
    intro e
    let e' : Ext sc_S.X₁ (ModuleCat.of S₀ S₀) (k + 1) :=
      (Ext.mk₀ p₁).comp e (zero_add (k + 1))
    have hzero : hsc_S.extClass.comp e' (add_comm 1 (k + 1)) = 0 := Subsingleton.elim _ _
    obtain ⟨e₂, he₂⟩ := Ext.contravariant_sequence_exact₁ hsc_S (ModuleCat.of S₀ S₀) e'
      (add_comm 1 (k + 1)) hzero
    have he₂0 : e₂ = 0 := Ext.eq_zero_of_projective e₂
    have he'0 : e' = 0 := by rw [← he₂, he₂0, Ext.comp_zero]
    calc
      e = (Ext.mk₀ (𝟙 sc_S.X₃)).comp e (zero_add (k + 1)) := (Ext.mk₀_id_comp e).symm
      _ = (Ext.mk₀ (i₁ ≫ p₁)).comp e (zero_add (k + 1)) := by rw [hip]
      _ = ((Ext.mk₀ i₁).comp (Ext.mk₀ p₁) (zero_add 0)).comp e (zero_add (k + 1)) := by
          rw [Ext.mk₀_comp_mk₀]
      _ = (Ext.mk₀ i₁).comp e' (zero_add (k + 1)) := by
          rw [Ext.comp_assoc _ _ _ (zero_add 0) (zero_add (k + 1)) (zero_add (k + 1))]
      _ = 0 := by rw [he'0, Ext.comp_zero]

lemma not_hasInjectiveDimensionLE_of_free_over_TSZ {k : Type u} [Field k] {S₀ : Type u}
    [CommRing S₀] (hAlg : Algebra (TSZ k) S₀) (r : ℕ) (hr : 0 < r)
    (e : S₀ ≃ₗ[TSZ k] (Fin r → TSZ k)) (d : ℕ) :
    ¬ HasInjectiveDimensionLE (ModuleCat.of S₀ S₀) d := by
  let _ : Algebra (TSZ k) S₀ := hAlg
  let _ : Algebra k S₀ := Algebra.compHom S₀ (algebraMap k (TSZ k))
  let _ : IsScalarTower k (TSZ k) S₀ :=
    ⟨fun a c s => by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
      rfl⟩
  let _ : SMulCommClass S₀ k S₀ :=
    ⟨fun s a x => by simp only [Algebra.smul_def]; ring⟩
  let _ : SMulCommClass (TSZ k) k S₀ :=
    ⟨fun c a x => by simp only [Algebra.smul_def]; ring⟩
  let _ : Module.Free (TSZ k) S₀ := Module.Free.of_equiv e.symm
  let sc_S : ShortComplex (ModuleCat.{u} S₀) :=
    ShortComplex.mk (ModuleCat.ofHom ((f_TSZ_lin k).baseChange S₀))
      (ModuleCat.ofHom ((g_TSZ_lin k).baseChange S₀))
      (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul s p =>
          rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
            LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
          have h0 : g_TSZ_lin k (f_TSZ_lin k p) = 0 := rfl
          rw [h0, TensorProduct.tmul_zero]
          simp
        | add x y hx hy =>
          simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
            Function.comp_apply, map_add] at hx hy ⊢
          rw [hx, hy])
  have hsc_S : sc_S.ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · exact Module.Flat.lTensor_exact S₀ (fg_TSZ_lin_exact k)
    · exact Module.Flat.lTensor_preserves_injective_linearMap (f_TSZ_lin k) (f_TSZ_lin_injective k)
    · exact LinearMap.lTensor_surjective S₀ (g_TSZ_lin_surjective k)
  have hX₂_proj : Projective sc_S.X₂ := by
    let _ : Module.Free S₀ sc_S.X₂ :=
      Module.Free.of_equiv (AlgebraTensorModule.rid (TSZ k) S₀ S₀).symm
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis S₀ sc_S.X₂)
  intro hdim
  have hlt : HasInjectiveDimensionLT (ModuleCat.of S₀ S₀) (d + 1) := hdim
  have hsub_d : Subsingleton (Ext sc_S.X₃ (ModuleCat.of S₀ S₀) (d + 1)) :=
    HasInjectiveDimensionLT.subsingleton (ModuleCat.of S₀ S₀) (d + 1) (d + 1) le_rfl sc_S.X₃
  let i₁_A : KMod k →ₗ[TSZ k] (KMod k × KMod k) := LinearMap.inl (TSZ k) (KMod k) (KMod k)
  let p₁_A : (KMod k × KMod k) →ₗ[TSZ k] KMod k := LinearMap.fst (TSZ k) (KMod k) (KMod k)
  let i₁ : sc_S.X₃ ⟶ sc_S.X₁ := ModuleCat.ofHom (i₁_A.baseChange S₀)
  let p₁ : sc_S.X₁ ⟶ sc_S.X₃ := ModuleCat.ofHom (p₁_A.baseChange S₀)
  have hip : i₁ ≫ p₁ = 𝟙 sc_S.X₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s m =>
      dsimp [i₁, p₁, i₁_A, p₁_A]
      rw [LinearMap.baseChange_tmul, LinearMap.inl_apply, LinearMap.baseChange_tmul,
        LinearMap.fst_apply]
    | add x y hx hy =>
      simp only [ModuleCat.hom_comp, LinearMap.coe_comp,
        Function.comp_apply, map_add] at hx hy ⊢
      rw [hx, hy]
  have hsub₁ : Subsingleton (Ext sc_S.X₃ (ModuleCat.of S₀ S₀) 1) :=
    ext_one_subsingleton_of_shortExact sc_S hsc_S hX₂_proj i₁ p₁ hip d hsub_d
  have hsurj : Function.Surjective
      ((LinearMap.lcomp S₀ S₀ sc_S.f.hom).restrictScalars k) := by
    intro φ
    have hex : hsc_S.extClass.comp (Ext.mk₀ (ModuleCat.ofHom φ)) (add_zero 1) = 0 :=
      Subsingleton.elim _ _
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hsc_S (ModuleCat.of S₀ S₀)
      (Ext.mk₀ (ModuleCat.ofHom φ)) (add_zero 1) hex
    obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective sc_S.X₂ (ModuleCat.of S₀ S₀)).2 x₂
    refine ⟨ψ.hom, ?_⟩
    have hcomp : sc_S.f ≫ ψ = ModuleCat.ofHom φ := by
      apply (Ext.mk₀_bijective sc_S.X₁ (ModuleCat.of S₀ S₀)).1
      simpa [Ext.mk₀_comp_mk₀] using hx₂
    exact congrArg ConcreteCategory.hom hcomp
  let eDom := homX2EquivK r e
  let eCod := homX1EquivK r e
  have : Module.Finite k (sc_S.X₂ →ₗ[S₀] S₀) :=
    Module.Finite.equiv eDom.symm
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  have hDom : Module.finrank k (sc_S.X₂ →ₗ[S₀] S₀) = 3 * r := by
    rw [eDom.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    ring
  have hCod : Module.finrank k (sc_S.X₁ →ₗ[S₀] S₀) = 4 * r := by
    rw [eCod.finrank_eq, Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hDom, hCod] at hle
  omega

abbrev F_A : Type u := ULift.{u} F₀

def F_A_equiv_TSZ : F_A.{u} ≃+* TSZ (ULift.{u} L) :=
  { toFun x := ⟨⟨x.down.fst⟩, fun i => ⟨x.down.snd i⟩⟩
    invFun y := ⟨⟨y.fst.down, fun i => (y.snd i).down⟩⟩
    left_inv x := by cases x with | up y => exact congrArg ULift.up (TrivSqZeroExt.ext rfl rfl)
    right_inv y := TrivSqZeroExt.ext rfl rfl
    map_mul' x y := TrivSqZeroExt.ext rfl (funext fun i => rfl)
    map_add' x y := TrivSqZeroExt.ext rfl rfl }

lemma not_hasInjectiveDimensionLE_of_free_over_F_A {S₀ : Type u} [CommRing S₀]
    (hAlg : Algebra F_A.{u} S₀) (r : ℕ) (hr : 0 < r) (e : S₀ ≃ₗ[F_A.{u}] (Fin r → F_A.{u}))
    (d : ℕ) : ¬ HasInjectiveDimensionLE (ModuleCat.of S₀ S₀) d := by
  let _ : Algebra F_A.{u} S₀ := hAlg
  let φ : TSZ (ULift.{u} L) →+* S₀ :=
    (algebraMap F_A.{u} S₀).comp F_A_equiv_TSZ.symm.toRingHom
  let hAlg' : Algebra (TSZ (ULift.{u} L)) S₀ := RingHom.toAlgebra φ
  let _ : Algebra (TSZ (ULift.{u} L)) S₀ := hAlg'
  let e' : S₀ ≃ₗ[TSZ (ULift.{u} L)] (Fin r → TSZ (ULift.{u} L)) :=
    { toFun s := fun i => F_A_equiv_TSZ (e s i)
      invFun v := e.symm (fun i => F_A_equiv_TSZ.symm (v i))
      map_add' s₁ s₂ := by funext i; simp [map_add]
      map_smul' c s := by
        funext i
        have hc : c • s = F_A_equiv_TSZ.symm c • s := by
          rw [Algebra.smul_def, Algebra.smul_def]
          rfl
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hc, map_smul,
          map_mul, RingEquiv.apply_symm_apply]
      left_inv s := by simp
      right_inv v := by funext i; simp }
  exact not_hasInjectiveDimensionLE_of_free_over_TSZ hAlg' r hr e' d

end HomologicalHelpers

/-! ### Step 5: Lifted local/Noetherian properties, base change to completion, and contradiction -/

section Step5

lemma isUnit_C₀_iff (z : C₀) : IsUnit z ↔ PowerSeries.constantCoeff z.fst ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have hu : IsUnit (u.1 : C₀).fst :=
      ⟨⟨(u.1 : C₀).fst, (u⁻¹.1 : C₀).fst,
        congrArg TrivSqZeroExt.fst u.mul_inv,
        congrArg TrivSqZeroExt.fst u.inv_mul⟩, rfl⟩
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero] at hu
    exact hu h0
  · intro h0
    obtain ⟨u, hu_eq⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0)
    let v : C₀ := ⟨↑u⁻¹, fun i => -(↑u⁻¹ * ↑u⁻¹ * z.snd i)⟩
    refine ⟨⟨z, v, ?_, ?_⟩, rfl⟩
    · apply TrivSqZeroExt.ext
      · change z.fst * ↑u⁻¹ = 1
        rw [← hu_eq, u.mul_inv]
      · funext i
        change z.fst * -(↑u⁻¹ * ↑u⁻¹ * z.snd i) + z.snd i * ↑u⁻¹ = 0
        rw [← hu_eq]
        have hu1 : (↑u : PS) * ↑u⁻¹ = 1 := u.mul_inv
        calc (↑u : PS) * -(↑u⁻¹ * ↑u⁻¹ * z.snd i) + z.snd i * ↑u⁻¹
            = -((↑u * ↑u⁻¹) * (↑u⁻¹ * z.snd i)) + z.snd i * ↑u⁻¹ := by ring
          _ = 0 := by rw [hu1]; ring
    · apply TrivSqZeroExt.ext
      · change ↑u⁻¹ * z.fst = 1
        rw [← hu_eq, u.inv_mul]
      · funext i
        change ↑u⁻¹ * z.snd i + -(↑u⁻¹ * ↑u⁻¹ * z.snd i) * z.fst = 0
        rw [← hu_eq]
        have hu1 : (↑u : PS) * ↑u⁻¹ = 1 := u.mul_inv
        calc ↑u⁻¹ * z.snd i + -(↑u⁻¹ * ↑u⁻¹ * z.snd i) * (↑u : PS)
            = ↑u⁻¹ * z.snd i - (↑u⁻¹ * z.snd i) * (↑u * ↑u⁻¹) := by ring
          _ = 0 := by rw [hu1]; ring

instance : IsLocalRing C₀ :=
  IsLocalRing.of_nonunits_add fun {a b} ha hb => by
    rw [mem_nonunits_iff, isUnit_C₀_iff, not_not] at ha hb ⊢
    change PowerSeries.constantCoeff (a.fst + b.fst) = 0
    simp [map_add, ha, hb]

lemma T_C₀_mem_maximalIdeal : T_C₀ ∈ IsLocalRing.maximalIdeal C₀ := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_C₀_iff, not_not]
  simp [T_C₀, T_PS]

instance : IsNoetherianRing C₀ := by
  let e : C₀ ≃ₗ[PS] (Fin 3 → PS) :=
    { toFun z := ![z.fst, z.snd 0, z.snd 1]
      invFun v := ⟨v 0, ![v 1, v 2]⟩
      left_inv z := by
        apply TrivSqZeroExt.ext
        · rfl
        · funext i; fin_cases i <;> rfl
      right_inv v := by
        funext i; fin_cases i <;> rfl
      map_add' z₁ z₂ := by
        funext i; fin_cases i <;> rfl
      map_smul' c z := by
        funext i; fin_cases i <;> rfl }
  have : Module.Finite PS C₀ := Module.Finite.equiv e.symm
  exact IsNoetherianRing.of_finite PS C₀

abbrev A_u : Type u := ULift.{u} R

def C_u : Type u := ULift.{u} C₀

instance : CommRing C_u.{u} := inferInstanceAs (CommRing (ULift.{u} C₀))

def c_uEquivC₀ : C_u.{u} ≃+* C₀ := ULift.ringEquiv

def T_A : A_u.{u} := ⟨T_R⟩

def T_C : C_u.{u} := c_uEquivC₀.symm T_C₀

def A_uToC_u : A_u.{u} →+* C_u.{u} :=
  (c_uEquivC₀.symm.toRingHom.comp ι₀.toRingHom).comp (ULift.ringEquiv : A_u.{u} ≃+* R).toRingHom

def C_uToF_A : C_u.{u} →+* F_A.{u} :=
  ((ULift.ringEquiv : F_A.{u} ≃+* F₀).symm.toRingHom.comp C₀ToF₀).comp c_uEquivC₀.toRingHom

instance : Algebra A_u.{u} C_u.{u} := A_uToC_u.toAlgebra

instance : Algebra C_u.{u} F_A.{u} := C_uToF_A.toAlgebra

lemma algebraMap_A_u_C_u_mk (r : R) :
    algebraMap A_u.{u} C_u.{u} ⟨r⟩ = c_uEquivC₀.symm (ι₀ r) := rfl

lemma algebraMap_A_u_C_u_T_A :
    algebraMap A_u.{u} C_u.{u} T_A = T_C :=
  congrArg c_uEquivC₀.symm ι₀_T_R

instance : IsNoetherianRing A_u.{u} :=
  isNoetherianRing_of_ringEquiv R (ULift.ringEquiv : A_u.{u} ≃+* R).symm

instance : IsNoetherianRing C_u.{u} :=
  isNoetherianRing_of_ringEquiv C₀ c_uEquivC₀.symm

instance : IsDomain A_u.{u} :=
  (ULift.ringEquiv : A_u.{u} ≃+* R).injective.isDomain (ULift.ringEquiv : A_u.{u} ≃+* R).toRingHom

instance : IsLocalRing A_u.{u} :=
  IsLocalRing.of_nonunits_add fun {a b} ha hb => by
    rw [mem_nonunits_iff] at ha hb ⊢
    have h1 : ¬ IsUnit a.down := fun h => ha (h.map (ULift.ringEquiv : A_u.{u} ≃+* R).symm)
    have h2 : ¬ IsUnit b.down := fun h => hb (h.map (ULift.ringEquiv : A_u.{u} ≃+* R).symm)
    intro hab
    exact IsLocalRing.nonunits_add h1 h2 (hab.map (ULift.ringEquiv : A_u.{u} ≃+* R))

instance : Nontrivial C_u.{u} := inferInstanceAs (Nontrivial (ULift.{u} C₀))

instance : IsLocalRing C_u.{u} :=
  IsLocalRing.of_nonunits_add fun {a b} ha hb => by
    rw [mem_nonunits_iff] at ha hb ⊢
    have h1 : ¬ IsUnit (c_uEquivC₀ a) := fun h => ha (h.map c_uEquivC₀.symm)
    have h2 : ¬ IsUnit (c_uEquivC₀ b) := fun h => hb (h.map c_uEquivC₀.symm)
    intro hab
    exact IsLocalRing.nonunits_add h1 h2 (hab.map c_uEquivC₀)

lemma T_A_ne_zero : (T_A : A_u.{u}) ≠ 0 := by
  intro h
  exact T_R_ne_zero (congrArg ULift.down h)

lemma isField_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (hf : IsField S) : IsField R := by
  obtain ⟨a, b, hab⟩ := hf.exists_pair_ne
  refine ⟨⟨e.symm a, e.symm b, fun h => hab (e.symm.injective h)⟩, mul_comm, fun {x} hx => ?_⟩
  have hex : e x ≠ 0 := fun h => hx (e.injective (h.trans (map_zero e).symm))
  obtain ⟨y, hy⟩ := hf.mul_inv_cancel hex
  refine ⟨e.symm y, e.injective ?_⟩
  simpa using hy

lemma T_C_mem_maximalIdeal : (T_C : C_u.{u}) ∈ IsLocalRing.maximalIdeal C_u.{u} := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hu0 : IsUnit T_C₀ := by simpa [T_C] using hu.map c_uEquivC₀
  have hmem := T_C₀_mem_maximalIdeal
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
  exact hmem hu0

lemma T_A_mem_maximalIdeal : (T_A : A_u.{u}) ∈ IsLocalRing.maximalIdeal A_u.{u} := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hu0 : IsUnit T_R := hu.map (ULift.ringEquiv : A_u.{u} ≃+* R)
  have hmem : T_R ∈ IsLocalRing.maximalIdeal R := by
    rw [mem_maximalIdeal_R_iff]
    simp [T_R, T_PS]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
  exact hmem hu0

lemma ringKrullDim_A_u : ringKrullDim A_u.{u} = 1 :=
  (ringKrullDim_eq_of_ringEquiv (ULift.ringEquiv : A_u.{u} ≃+* R)).trans ringKrullDim_R

lemma flat_A_u_C_u : Module.Flat A_u.{u} C_u.{u} := by
  let M₀ := AdicCompletion (Ideal.span {T_R}) R
  have hflat0 : Module.Flat R M₀ := inferInstance
  have hflatR : Module.Flat R (ULift.{u} M₀) := (Module.Flat.ulift_right_iff (R := R) (M := M₀)).mpr hflat0
  have hflatA : Module.Flat A_u.{u} (ULift.{u} M₀) :=
    (Module.Flat.ulift_left_iff (R := R) (M := ULift.{u} M₀)).mpr hflatR
  let eM : (ULift.{u} M₀) ≃ₗ[A_u.{u}] C_u.{u} :=
    { toFun x := c_uEquivC₀.symm (adicCompletionEquivC₀ x.down)
      invFun z := ⟨adicCompletionEquivC₀.symm (c_uEquivC₀ z)⟩
      left_inv x := by cases x with | up y => exact congrArg ULift.up (by simp)
      right_inv z := by simp
      map_add' x y := by simp [map_add]
      map_smul' a x := by
        change c_uEquivC₀.symm (adicCompletionEquivC₀.toLinearEquiv (a.down • x.down)) =
          A_uToC_u a * c_uEquivC₀.symm (adicCompletionEquivC₀ x.down)
        rw [adicCompletionEquivC₀.toLinearEquiv.map_smul, Algebra.smul_def, map_mul]
        rfl }
  exact Module.Flat.of_linearEquiv eM.symm

lemma isField_localization_away_T_A : IsField (Localization.Away (T_A : A_u.{u})) := by
  let eA : A_u.{u} ≃+* R := ULift.ringEquiv
  let e : Localization.Away (T_A : A_u.{u}) ≃+* Localization.Away T_R :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (T_A : A_u.{u}))
      (T := Submonoid.powers T_R) (Localization.Away T_A) (Localization.Away T_R) eA
      (by
        ext x
        rw [Submonoid.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨n, rfl⟩ := ha
          exact ⟨n, by change T_R ^ n = eA (T_A ^ n); rw [map_pow]; rfl⟩
        · rintro ⟨n, rfl⟩
          exact ⟨T_A ^ n, ⟨n, rfl⟩, by change eA (T_A ^ n) = T_R ^ n; rw [map_pow]; rfl⟩)
  exact isField_of_ringEquiv e isField_localization_away_T_R

lemma isLocalization_away_T_C_F_A : IsLocalization.Away (T_C : C_u.{u}) F_A.{u} := by
  have : IsLocalization (Submonoid.powers T_C₀) F₀ := isLocalization_away_T_C₀_F₀
  refine IsLocalization.Away.mk T_C ?_ ?_ ?_
  · obtain ⟨u, hu⟩ := @IsLocalization.map_units C₀ _ (Submonoid.powers T_C₀) F₀ _ _
      isLocalization_away_T_C₀_F₀ ⟨T_C₀, 1, pow_one _⟩
    have hunit : IsUnit (algebraMap C_u.{u} F_A.{u} T_C) := by
      refine ⟨⟨⟨u.1⟩, ⟨u.inv⟩, congrArg ULift.up u.mul_inv, congrArg ULift.up u.inv_mul⟩, ?_⟩
      change ULift.up (u : F₀) = ULift.up (algebraMap C₀ F₀ T_C₀)
      exact congrArg ULift.up hu
    exact hunit
  · intro ⟨z⟩
    obtain ⟨⟨a, ⟨_, ⟨n, rfl⟩⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers T_C₀) z
    refine ⟨n, c_uEquivC₀.symm a, ?_⟩
    rw [map_pow] at ha
    change ULift.up (z * C₀ToF₀ T_C₀ ^ n) = ULift.up (C₀ToF₀ a)
    exact congrArg ULift.up ha
  · intro a b hab
    obtain ⟨⟨_, ⟨n, rfl⟩⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers T_C₀)
      (congrArg ULift.down hab)
    refine ⟨n, c_uEquivC₀.injective ?_⟩
    have hTC : c_uEquivC₀ (T_C : C_u.{u}) = T_C₀ := c_uEquivC₀.{u}.apply_symm_apply T_C₀
    rw [map_mul, map_pow, map_mul, map_pow, hTC]
    exact hc

lemma isArtinianRing_C_u_quot : IsArtinianRing (C_u.{u} ⧸ Ideal.span {(T_C : C_u.{u})}) := by
  have : Module.Finite ℚ (C₀ ⧸ Ideal.span {T_C₀} ^ 1) := finite_C₀_quot 1
  have : IsArtinianRing (C₀ ⧸ Ideal.span {T_C₀} ^ 1) :=
    IsArtinianRing.of_finite ℚ (C₀ ⧸ Ideal.span {T_C₀} ^ 1)
  let e1 : (C₀ ⧸ Ideal.span {T_C₀} ^ 1) ≃+* (C₀ ⧸ Ideal.span {T_C₀}) :=
    Ideal.quotEquivOfEq (pow_one (Ideal.span {T_C₀}))
  let eQ : (C₀ ⧸ Ideal.span {T_C₀}) ≃+* (C_u.{u} ⧸ Ideal.span {(T_C : C_u.{u})}) :=
    Ideal.quotientEquiv _ _ c_uEquivC₀.symm
      (by rw [Ideal.map_span, Set.image_singleton]; rfl)
  exact (e1.trans eQ).surjective.isArtinianRing

lemma isArtinianRing_A_u_quot : IsArtinianRing (A_u.{u} ⧸ Ideal.span {(T_A : A_u.{u})}) := by
  have : Module.Finite ℚ (R ⧸ Ideal.span {T_R} ^ 1) := finite_R_quot 1
  have : IsArtinianRing (R ⧸ Ideal.span {T_R} ^ 1) :=
    IsArtinianRing.of_finite ℚ (R ⧸ Ideal.span {T_R} ^ 1)
  let e1 : (R ⧸ Ideal.span {T_R} ^ 1) ≃+* (R ⧸ Ideal.span {T_R}) :=
    Ideal.quotEquivOfEq (pow_one (Ideal.span {T_R}))
  let eQ : (R ⧸ Ideal.span {T_R}) ≃+* (A_u.{u} ⧸ Ideal.span {(T_A : A_u.{u})}) :=
    Ideal.quotientEquiv _ _ (ULift.ringEquiv : A_u.{u} ≃+* R).symm
      (by rw [Ideal.map_span, Set.image_singleton]; rfl)
  exact (e1.trans eQ).surjective.isArtinianRing

lemma isArtinianRing_quot_of_finite {K S : Type u} [CommRing K] [CommRing S] [Algebra K S]
    [Module.Finite K S] (t : K) [IsArtinianRing (K ⧸ Ideal.span {t})] :
    IsArtinianRing (S ⧸ Ideal.span {algebraMap K S t}) := by
  let f : K ⧸ Ideal.span {t} →+* S ⧸ Ideal.span {algebraMap K S t} :=
    Ideal.quotientMap _ (algebraMap K S) (by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.mem_span_singleton])
  let _ : Algebra (K ⧸ Ideal.span {t}) (S ⧸ Ideal.span {algebraMap K S t}) := f.toAlgebra
  have hfin : Module.Finite (K ⧸ Ideal.span {t}) (S ⧸ Ideal.span {algebraMap K S t}) := by
    classical
    obtain ⟨s, hs⟩ := ‹Module.Finite K S›.fg_top
    refine ⟨⟨s.image (Ideal.Quotient.mk (Ideal.span {algebraMap K S t})), ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    induction x using Quotient.inductionOn' with | _ y =>
    change Ideal.Quotient.mk (Ideal.span {algebraMap K S t}) y ∈
      Submodule.span (K ⧸ Ideal.span {t})
        ↑(Finset.image (Ideal.Quotient.mk (Ideal.span {algebraMap K S t})) s)
    have hy : y ∈ Submodule.span K (s : Set S) := hs ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro z hz
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz))
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro k z _ hz
      have hsmul : Ideal.Quotient.mk (Ideal.span {algebraMap K S t}) (k • z) =
          (Ideal.Quotient.mk (Ideal.span {t}) k) •
            (Ideal.Quotient.mk (Ideal.span {algebraMap K S t}) z) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        rfl
      rw [hsmul]
      exact Submodule.smul_mem _ _ hz
  exact IsArtinianRing.of_finite (K ⧸ Ideal.span {t}) (S ⧸ Ideal.span {algebraMap K S t})

lemma finite_maximalSpectrum_of_mem_all {S : Type u} [CommRing S] (t : S)
    (hm : ∀ M : MaximalSpectrum S, t ∈ M.asIdeal)
    [IsArtinianRing (S ⧸ Ideal.span {t})] :
    Finite (MaximalSpectrum S) := by
  let φ : MaximalSpectrum S → MaximalSpectrum (S ⧸ Ideal.span {t}) := fun M =>
    let g : S ⧸ Ideal.span {t} →+* S ⧸ M.asIdeal :=
      Ideal.Quotient.lift (Ideal.span {t}) (Ideal.Quotient.mk M.asIdeal) (fun a ha => by
        rw [Ideal.mem_span_singleton] at ha
        obtain ⟨r, rfl⟩ := ha
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (M.asIdeal.mul_mem_right r (hm M)))
    have hsurj : Function.Surjective g := fun y => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk _ a, rfl⟩
    { asIdeal := RingHom.ker g
      isMaximal := by
        let e := RingHom.quotientKerEquivOfSurjective hsurj
        rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
        have hf : IsField (S ⧸ M.asIdeal) := by
          have hm := M.isMaximal
          rwa [Ideal.Quotient.maximal_ideal_iff_isField_quotient] at hm
        exact isField_of_ringEquiv e hf }
  have hinj : Function.Injective φ := by
    intro M₁ M₂ hM
    ext1
    have hker : (φ M₁).asIdeal = (φ M₂).asIdeal := congrArg MaximalSpectrum.asIdeal hM
    have hc : ∀ M : MaximalSpectrum S,
        Ideal.comap (Ideal.Quotient.mk (Ideal.span {t})) (φ M).asIdeal = M.asIdeal := by
      intro M
      ext a
      simp [φ, Ideal.mem_comap, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
    rw [← hc M₁, ← hc M₂, hker]
  exact Finite.of_injective φ hinj

lemma maximalSpectrum_finite_of_finite_over_local {K S : Type u} [CommRing K] [IsLocalRing K]
    [CommRing S] [Algebra K S] [Module.Finite K S] (t : K)
    (ht : t ∈ IsLocalRing.maximalIdeal K)
    [IsArtinianRing (K ⧸ Ideal.span {t})] :
    Finite (MaximalSpectrum S) := by
  have : IsArtinianRing (S ⧸ Ideal.span {algebraMap K S t}) :=
    isArtinianRing_quot_of_finite t
  refine finite_maximalSpectrum_of_mem_all (algebraMap K S t) (fun M => ?_)
  have : Algebra.IsIntegral K S := Algebra.IsIntegral.of_finite K S
  have hmax : (M.asIdeal.comap (algebraMap K S)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M.asIdeal
  have heq := IsLocalRing.eq_maximalIdeal hmax
  show t ∈ M.asIdeal.comap (algebraMap K S)
  rw [heq]
  exact ht

lemma hasInjectiveDimensionLE_of_isGorenstein_semilocal {S : Type u} [CommRing S]
    [Finite (MaximalSpectrum S)] (hgor : OMA.S_mo_180785.IsGorenstein S) :
    ∃ d : ℕ, HasInjectiveDimensionLE (ModuleCat.of S S) d := by
  have : IsNoetherianRing S := hgor.1
  let _ : Fintype (MaximalSpectrum S) := Fintype.ofFinite (MaximalSpectrum S)
  let d : ℕ := Finset.sup Finset.univ (fun p : MaximalSpectrum S => Classical.choose (hgor.2 p.asIdeal))
  refine ⟨d, (ModuleCat.hasInjectiveDimensionLE_iff_forall_maximalSpectrum d (ModuleCat.of S S)).mpr ?_⟩
  intro p
  let dp := Classical.choose (hgor.2 p.asIdeal)
  have hdp : HasInjectiveDimensionLE (ModuleCat.of (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal)) dp := Classical.choose_spec (hgor.2 p.asIdeal)
  have hloc : HasInjectiveDimensionLE ((ModuleCat.of S S).localizedModule p.asIdeal.primeCompl) dp :=
    (localizedModule_self_hasInjectiveDimensionLE_iff p.asIdeal.primeCompl dp).mp hdp
  have := hloc
  exact hasInjectiveDimensionLT_of_ge ((ModuleCat.of S S).localizedModule p.asIdeal.primeCompl)
    (dp + 1) (d + 1) (Nat.add_le_add_right
      (Finset.le_sup (f := fun q : MaximalSpectrum S => Classical.choose (hgor.2 q.asIdeal))
        (Finset.mem_univ p)) 1)

lemma tensor_surjective_mod_T_C {B : Type u} [CommRing B] [Algebra A_u.{u} B]
    (z : B ⊗[A_u.{u}] C_u.{u}) :
    ∃ b : B, z - (b ⊗ₜ[A_u.{u}] 1) ∈ Ideal.span {(1 ⊗ₜ[A_u.{u}] T_C : B ⊗[A_u.{u}] C_u.{u})} := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul b c =>
    obtain ⟨a, ha0⟩ := ι₀_surjective_mod 1 (c_uEquivC₀ c)
    have ha : c_uEquivC₀ c - ι₀ a ∈ Ideal.span {T_C₀} := (pow_one (Ideal.span {T_C₀})).symm ▸ ha0
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨d, hd⟩ := ha
    refine ⟨(⟨a⟩ : A_u.{u}) • b, ?_⟩
    have hc : c - algebraMap A_u.{u} C_u.{u} ⟨a⟩ = c_uEquivC₀.symm d * T_C := by
      apply c_uEquivC₀.injective
      have hTC : c_uEquivC₀ (T_C : C_u.{u}) = T_C₀ := c_uEquivC₀.{u}.apply_symm_apply T_C₀
      rw [map_sub, algebraMap_A_u_C_u_mk, RingEquiv.apply_symm_apply, map_mul,
        RingEquiv.apply_symm_apply, hTC, mul_comm d T_C₀]
      exact hd
    have hdiff : (b ⊗ₜ[A_u.{u}] c) - (((⟨a⟩ : A_u.{u}) • b) ⊗ₜ[A_u.{u}] (1 : C_u.{u})) =
        (b ⊗ₜ[A_u.{u}] c_uEquivC₀.symm d) * (1 ⊗ₜ[A_u.{u}] T_C) := by
      have h1 : ((⟨a⟩ : A_u.{u}) • b) ⊗ₜ[A_u.{u}] (1 : C_u.{u}) =
          b ⊗ₜ[A_u.{u}] (algebraMap A_u.{u} C_u.{u} ⟨a⟩) := by
        rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rw [h1, ← TensorProduct.tmul_sub, hc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [hdiff, Ideal.mem_span_singleton]
    exact dvd_mul_left _ _
  | add x y hx hy =>
    obtain ⟨b₁, hb₁⟩ := hx
    obtain ⟨b₂, hb₂⟩ := hy
    refine ⟨b₁ + b₂, ?_⟩
    rw [TensorProduct.add_tmul]
    have hsub : x + y - ((b₁ ⊗ₜ[A_u.{u}] 1) + (b₂ ⊗ₜ[A_u.{u}] 1)) =
        (x - (b₁ ⊗ₜ[A_u.{u}] 1)) + (y - (b₂ ⊗ₜ[A_u.{u}] 1)) := by ring
    rw [hsub]
    exact Ideal.add_mem _ hb₁ hb₂

lemma tensor_quotient_equiv {B : Type u} [CommRing B] [Algebra A_u.{u} B]
    [Module.Finite A_u.{u} B] (M' : Ideal (B ⊗[A_u.{u}] C_u.{u})) [M'.IsMaximal] :
    ∃ (N : Ideal B), N.IsMaximal ∧
      Nonempty ((B ⊗[A_u.{u}] C_u.{u}) ⊗[B] (B ⧸ N) ≃ₗ[B ⊗[A_u.{u}] C_u.{u}]
        ((B ⊗[A_u.{u}] C_u.{u}) ⧸ M')) := by
  let B' := B ⊗[A_u.{u}] C_u.{u}
  let eComm : C_u.{u} ⊗[A_u.{u}] B ≃ₐ[A_u.{u}] B' := Algebra.TensorProduct.comm A_u.{u} C_u.{u} B
  have hmemTC : (1 ⊗ₜ[A_u.{u}] T_C : B') ∈ M' := by
    let M'' : Ideal (C_u.{u} ⊗[A_u.{u}] B) := M'.comap eComm.toRingEquiv.toRingHom
    have : M''.IsMaximal := Ideal.comap_isMaximal_of_surjective _ eComm.surjective
    have : Module.Finite C_u.{u} (C_u.{u} ⊗[A_u.{u}] B) := inferInstance
    have : Algebra.IsIntegral C_u.{u} (C_u.{u} ⊗[A_u.{u}] B) :=
      Algebra.IsIntegral.of_finite C_u.{u} _
    have hmax : (M''.comap (algebraMap C_u.{u} (C_u.{u} ⊗[A_u.{u}] B))).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M''
    have heq := IsLocalRing.eq_maximalIdeal hmax
    have h1 : (T_C : C_u.{u}) ∈ M''.comap (algebraMap C_u.{u} (C_u.{u} ⊗[A_u.{u}] B)) := by
      rw [heq]
      exact T_C_mem_maximalIdeal
    change eComm (T_C ⊗ₜ[A_u.{u}] 1) ∈ M' at h1
    have h2 : eComm (T_C ⊗ₜ[A_u.{u}] 1) = (1 ⊗ₜ[A_u.{u}] T_C : B') := rfl
    rw [h2] at h1
    exact h1
  let N : Ideal B := M'.comap (algebraMap B B')
  have hT_eq : (1 ⊗ₜ[A_u.{u}] T_C : B') = algebraMap B B' (algebraMap A_u.{u} B T_A) := by
    change 1 ⊗ₜ[A_u.{u}] T_C = (algebraMap A_u.{u} B T_A) ⊗ₜ[A_u.{u}] 1
    rw [← algebraMap_A_u_C_u_T_A]
    calc (1 : B) ⊗ₜ[A_u.{u}] algebraMap A_u.{u} C_u.{u} T_A
        = (1 : B) ⊗ₜ[A_u.{u}] (T_A • (1 : C_u.{u})) := by rw [Algebra.smul_def, mul_one]
      _ = (T_A • (1 : B)) ⊗ₜ[A_u.{u}] (1 : C_u.{u}) := (TensorProduct.smul_tmul T_A 1 1).symm
      _ = (algebraMap A_u.{u} B T_A) ⊗ₜ[A_u.{u}] 1 := by rw [Algebra.smul_def, mul_one]
  have hTA_N : algebraMap A_u.{u} B T_A ∈ N := by
    change algebraMap B B' (algebraMap A_u.{u} B T_A) ∈ M'
    rw [← hT_eq]
    exact hmemTC
  have hM'_eq : M' = Ideal.map (algebraMap B B') N := by
    apply le_antisymm
    · intro x hx
      obtain ⟨b, hb⟩ := tensor_surjective_mod_T_C x
      rw [Ideal.mem_span_singleton] at hb
      obtain ⟨y, hy⟩ := hb
      have hx_sub : algebraMap B B' b ∈ M' := by
        have heq : algebraMap B B' b = x - y * (1 ⊗ₜ[A_u.{u}] T_C) := by
          change b ⊗ₜ[A_u.{u}] 1 = x - y * (1 ⊗ₜ[A_u.{u}] T_C)
          rw [mul_comm y, ← hy]; ring
        rw [heq]
        exact M'.sub_mem hx (M'.mul_mem_left y hmemTC)
      have hx_eq : x = algebraMap B B' b + y * algebraMap B B' (algebraMap A_u.{u} B T_A) := by
        rw [← hT_eq]
        change x = (b ⊗ₜ[A_u.{u}] 1) + y * (1 ⊗ₜ[A_u.{u}] T_C)
        rw [mul_comm y, ← hy]; ring
      rw [hx_eq]
      exact Ideal.add_mem _ (Ideal.mem_map_of_mem _ hx_sub)
        (Ideal.mul_mem_left _ y (Ideal.mem_map_of_mem _ hTA_N))
    · exact Ideal.map_le_iff_le_comap.mpr le_rfl
  have hsurj_comp : Function.Surjective ((Ideal.Quotient.mk M').comp (algebraMap B B')) := by
    intro q
    induction q using Quotient.inductionOn' with | _ x =>
    obtain ⟨b, hb⟩ := tensor_surjective_mod_T_C x
    rw [Ideal.mem_span_singleton] at hb
    obtain ⟨y, hy⟩ := hb
    refine ⟨b, ?_⟩
    change Ideal.Quotient.mk M' (algebraMap B B' b) = Ideal.Quotient.mk M' x
    rw [Ideal.Quotient.eq]
    have hdiff : algebraMap B B' b - x = -(y * (1 ⊗ₜ[A_u.{u}] T_C)) := by
      change (b ⊗ₜ[A_u.{u}] 1) - x = -(y * (1 ⊗ₜ[A_u.{u}] T_C))
      rw [mul_comm y, ← hy]; ring
    rw [hdiff]
    exact M'.neg_mem (M'.mul_mem_left y hmemTC)
  have hNmax : N.IsMaximal := by
    have hker : RingHom.ker ((Ideal.Quotient.mk M').comp (algebraMap B B')) = N := by
      ext b
      simp [N, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
    let eQ : (B ⧸ N) ≃+* (B' ⧸ M') := by
      rw [← hker]
      exact RingHom.quotientKerEquivOfSurjective hsurj_comp
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have hf : IsField (B' ⧸ M') := by
      have hm := ‹M'.IsMaximal›
      rwa [Ideal.Quotient.maximal_ideal_iff_isField_quotient] at hm
    exact isField_of_ringEquiv eQ hf
  refine ⟨N, hNmax, ⟨?_⟩⟩
  let fB : B →ₗ[B] (B' ⧸ M') :=
    { toFun b := Ideal.Quotient.mk M' (algebraMap B B' b)
      map_add' b₁ b₂ := by simp [map_add]
      map_smul' r b := by
        change Ideal.Quotient.mk M' (algebraMap B B' (r • b)) =
          Ideal.Quotient.mk M' (r • algebraMap B B' b)
        rw [smul_eq_mul, map_mul, Algebra.smul_def] }
  let qB : (B ⧸ N) →ₗ[B] (B' ⧸ M') :=
    Submodule.liftQ N fB (fun b hb => by
      simp only [LinearMap.mem_ker, fB, LinearMap.coe_mk, AddHom.coe_mk,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hb)
  let toQ : (B' ⊗[B] (B ⧸ N)) →ₗ[B'] (B' ⧸ M') :=
    (LinearMap.liftBaseChangeEquiv (R := B) B') qB
  let fromMap : B' →ₗ[B'] (B' ⊗[B] (B ⧸ N)) :=
    { toFun b' := b' ⊗ₜ[B] (1 : B ⧸ N)
      map_add' x y := TensorProduct.add_tmul x y 1
      map_smul' c x := by
        simp only [RingHom.id_apply, smul_eq_mul, TensorProduct.smul_tmul'] }
  let fromQ : (B' ⧸ M') →ₗ[B'] (B' ⊗[B] (B ⧸ N)) :=
    Submodule.liftQ (M'.restrictScalars B') fromMap (by
      intro x hx
      change x ∈ M' at hx
      rw [hM'_eq, Ideal.map] at hx
      refine Submodule.span_induction ?_ (by change fromMap 0 = 0; exact fromMap.map_zero)
        (fun x y _ _ hx0 hy0 => by
          change fromMap (x + y) = 0
          rw [fromMap.map_add, hx0, hy0, add_zero])
        (fun r y _ hy0 => by
          change fromMap (r • y) = 0
          rw [fromMap.map_smul, hy0, smul_zero]) hx
      rintro _ ⟨b, hb, rfl⟩
      change algebraMap B B' b ⊗ₜ[B] (1 : B ⧸ N) = 0
      rw [← mul_one (algebraMap B B' b), ← Algebra.smul_def, TensorProduct.smul_tmul]
      have hb0 : b • (1 : B ⧸ N) = 0 := by
        change Ideal.Quotient.mk N (b * 1) = 0
        rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
        exact hb
      rw [hb0, TensorProduct.tmul_zero])
  exact LinearEquiv.ofLinearMap toQ fromQ
    (by
      apply LinearMap.ext; intro y
      induction y using Quotient.inductionOn' with | _ b' =>
      change b' • qB (Submodule.mkQ N 1) = Ideal.Quotient.mk M' b'
      change b' • fB 1 = Ideal.Quotient.mk M' b'
      change b' • Ideal.Quotient.mk M' (algebraMap B B' 1) = Ideal.Quotient.mk M' b'
      rw [map_one]
      change Ideal.Quotient.mk M' (b' * 1) = Ideal.Quotient.mk M' b'
      rw [mul_one])
    (by
      apply LinearMap.ext; intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul b' q =>
        induction q using Quotient.inductionOn' with | _ b =>
        change fromQ (b' • fB b) = b' ⊗ₜ[B] Submodule.mkQ N b
        change fromQ (b' • Ideal.Quotient.mk M' (algebraMap B B' b)) = b' ⊗ₜ[B] Submodule.mkQ N b
        have heq : b' • Ideal.Quotient.mk M' (algebraMap B B' b) =
            Ideal.Quotient.mk M' (b' * algebraMap B B' b) := rfl
        rw [heq]
        change (b' * algebraMap B B' b) ⊗ₜ[B] (1 : B ⧸ N) = b' ⊗ₜ[B] Submodule.mkQ N b
        rw [mul_comm b' (algebraMap B B' b), ← Algebra.smul_def b b', TensorProduct.smul_tmul]
        have hb1 : b • (1 : B ⧸ N) = Submodule.mkQ N b := by
          change Ideal.Quotient.mk N (b * 1) = Ideal.Quotient.mk N b
          rw [mul_one]
        rw [hb1]
      | add x y hx hy =>
        simp only [LinearMap.coe_comp, Function.comp_apply, map_add] at hx hy ⊢
        rw [hx, hy])

lemma isNoetherianRing_tensor_C_u {B : Type u} [CommRing B] [Algebra A_u.{u} B]
    [Module.Finite A_u.{u} B] :
    IsNoetherianRing (B ⊗[A_u.{u}] C_u.{u}) := by
  let B' := B ⊗[A_u.{u}] C_u.{u}
  let eComm : C_u.{u} ⊗[A_u.{u}] B ≃ₐ[A_u.{u}] B' := Algebra.TensorProduct.comm A_u.{u} C_u.{u} B
  have : Module.Finite C_u.{u} (C_u.{u} ⊗[A_u.{u}] B) := inferInstance
  have : IsNoetherianRing (C_u.{u} ⊗[A_u.{u}] B) :=
    IsNoetherianRing.of_finite C_u.{u} (C_u.{u} ⊗[A_u.{u}] B)
  exact isNoetherianRing_of_ringEquiv (C_u.{u} ⊗[A_u.{u}] B) eComm.toRingEquiv

lemma hasInjectiveDimensionLE_tensor_C_u {B : Type u} [CommRing B] [Algebra A_u.{u} B]
    [Module.Finite A_u.{u} B] (hgor : OMA.S_mo_180785.IsGorenstein B) :
    ∃ d : ℕ, HasInjectiveDimensionLE (ModuleCat.of (B ⊗[A_u.{u}] C_u.{u})
      (B ⊗[A_u.{u}] C_u.{u})) d := by
  have : IsNoetherianRing B := hgor.1
  have : IsArtinianRing (A_u.{u} ⧸ Ideal.span {(T_A : A_u.{u})}) := isArtinianRing_A_u_quot
  have : Finite (MaximalSpectrum B) :=
    maximalSpectrum_finite_of_finite_over_local T_A T_A_mem_maximalIdeal
  obtain ⟨d, hd⟩ := hasInjectiveDimensionLE_of_isGorenstein_semilocal hgor
  let B' := B ⊗[A_u.{u}] C_u.{u}
  let eComm : C_u.{u} ⊗[A_u.{u}] B ≃ₐ[A_u.{u}] B' := Algebra.TensorProduct.comm A_u.{u} C_u.{u} B
  have : IsNoetherianRing B' := isNoetherianRing_tensor_C_u
  have : IsArtinianRing (C_u.{u} ⧸ Ideal.span {(T_C : C_u.{u})}) := isArtinianRing_C_u_quot
  have : Finite (MaximalSpectrum (C_u.{u} ⊗[A_u.{u}] B)) :=
    maximalSpectrum_finite_of_finite_over_local T_C T_C_mem_maximalIdeal
  have : Finite (MaximalSpectrum B') := by
    let ψ : MaximalSpectrum B' → MaximalSpectrum (C_u.{u} ⊗[A_u.{u}] B) := fun M =>
      { asIdeal := M.asIdeal.comap eComm.toRingEquiv.toRingHom
        isMaximal := Ideal.comap_isMaximal_of_surjective _ eComm.surjective }
    refine Finite.of_injective ψ fun M₁ M₂ hM => ?_
    ext1
    have h := congrArg MaximalSpectrum.asIdeal hM
    exact Ideal.comap_injective_of_surjective _ eComm.surjective h
  refine ⟨d, hasInjectiveDimensionLE_of_semilocal_ext_maximal (ModuleCat.of B' B') d ?_⟩
  intro M' _ i hi
  cases i with
  | zero => omega
  | succ k =>
    obtain ⟨N, _, ⟨eQ⟩⟩ := tensor_quotient_equiv M'
    have : Module.Flat A_u.{u} C_u.{u} := flat_A_u_C_u
    have : Module.Flat B B' := Module.Flat.baseChange A_u.{u} B C_u.{u}
    have : Module.Finite B (B ⧸ N) := inferInstance
    have hExtB : Subsingleton (Ext (ModuleCat.of B (B ⧸ N)) (ModuleCat.of B B) (k + 1)) :=
      HasInjectiveDimensionLT.subsingleton (ModuleCat.of B B) (d + 1) (k + 1) hi _
    have hExtTen : Subsingleton (Ext (ModuleCat.of B' (B' ⊗[B] (B ⧸ N))) (ModuleCat.of B' B') (k + 1)) :=
      subsingleton_ext_baseChange_of_flat k (B ⧸ N) hExtB
    refine ⟨fun α β => ?_⟩
    have h1 : (Ext.mk₀ eQ.toModuleIso.hom).comp α (zero_add (k + 1)) =
        (Ext.mk₀ eQ.toModuleIso.hom).comp β (zero_add (k + 1)) := Subsingleton.elim _ _
    have h2 := congrArg (fun x => (Ext.mk₀ eQ.toModuleIso.inv).comp x (zero_add (k + 1))) h1
    simpa only [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp] using h2

lemma e_localization_finite_pos {B : Type u} [CommRing B] [Algebra A_u.{u} B]
    (hinj : Function.Injective (algebraMap A_u.{u} B)) [Module.Finite A_u.{u} B] :
    ∃ (hKE : Algebra (Localization.Away (T_A : A_u.{u}))
        (Localization.Away (algebraMap A_u.{u} B T_A)))
      (r : ℕ), 0 < r ∧
        (∀ a : A_u.{u},
          @algebraMap (Localization.Away (T_A : A_u.{u}))
            (Localization.Away (algebraMap A_u.{u} B T_A)) _ _ hKE
            (algebraMap A_u.{u} (Localization.Away (T_A : A_u.{u})) a) =
            algebraMap B (Localization.Away (algebraMap A_u.{u} B T_A))
              (algebraMap A_u.{u} B a)) ∧
        @Nonempty (Localization.Away (algebraMap A_u.{u} B T_A) ≃ₗ[Localization.Away (T_A : A_u.{u})]
          (Fin r → Localization.Away (T_A : A_u.{u}))) := by
  let K := Localization.Away (T_A : A_u.{u})
  let _ : Field K := isField_localization_away_T_A.toField
  let E := Localization.Away (algebraMap A_u.{u} B T_A)
  let kToE : K →+* E := IsLocalization.map E (algebraMap A_u.{u} B)
    (Submonoid.powers_le.mpr (show T_A ∈ (Submonoid.powers (algebraMap A_u.{u} B T_A)).comap
      (algebraMap A_u.{u} B) from Submonoid.mem_powers (algebraMap A_u.{u} B T_A)))
  let hKE : Algebra K E := kToE.toAlgebra
  have hkToE_map : ∀ a : A_u.{u}, kToE (algebraMap A_u.{u} K a) =
      algebraMap B E (algebraMap A_u.{u} B a) := fun a => IsLocalization.map_eq _ a
  have hfinE : Module.Finite K E := by
    classical
    obtain ⟨s, hs⟩ := ‹Module.Finite A_u.{u} B›.fg_top
    refine ⟨⟨s.image (algebraMap B E), ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨b, ⟨_, ⟨n, rfl⟩⟩⟩, hb⟩ :=
      IsLocalization.surj (Submonoid.powers (algebraMap A_u.{u} B T_A)) x
    have hb_span : b ∈ Submodule.span A_u.{u} (s : Set B) := hs ▸ Submodule.mem_top
    have hE_span : algebraMap B E b ∈ Submodule.span K (s.image (algebraMap B E) : Set E) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb_span
      · intro z hz
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz))
      · simp only [map_zero]; exact Submodule.zero_mem _
      · intro x₁ x₂ _ _ hx₁ hx₂
        rw [map_add]
        exact Submodule.add_mem _ hx₁ hx₂
      · intro a z _ hz
        have hsmul : algebraMap B E (a • z) = (algebraMap A_u.{u} K a) • algebraMap B E z := by
          rw [Algebra.smul_def, map_mul, Algebra.smul_def, show algebraMap K E = kToE from rfl,
            hkToE_map]
        rw [hsmul]
        exact Submodule.smul_mem _ _ hz
    obtain ⟨u, hu⟩ :=
      IsLocalization.map_units K (⟨T_A ^ n, n, rfl⟩ : Submonoid.powers (T_A : A_u.{u}))
    have hx_eq : x = (↑u⁻¹ : K) • algebraMap B E b := by
      rw [Algebra.smul_def, show algebraMap K E = kToE from rfl]
      have hmul : kToE (↑u : K) = algebraMap B E ((algebraMap A_u.{u} B T_A) ^ n) := by
        dsimp at hu
        rw [hu, hkToE_map, map_pow]
      have hcalc : x * kToE (↑u : K) = algebraMap B E b := by
        rw [hmul]
        exact hb
      calc x = x * kToE ((↑u : K) * ↑u⁻¹) := by rw [u.mul_inv, map_one, mul_one]
        _ = (x * kToE (↑u : K)) * kToE ↑u⁻¹ := by rw [map_mul, mul_assoc]
        _ = kToE ↑u⁻¹ * algebraMap B E b := by rw [hcalc, mul_comm]
    rw [hx_eq]
    exact Submodule.smul_mem _ _ hE_span
  have hntE : Nontrivial E := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    rw [← Localization.mk_zero 1, ← Localization.mk_one, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists] at h
    obtain ⟨⟨_, ⟨n, rfl⟩⟩, hc⟩ := h
    have hpow : (algebraMap A_u.{u} B T_A) ^ n = 0 := by
      simpa using hc.symm
    rw [← map_pow] at hpow
    have hT0 : (T_A : A_u.{u}) ^ n = 0 := hinj (hpow.trans (map_zero _).symm)
    exact pow_ne_zero n T_A_ne_zero hT0
  let r := Module.finrank K E
  have hr : 0 < r := Module.finrank_pos
  exact ⟨hKE, r, hr, hkToE_map, ⟨(Module.finBasis K E).equivFun⟩⟩

lemma localization_tensor_iso_abstract {A B C K F E S₀ : Type u}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    [Field K] [Algebra A K]
    [CommRing F] [Algebra C F]
    [CommRing E] [Algebra B E] [Algebra K E]
    [CommRing S₀] [Algebra (B ⊗[A] C) S₀]
    (tA : A) (tC : C) (ht : algebraMap A C tA = tC)
    [IsLocalization.Away tA K]
    [IsLocalization.Away tC F]
    [IsLocalization.Away (algebraMap A B tA) E]
    [IsLocalization.Away (1 ⊗ₜ[A] tC : B ⊗[A] C) S₀]
    (hkE : ∀ a : A, algebraMap K E (algebraMap A K a) = algebraMap B E (algebraMap A B a))
    (r : ℕ) (eE : E ≃ₗ[K] (Fin r → K)) :
    ∃ (_ : Algebra F S₀), @Nonempty (S₀ ≃ₗ[F] (Fin r → F)) := by
  let B' := B ⊗[A] C
  let T_B' : B' := 1 ⊗ₜ[A] tC
  have hUnit_T_F : IsUnit (((algebraMap C F).comp (algebraMap A C)) tA) := by
    rw [RingHom.comp_apply, ht]
    exact IsLocalization.Away.algebraMap_isUnit tC
  let kToF : K →+* F := IsLocalization.Away.lift tA hUnit_T_F
  let _ : Algebra K F := kToF.toAlgebra
  have hkToF_map : ∀ a : A, kToF (algebraMap A K a) = algebraMap C F (algebraMap A C a) :=
    fun a => IsLocalization.Away.lift_eq tA hUnit_T_F a
  let incR : C →+* B' := Algebra.TensorProduct.includeRight.toRingHom
  let cToS₀ : C →+* S₀ := (algebraMap B' S₀).comp incR
  have hUnit_T_S₀ : IsUnit (cToS₀ tC) := by
    change IsUnit (algebraMap B' S₀ T_B')
    exact IsLocalization.Away.algebraMap_isUnit T_B'
  let fToS₀ : F →+* S₀ := IsLocalization.Away.lift tC hUnit_T_S₀
  let hFS₀ : Algebra F S₀ := fToS₀.toAlgebra
  have hfToS₀_map : ∀ c : C, fToS₀ (algebraMap C F c) = algebraMap B' S₀ (1 ⊗ₜ[A] c) :=
    fun c => IsLocalization.Away.lift_eq tC hUnit_T_S₀ c
  let _ : Algebra K S₀ := (fToS₀.comp kToF).toAlgebra
  have : IsScalarTower K F S₀ := IsScalarTower.of_algebraMap_eq' rfl
  let bToS₀ : B →+* S₀ := (algebraMap B' S₀).comp (algebraMap B B')
  have hUnit_T_E_S₀ : IsUnit (bToS₀ (algebraMap A B tA)) := by
    have heq : (algebraMap B' S₀) (algebraMap B B' (algebraMap A B tA)) =
        algebraMap B' S₀ T_B' := by
      congr 1
      change (algebraMap A B tA) ⊗ₜ[A] (1 : C) = 1 ⊗ₜ[A] tC
      rw [← ht]
      calc (algebraMap A B tA) ⊗ₜ[A] (1 : C)
          = (tA • (1 : B)) ⊗ₜ[A] (1 : C) := by rw [Algebra.smul_def, mul_one]
        _ = (1 : B) ⊗ₜ[A] (tA • (1 : C)) := TensorProduct.smul_tmul tA 1 1
        _ = 1 ⊗ₜ[A] (algebraMap A C tA) := by rw [Algebra.smul_def, mul_one]
    change IsUnit (algebraMap B' S₀ (algebraMap B B' (algebraMap A B tA)))
    rw [heq]
    exact IsLocalization.Away.algebraMap_isUnit T_B'
  let eToS₀ : E →+* S₀ := IsLocalization.Away.lift (algebraMap A B tA) hUnit_T_E_S₀
  have heToS₀_map : ∀ b : B, eToS₀ (algebraMap B E b) = algebraMap B' S₀ (b ⊗ₜ[A] 1) :=
    fun b => IsLocalization.Away.lift_eq (algebraMap A B tA) hUnit_T_E_S₀ b
  have heToS₀_compat : eToS₀.comp (algebraMap K E) = algebraMap K S₀ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers tA)
    ext a
    simp only [RingHom.comp_apply, hkE, heToS₀_map]
    change algebraMap B' S₀ ((algebraMap A B a) ⊗ₜ[A] 1) = fToS₀ (kToF (algebraMap A K a))
    rw [hkToF_map, hfToS₀_map]
    congr 1
    calc (algebraMap A B a) ⊗ₜ[A] (1 : C)
        = (a • (1 : B)) ⊗ₜ[A] (1 : C) := by rw [Algebra.smul_def, mul_one]
      _ = (1 : B) ⊗ₜ[A] (a • (1 : C)) := TensorProduct.smul_tmul a 1 1
      _ = 1 ⊗ₜ[A] (algebraMap A C a) := by rw [Algebra.smul_def, mul_one]
  let eToS₀Alg : E →ₐ[K] S₀ :=
    { toRingHom := eToS₀
      commutes' k := RingHom.congr_fun heToS₀_compat k }
  let fromTen : F ⊗[K] E →ₐ[F] S₀ :=
    Algebra.TensorProduct.lift (Algebra.ofId F S₀) eToS₀Alg (fun _ _ => mul_comm _ _)
  let aToTen : A →+* (F ⊗[K] E) := (algebraMap K (F ⊗[K] E)).comp (algebraMap A K)
  let _ : Algebra A (F ⊗[K] E) := aToTen.toAlgebra' (fun c x => by rw [mul_comm])
  let bToTenAlg : B →ₐ[A] (F ⊗[K] E) :=
    { toRingHom := (Algebra.TensorProduct.includeRight (R := K) (A := F) (B := E)).toRingHom.comp
        (algebraMap B E)
      commutes' a := by
        change (1 : F) ⊗ₜ[K] (algebraMap B E (algebraMap A B a)) =
          (algebraMap K (F ⊗[K] E)) (algebraMap A K a)
        rw [← hkE a, ← mul_one (algebraMap K E (algebraMap A K a)), ← Algebra.smul_def,
          ← TensorProduct.smul_tmul, Algebra.TensorProduct.algebraMap_apply,
          Algebra.smul_def, mul_one] }
  let cToTenAlg : C →ₐ[A] (F ⊗[K] E) :=
    { toRingHom := (Algebra.TensorProduct.includeLeft (S := K) (R := K) (A := F)
        (B := E)).toRingHom.comp (algebraMap C F)
      commutes' a := by
        change (algebraMap C F (algebraMap A C a)) ⊗ₜ[K] (1 : E) =
          (algebraMap K (F ⊗[K] E)) (algebraMap A K a)
        rw [← hkToF_map a]
        rfl }
  let b'ToTen : B' →ₐ[A] (F ⊗[K] E) :=
    Algebra.TensorProduct.lift bToTenAlg cToTenAlg (fun b c => by
      change ((1 : F) ⊗ₜ[K] algebraMap B E b) * (algebraMap C F c ⊗ₜ[K] (1 : E)) =
        (algebraMap C F c ⊗ₜ[K] (1 : E)) * ((1 : F) ⊗ₜ[K] algebraMap B E b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, one_mul, mul_one])
  have hb' : ∀ b c, b'ToTen (b ⊗ₜ[A] c) = (algebraMap C F c) ⊗ₜ[K] (algebraMap B E b) := by
    intro b c
    have h1 : b'ToTen (b ⊗ₜ[A] c) = bToTenAlg b * cToTenAlg c :=
      Algebra.TensorProduct.lift_tmul bToTenAlg cToTenAlg _ b c
    rw [h1]
    change ((1 : F) ⊗ₜ[K] algebraMap B E b) * (algebraMap C F c ⊗ₜ[K] (1 : E)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have hUnit_Ten : IsUnit (b'ToTen T_B') := by
    have heq : b'ToTen T_B' = (algebraMap C F tC) ⊗ₜ[K] (1 : E) := by
      change b'ToTen (1 ⊗ₜ[A] tC) = _
      rw [hb', map_one]
    rw [heq]
    obtain ⟨u, hu⟩ := IsLocalization.map_units F (⟨tC, 1, pow_one _⟩ : Submonoid.powers tC)
    refine ⟨⟨(↑u : F) ⊗ₜ[K] 1, (↑u⁻¹ : F) ⊗ₜ[K] 1, ?_, ?_⟩, ?_⟩
    · rw [Algebra.TensorProduct.tmul_mul_tmul, u.mul_inv, mul_one]; rfl
    · rw [Algebra.TensorProduct.tmul_mul_tmul, u.inv_mul, mul_one]; rfl
    · change (↑u : F) ⊗ₜ[K] (1 : E) = (algebraMap C F tC) ⊗ₜ[K] (1 : E)
      dsimp at hu; rw [hu]
  let toTen : S₀ →+* (F ⊗[K] E) := IsLocalization.Away.lift T_B' hUnit_Ten
  have htoTen_f : ∀ f : F, toTen (fToS₀ f) = f ⊗ₜ[K] 1 := by
    have hcomp : toTen.comp fToS₀ =
        (Algebra.TensorProduct.includeLeft (S := K) (R := K) (A := F) (B := E)).toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers tC)
      apply RingHom.ext; intro c
      simp only [RingHom.comp_apply, hfToS₀_map]
      change toTen (algebraMap B' S₀ (1 ⊗ₜ[A] c)) = (algebraMap C F c) ⊗ₜ[K] 1
      rw [IsLocalization.Away.lift_eq T_B' hUnit_Ten]
      change b'ToTen (1 ⊗ₜ[A] c) = (algebraMap C F c) ⊗ₜ[K] 1
      rw [hb', map_one]
    intro f
    exact RingHom.congr_fun hcomp f
  have hfromTen_tmul : ∀ f e, fromTen (f ⊗ₜ[K] e) = fToS₀ f * eToS₀ e :=
    fun f e => Algebra.TensorProduct.lift_tmul _ _ _ f e
  have hleft : ∀ x : S₀, fromTen (toTen x) = x := by
    have hcomp : fromTen.toRingHom.comp toTen = RingHom.id S₀ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers T_B')
      apply RingHom.ext; intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b c =>
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply]
        rw [IsLocalization.Away.lift_eq T_B' hUnit_Ten]
        change fromTen (b'ToTen (b ⊗ₜ[A] c)) = algebraMap B' S₀ (b ⊗ₜ[A] c)
        rw [hb', hfromTen_tmul, hfToS₀_map c, heToS₀_map b, ← map_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      | add x y hx hy =>
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply,
          map_add] at hx hy ⊢
        rw [hx, hy]
    intro x
    exact RingHom.congr_fun hcomp x
  have hright : ∀ y : F ⊗[K] E, toTen (fromTen y) = y := by
    have hcomp : toTen.comp fromTen.toRingHom = RingHom.id (F ⊗[K] E) := by
      apply Algebra.TensorProduct.ringHom_ext
      · apply IsLocalization.ringHom_ext (Submonoid.powers tC)
        apply RingHom.ext; intro c
        change toTen (fromTen ((algebraMap C F c) ⊗ₜ[K] 1)) = (algebraMap C F c) ⊗ₜ[K] 1
        rw [hfromTen_tmul, map_one, mul_one, htoTen_f]
      · apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap A B tA))
        apply RingHom.ext; intro b
        change toTen (fromTen (1 ⊗ₜ[K] algebraMap B E b)) = 1 ⊗ₜ[K] algebraMap B E b
        rw [hfromTen_tmul, map_one, one_mul, heToS₀_map, IsLocalization.Away.lift_eq T_B' hUnit_Ten]
        change b'ToTen (b ⊗ₜ[A] 1) = 1 ⊗ₜ[K] algebraMap B E b
        rw [hb', map_one]
    intro y
    exact RingHom.congr_fun hcomp y
  let eS : S₀ ≃ₗ[F] (F ⊗[K] E) :=
    { toFun := toTen
      invFun := fromTen
      left_inv := hleft
      right_inv := hright
      map_add' := toTen.map_add
      map_smul' f s := by
        simp only [RingHom.id_apply]
        change toTen (fToS₀ f * s) = f • toTen s
        rw [map_mul, htoTen_f f]
        have hsmul : f • toTen s = (f ⊗ₜ[K] (1 : E)) * toTen s := by
          rw [Algebra.smul_def]
          rfl
        rw [hsmul] }
  exact ⟨hFS₀, ⟨eS.trans ((AlgebraTensorModule.congr (LinearEquiv.refl F F) eE).trans
    (TensorProduct.piScalarRight K F F (Fin r)))⟩⟩

lemma localization_tensor_free_over_F_A {B : Type u} [CommRing B] [Algebra A_u.{u} B]
    (hinj : Function.Injective (algebraMap A_u.{u} B)) [Module.Finite A_u.{u} B] :
    ∃ (_ : Algebra F_A.{u} (Localization.Away (1 ⊗ₜ[A_u.{u}] T_C : B ⊗[A_u.{u}] C_u.{u})))
      (r : ℕ), 0 < r ∧
        @Nonempty ((Localization.Away (1 ⊗ₜ[A_u.{u}] T_C : B ⊗[A_u.{u}] C_u.{u})) ≃ₗ[F_A.{u}]
          (Fin r → F_A.{u})) := by
  let _ : Field (Localization.Away (T_A : A_u.{u})) := isField_localization_away_T_A.toField
  have : IsLocalization.Away (T_C : C_u.{u}) F_A.{u} := isLocalization_away_T_C_F_A
  obtain ⟨hKE, r, hr, hkE, ⟨eE⟩⟩ := e_localization_finite_pos hinj
  let _ := hKE
  obtain ⟨hAlg, ⟨e⟩⟩ := localization_tensor_iso_abstract (F := F_A.{u})
    (S₀ := Localization.Away (1 ⊗ₜ[A_u.{u}] T_C : B ⊗[A_u.{u}] C_u.{u}))
    T_A T_C algebraMap_A_u_C_u_T_A hkE r eE
  exact ⟨hAlg, r, hr, ⟨e⟩⟩

lemma no_gorenstein_extension {B : Type u} [CommRing B] [Algebra A_u.{u} B]
    (hinj : Function.Injective (algebraMap A_u.{u} B))
    [Module.Finite A_u.{u} B] (hgor : OMA.S_mo_180785.IsGorenstein B) : False := by
  obtain ⟨d, hd⟩ := hasInjectiveDimensionLE_tensor_C_u hgor
  let B' := B ⊗[A_u.{u}] C_u.{u}
  let T_B' : B' := 1 ⊗ₜ[A_u.{u}] T_C
  let S₀ := Localization.Away T_B'
  have : IsNoetherianRing B' := isNoetherianRing_tensor_C_u
  have hloc : HasInjectiveDimensionLE ((ModuleCat.of B' B').localizedModule
      (Submonoid.powers T_B')) d :=
    ModuleCat.localizedModule_hasInjectiveDimensionLE d (Submonoid.powers T_B')
      (ModuleCat.of B' B')
  have hS₀_inj : HasInjectiveDimensionLE (ModuleCat.of S₀ S₀) d :=
    (localizedModule_self_hasInjectiveDimensionLE_iff (Submonoid.powers T_B') d).mpr hloc
  obtain ⟨hAlg, r, hr, ⟨e⟩⟩ := localization_tensor_free_over_F_A hinj
  exact not_hasInjectiveDimensionLE_of_free_over_F_A hAlg r hr e d hS₀_inj

end Step5

end MO180785

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180785.main) := by
  intro h
  obtain ⟨B, hRing, hAlg, hinj, hfin, hgor⟩ := h MO180785.A_u MO180785.ringKrullDim_A_u
  have : Module.Finite MO180785.A_u B := hfin
  exact MO180785.no_gorenstein_extension hinj hgor
