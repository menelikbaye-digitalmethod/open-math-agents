import OMAStatements.S_mo_472315

open CategoryTheory Limits

namespace MO472315Proof

abbrev P : Type := MvPolynomial (Fin 3) ℚ

noncomputable def ev0 : P →+* ℚ := MvPolynomial.eval 0

noncomputable def pMax : Ideal P := RingHom.ker ev0

lemma ev0_surjective : Function.Surjective ev0 :=
  fun q => ⟨MvPolynomial.C q, by simp [ev0]⟩

instance pMax_isMaximal : pMax.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective ev0 ev0_surjective

instance pMax_isPrime : pMax.IsPrime := pMax_isMaximal.isPrime

abbrev R : Type := Localization.AtPrime pMax

instance instIsRegularLocalRingR : IsRegularLocalRing R :=
  IsRegularRing.isRegularLocalRing_localization pMax

instance instCharZeroR : CharZero R := by
  have hinj : Function.Injective (algebraMap ℚ R) := RingHom.injective (algebraMap ℚ R)
  exact charZero_of_injective_algebraMap hinj

noncomputable def xVar (i : Fin 3) : R :=
  algebraMap P R (MvPolynomial.X i)

noncomputable def evR : R →+* ℚ :=
  IsLocalization.lift (M := pMax.primeCompl) (g := ev0) (fun s => by
    have hs : ev0 s.1 ≠ 0 := s.2
    exact isUnit_iff_ne_zero.mpr hs)

lemma evR_algebraMap (f : P) : evR (algebraMap P R f) = ev0 f :=
  IsLocalization.lift_eq _ f

lemma evR_surjective : Function.Surjective evR := by
  intro q
  exact ⟨algebraMap P R (MvPolynomial.C q), by simp [evR_algebraMap, ev0]⟩

lemma evR_xVar (i : Fin 3) : evR (xVar i) = 0 := by
  simp [xVar, evR_algebraMap, ev0]

lemma ker_evR_eq_maximalIdeal : RingHom.ker evR = IsLocalRing.maximalIdeal R := by
  have hmax : (RingHom.ker evR).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective evR evR_surjective
  exact IsLocalRing.eq_maximalIdeal hmax

-- Dual numbers in 3 variables over Q: Q x (Fin 3 -> Q) with (c, d) * (c', d') = (c*c', c•d' + c'•d)
structure D3 : Type where
  val : ℚ
  eps : Fin 3 → ℚ

lemma D3.ext {a b : D3} (h1 : a.val = b.val) (h2 : a.eps = b.eps) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

instance : Zero D3 := ⟨⟨0, fun _ => 0⟩⟩
instance : One D3 := ⟨⟨1, fun _ => 0⟩⟩
instance : Add D3 := ⟨fun a b => ⟨a.val + b.val, fun i => a.eps i + b.eps i⟩⟩
instance : Neg D3 := ⟨fun a => ⟨-a.val, fun i => -a.eps i⟩⟩
instance : Mul D3 := ⟨fun a b => ⟨a.val * b.val, fun i => a.val * b.eps i + b.val * a.eps i⟩⟩

@[simp] lemma D3.zero_val : (0 : D3).val = 0 := rfl
@[simp] lemma D3.zero_eps (i : Fin 3) : (0 : D3).eps i = 0 := rfl
@[simp] lemma D3.one_val : (1 : D3).val = 1 := rfl
@[simp] lemma D3.one_eps (i : Fin 3) : (1 : D3).eps i = 0 := rfl
@[simp] lemma D3.add_val (a b : D3) : (a + b).val = a.val + b.val := rfl
@[simp] lemma D3.add_eps (a b : D3) (i : Fin 3) : (a + b).eps i = a.eps i + b.eps i := rfl
@[simp] lemma D3.neg_val (a : D3) : (-a).val = -a.val := rfl
@[simp] lemma D3.neg_eps (a : D3) (i : Fin 3) : (-a).eps i = -a.eps i := rfl
@[simp] lemma D3.mul_val (a b : D3) : (a * b).val = a.val * b.val := rfl
@[simp] lemma D3.mul_eps (a b : D3) (i : Fin 3) :
    (a * b).eps i = a.val * b.eps i + b.val * a.eps i := rfl

instance : CommRing D3 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by apply D3.ext; simp [add_assoc]; funext i; simp [add_assoc]
  zero_add a := by apply D3.ext; simp; funext i; simp
  add_zero a := by apply D3.ext; simp; funext i; simp
  neg_add_cancel a := by apply D3.ext; simp; funext i; simp
  add_comm a b := by apply D3.ext; simp [add_comm]; funext i; simp [add_comm]
  mul_assoc a b c := by
    apply D3.ext
    · simp [mul_assoc]
    · funext i; simp; ring
  one_mul a := by apply D3.ext; simp; funext i; simp
  mul_one a := by apply D3.ext; simp; funext i; simp
  left_distrib a b c := by
    apply D3.ext
    · simp [mul_add]
    · funext i; simp; ring
  right_distrib a b c := by
    apply D3.ext
    · simp [add_mul]
    · funext i; simp; ring
  zero_mul a := by apply D3.ext; simp; funext i; simp
  mul_zero a := by apply D3.ext; simp; funext i; simp
  mul_comm a b := by
    apply D3.ext
    · simp [mul_comm]
    · funext i; simp; ring

def D3.ofRat : ℚ →+* D3 where
  toFun q := ⟨q, fun _ => 0⟩
  map_one' := rfl
  map_mul' a b := by apply D3.ext; rfl; funext i; simp
  map_zero' := rfl
  map_add' a b := by apply D3.ext; rfl; funext i; simp

def D3.toRat : D3 →+* ℚ where
  toFun d := d.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma D3.isUnit_of_val_ne_zero (d : D3) (h : d.val ≠ 0) : IsUnit d := by
  refine ⟨⟨d, ⟨d.val⁻¹, fun i => -(d.val⁻¹ * d.val⁻¹) * d.eps i⟩, ?_, ?_⟩, rfl⟩
  · apply D3.ext
    · exact mul_inv_cancel₀ h
    · funext i
      change d.val * (-(d.val⁻¹ * d.val⁻¹) * d.eps i) + d.val⁻¹ * d.eps i = 0
      field_simp [h]
      ring
  · apply D3.ext
    · exact inv_mul_cancel₀ h
    · funext i
      change d.val⁻¹ * d.eps i + d.val * (-(d.val⁻¹ * d.val⁻¹) * d.eps i) = 0
      field_simp [h]
      ring

noncomputable def psiP : P →+* D3 :=
  MvPolynomial.eval₂Hom D3.ofRat (fun i => ⟨0, Pi.single i 1⟩)

lemma toRat_psiP (f : P) : D3.toRat (psiP f) = ev0 f := by
  have hcomp : D3.toRat.comp psiP = ev0 := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp [psiP, D3.toRat, D3.ofRat, ev0]
    · intro i
      simp [psiP, D3.toRat, ev0]
  exact RingHom.congr_fun hcomp f

noncomputable def psiR : R →+* D3 :=
  IsLocalization.lift (M := pMax.primeCompl) (g := psiP) (fun s => by
    apply D3.isUnit_of_val_ne_zero
    change D3.toRat (psiP s.1) ≠ 0
    rw [toRat_psiP]
    exact s.2)

lemma psiR_algebraMap (f : P) : psiR (algebraMap P R f) = psiP f :=
  IsLocalization.lift_eq _ f

lemma loc_mul_mk (f : P) (s : pMax.primeCompl) :
    algebraMap P R s.1 * Localization.mk f s = algebraMap P R f := by
  rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
    Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp⟩

lemma toRat_psiR (r : R) : (psiR r).val = evR r := by
  induction r using Localization.induction_on with
  | H data =>
    rcases data with ⟨f, s⟩
    have hmul : algebraMap P R s.1 * Localization.mk f s = algebraMap P R f :=
      loc_mul_mk f s
    have h1 := congrArg (fun z => D3.toRat (psiR z)) hmul
    have h2 := congrArg evR hmul
    simp only [map_mul, psiR_algebraMap, evR_algebraMap, toRat_psiP] at h1 h2
    have hs : ev0 s.1 ≠ 0 := s.2
    exact mul_left_cancel₀ hs (h1.trans h2.symm)

lemma psiR_xVar (i : Fin 3) : psiR (xVar i) = ⟨0, Pi.single i 1⟩ := by
  simp [xVar, psiR_algebraMap, psiP]

-- The simple R-module K0 = Q with R acting via evR
abbrev K0 : Type := ℚ

noncomputable instance instModuleRK0 : Module R K0 :=
  Module.compHom ℚ evR

lemma smul_K0 (r : R) (q : K0) : r • q = evR r * q := rfl

lemma length_R_K0 : Module.length R K0 = 1 := by
  let _ : Algebra R ℚ := evR.toAlgebra
  have _ : IsScalarTower R ℚ K0 := ⟨fun r q x => by
    change (evR r * q) * x = evR r * (q * x)
    ring⟩
  rw [Module.length_eq_of_surjective (S := R) (R := ℚ) (M := K0) evR_surjective]
  rw [Module.length_eq_finrank ℚ K0]
  simp

-- Module N = Fin 2 -> K0
abbrev NMod : Type := Fin 2 → K0

lemma length_R_NMod : Module.length R NMod = 2 := by
  rw [Module.length_pi]
  simp [length_R_K0]

lemma isFiniteLength_NMod : IsFiniteLength R NMod := by
  rw [← Module.length_ne_top_iff, length_R_NMod]
  simp

-- Module M = NMod x NMod with D3-action lifted along psiR
structure MMod : Type where
  u : NMod
  v : NMod

lemma MMod.ext {a b : MMod} (h1 : a.u = b.u) (h2 : a.v = b.v) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

instance : Zero MMod := ⟨⟨0, 0⟩⟩
instance : Add MMod := ⟨fun a b => ⟨a.u + b.u, a.v + b.v⟩⟩
instance : Neg MMod := ⟨fun a => ⟨-a.u, -a.v⟩⟩

@[simp] lemma MMod.zero_u : (0 : MMod).u = 0 := rfl
@[simp] lemma MMod.zero_v : (0 : MMod).v = 0 := rfl
@[simp] lemma MMod.add_u (a b : MMod) : (a + b).u = a.u + b.u := rfl
@[simp] lemma MMod.add_v (a b : MMod) : (a + b).v = a.v + b.v := rfl
@[simp] lemma MMod.neg_u (a : MMod) : (-a).u = -a.u := rfl
@[simp] lemma MMod.neg_v (a : MMod) : (-a).v = -a.v := rfl

instance : AddCommGroup MMod where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by apply MMod.ext <;> simp [add_assoc]
  zero_add a := by apply MMod.ext <;> simp
  add_zero a := by apply MMod.ext <;> simp
  neg_add_cancel a := by apply MMod.ext <;> simp
  add_comm a b := by apply MMod.ext <;> simp [add_comm]

@[simp] lemma MMod.sub_u (a b : MMod) : (a - b).u = a.u - b.u := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl
@[simp] lemma MMod.sub_v (a b : MMod) : (a - b).v = a.v - b.v := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl

def matAction (d : Fin 3 → ℚ) (v : NMod) : NMod
  | 0 => d 0 * v 0 + d 1 * v 1
  | 1 => d 0 * v 1 + d 2 * v 0

instance : SMul D3 MMod :=
  ⟨fun d m => ⟨fun j => d.val * m.u j + matAction d.eps m.v j, fun j => d.val * m.v j⟩⟩

@[simp] lemma MMod.smul_u (d : D3) (m : MMod) (j : Fin 2) :
    (d • m).u j = d.val * m.u j + matAction d.eps m.v j := rfl
@[simp] lemma MMod.smul_v (d : D3) (m : MMod) (j : Fin 2) :
    (d • m).v j = d.val * m.v j := rfl

instance instModuleD3MMod : Module D3 MMod where
  one_smul m := by
    apply MMod.ext <;> funext j
    · fin_cases j <;> simp [matAction]
    · simp
  mul_smul d₁ d₂ m := by
    apply MMod.ext <;> funext j
    · fin_cases j <;> simp [matAction] <;> ring
    · simp; ring
  smul_zero d := by
    apply MMod.ext <;> funext j
    · fin_cases j <;> simp [matAction]
    · simp
  smul_add d m₁ m₂ := by
    apply MMod.ext <;> funext j
    · fin_cases j <;> simp [matAction] <;> ring
    · simp; ring
  add_smul d₁ d₂ m := by
    apply MMod.ext <;> funext j
    · fin_cases j <;> simp [matAction] <;> ring
    · simp; ring
  zero_smul m := by
    apply MMod.ext <;> funext j
    · fin_cases j <;> simp [matAction]
    · simp

noncomputable instance instModuleRMMod : Module R MMod :=
  Module.compHom MMod psiR

lemma smul_xVar_MMod (i : Fin 3) (m : MMod) :
    xVar i • m = ⟨matAction (Pi.single i 1) m.v, 0⟩ := by
  change psiR (xVar i) • m = _
  rw [psiR_xVar]
  apply MMod.ext <;> funext j
  · simp
  · simp

lemma smul_x0_MMod (m : MMod) : xVar 0 • m = ⟨m.v, 0⟩ := by
  rw [smul_xVar_MMod]
  apply MMod.ext
  · funext j; fin_cases j <;> simp [matAction]
  · rfl

lemma smul_x1_MMod (m : MMod) : xVar 1 • m = ⟨![m.v 1, 0], 0⟩ := by
  rw [smul_xVar_MMod]
  apply MMod.ext
  · funext j; fin_cases j <;> simp [matAction]
  · rfl

lemma smul_x2_MMod (m : MMod) : xVar 2 • m = ⟨![0, m.v 0], 0⟩ := by
  rw [smul_xVar_MMod]
  apply MMod.ext
  · funext j; fin_cases j <;> simp [matAction]
  · rfl

-- Short exact sequence 0 -> (Fin 1 -> NMod) -> MMod -> (Fin 1 -> NMod) -> 0
noncomputable def fSES : (Fin 1 → NMod) →ₗ[R] MMod where
  toFun a := ⟨a 0, 0⟩
  map_add' _ _ := by apply MMod.ext <;> simp
  map_smul' r a := by
    apply MMod.ext <;> funext j
    · change evR r * a 0 j = (psiR r).val * a 0 j + matAction (psiR r).eps 0 j
      have hval : (psiR r).val = evR r := toRat_psiR r
      fin_cases j <;> simp [matAction, hval]
    · change (0 : ℚ) = (psiR r).val * 0
      simp

noncomputable def gSES : MMod →ₗ[R] (Fin 1 → NMod) where
  toFun m _ := m.v
  map_add' _ _ := by ext; rfl
  map_smul' r m := by
    ext _ j
    change (psiR r).val * m.v j = evR r * m.v j
    rw [toRat_psiR r]

lemma fSES_injective : Function.Injective fSES := by
  intro a b h
  funext i
  fin_cases i
  exact congrArg MMod.u h

lemma gSES_surjective : Function.Surjective gSES := by
  intro b
  exact ⟨⟨0, b 0⟩, by funext i; fin_cases i; rfl⟩

lemma exact_fSES_gSES : Function.Exact fSES gSES := by
  intro m
  constructor
  · intro hm
    have hv : m.v = 0 := congrFun hm 0
    refine ⟨fun _ => m.u, ?_⟩
    apply MMod.ext
    · rfl
    · exact hv.symm
  · rintro ⟨a, rfl⟩
    funext i
    rfl

lemma length_R_MMod : Module.length R MMod = 4 := by
  have h := Module.length_eq_add_of_exact fSES gSES fSES_injective gSES_surjective exact_fSES_gSES
  rw [h, Module.length_pi, Module.length_pi]
  simp [length_R_K0]
  norm_num

-- Now construct the Koszul projective resolution of ResidueField R over R!
noncomputable def d1 : (Fin 3 → R) →ₗ[R] R where
  toFun v := xVar 0 * v 0 + xVar 1 * v 1 + xVar 2 * v 2
  map_add' a b := by dsimp; ring
  map_smul' r a := by dsimp; ring

@[simp] lemma d1_apply (v : Fin 3 → R) :
    d1 v = xVar 0 * v 0 + xVar 1 * v 1 + xVar 2 * v 2 := rfl

noncomputable def d2 : (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun w
    | 0 => -(xVar 1 * w 0) - xVar 2 * w 1
    | 1 => xVar 0 * w 0 - xVar 2 * w 2
    | 2 => xVar 0 * w 1 + xVar 1 * w 2
  map_add' a b := by
    funext i; fin_cases i <;> dsimp <;> ring
  map_smul' r a := by
    funext i; fin_cases i <;> dsimp <;> ring

@[simp] lemma d2_apply_0 (w : Fin 3 → R) : d2 w 0 = -(xVar 1 * w 0) - xVar 2 * w 1 := rfl
@[simp] lemma d2_apply_1 (w : Fin 3 → R) : d2 w 1 = xVar 0 * w 0 - xVar 2 * w 2 := rfl
@[simp] lemma d2_apply_2 (w : Fin 3 → R) : d2 w 2 = xVar 0 * w 1 + xVar 1 * w 2 := rfl

noncomputable def d3 : R →ₗ[R] (Fin 3 → R) where
  toFun c
    | 0 => xVar 2 * c
    | 1 => -(xVar 1 * c)
    | 2 => xVar 0 * c
  map_add' a b := by
    funext i; fin_cases i <;> dsimp <;> ring
  map_smul' r a := by
    funext i; fin_cases i <;> dsimp <;> ring

@[simp] lemma d3_apply_0 (c : R) : d3 c 0 = xVar 2 * c := rfl
@[simp] lemma d3_apply_1 (c : R) : d3 c 1 = -(xVar 1 * c) := rfl
@[simp] lemma d3_apply_2 (c : R) : d3 c 2 = xVar 0 * c := rfl

lemma d1_comp_d2 : d1.comp d2 = 0 := by
  apply LinearMap.ext; intro w
  dsimp [d1, d2]
  ring

lemma d2_comp_d3 : d2.comp d3 = 0 := by
  apply LinearMap.ext; intro c; funext i
  fin_cases i <;> dsimp [d2, d3] <;> ring

-- Monomial divisibility helpers in P = MvPolynomial (Fin 3) Q
lemma exists_mul_X_of_coeff_zero {i : Fin 3} {f : P}
    (h : ∀ m : Fin 3 →₀ ℕ, m i = 0 → MvPolynomial.coeff m f = 0) :
    ∃ q : P, f = MvPolynomial.X i * q := by
  let q : P := ∑ m ∈ f.support,
    MvPolynomial.monomial (m - Finsupp.single i 1) (MvPolynomial.coeff m f)
  refine ⟨q, ?_⟩
  ext m
  rw [MvPolynomial.coeff_X_mul']
  by_cases hi : i ∈ m.support
  · rw [if_pos hi]
    have hmi : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    have hsub : ∀ x ∈ f.support, (x - Finsupp.single i 1 = m - Finsupp.single i 1 ↔ x = m) := by
      intro x hx
      have hx0 : x i ≠ 0 := fun h0 => MvPolynomial.mem_support_iff.mp hx (h x h0)
      constructor
      · intro heq
        ext j
        have h1 := Finsupp.ext_iff.mp heq j
        simp only [Finsupp.tsub_apply] at h1
        by_cases hj : j = i
        · subst hj; rw [Finsupp.single_eq_same] at h1; omega
        · rw [Finsupp.single_apply, if_neg (Ne.symm hj)] at h1; simpa using h1
      · intro heq; rw [heq]
    rw [Finset.sum_congr rfl (fun x hx => by rw [if_congr (hsub x hx) rfl rfl])]
    by_cases hm : m ∈ f.support
    · simp [hm]
    · simp [hm, MvPolynomial.notMem_support_iff.mp hm]
  · rw [if_neg hi]
    have hm0 : m i = 0 := Finsupp.notMem_support_iff.mp hi
    exact h m hm0

lemma split_X {i : Fin 3} (f : P) :
    ∃ (f0 f1 : P), f = f0 + MvPolynomial.X i * f1 ∧
      ∀ m : Fin 3 →₀ ℕ, m i ≠ 0 → MvPolynomial.coeff m f0 = 0 := by
  let f0 : P := ∑ m ∈ f.support.filter (fun m => m i = 0),
    MvPolynomial.monomial m (MvPolynomial.coeff m f)
  have hf0 : ∀ m : Fin 3 →₀ ℕ, m i ≠ 0 → MvPolynomial.coeff m f0 = 0 := by
    intro m hm
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro x hx
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro hxm
    rw [hxm] at hx
    exact hm (Finset.mem_filter.mp hx).2
  have hdiff : ∀ m : Fin 3 →₀ ℕ, m i = 0 → MvPolynomial.coeff m (f - f0) = 0 := by
    intro m hm
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hmem : m ∈ f.support
    · have hmem' : m ∈ f.support.filter (fun m => m i = 0) :=
        Finset.mem_filter.mpr ⟨hmem, hm⟩
      simp [hmem']
    · have hnot : m ∉ f.support.filter (fun m => m i = 0) := fun h => hmem (Finset.mem_filter.mp h).1
      simp [hnot, MvPolynomial.notMem_support_iff.mp hmem]
  obtain ⟨f1, hf1⟩ := exists_mul_X_of_coeff_zero hdiff
  exact ⟨f0, f1, by linear_combination hf1, hf0⟩

lemma X_dvd_of_X_mul_eq_X_mul {i j : Fin 3} (hij : i ≠ j) {a b : P}
    (h : MvPolynomial.X i * a = MvPolynomial.X j * b) :
    ∃ q : P, a = MvPolynomial.X j * q ∧ b = MvPolynomial.X i * q := by
  have ha0 : ∀ m : Fin 3 →₀ ℕ, m j = 0 → MvPolynomial.coeff m a = 0 := by
    intro m hm
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single i 1 + m)) h
    rw [MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul'] at hc
    have hnotmem : j ∉ (Finsupp.single i 1 + m).support := by
      rw [Finsupp.notMem_support_iff]
      simp [Finsupp.single_eq_of_ne hij.symm, hm]
    rw [if_neg hnotmem] at hc
    exact hc
  obtain ⟨q, hq⟩ := exists_mul_X_of_coeff_zero ha0
  refine ⟨q, hq, ?_⟩
  have hmul : MvPolynomial.X j * (MvPolynomial.X i * q) = MvPolynomial.X j * b := by
    calc MvPolynomial.X j * (MvPolynomial.X i * q)
        = MvPolynomial.X i * (MvPolynomial.X j * q) := by ring
      _ = MvPolynomial.X i * a := by rw [← hq]
      _ = MvPolynomial.X j * b := h
  exact (mul_left_cancel₀ (MvPolynomial.X_ne_zero j) hmul).symm

lemma ker_ev0_poly (f : P) (hf : ev0 f = 0) :
    ∃ a b c : P, f = MvPolynomial.X 0 * a + MvPolynomial.X 1 * b + MvPolynomial.X 2 * c := by
  obtain ⟨f0, a, hfa, hf0⟩ := split_X (i := 0) f
  obtain ⟨g0, b, hgb, hg0⟩ := split_X (i := 1) f0
  have hg0_0 : ∀ m : Fin 3 →₀ ℕ, m 0 ≠ 0 → MvPolynomial.coeff m g0 = 0 := by
    intro m hm0
    have h1 := hf0 m hm0
    by_cases hm1 : m 1 = 0
    · have hc := congrArg (MvPolynomial.coeff m) hgb
      rw [h1, MvPolynomial.coeff_add, MvPolynomial.coeff_X_mul'] at hc
      have hnotmem : (1 : Fin 3) ∉ m.support := Finsupp.notMem_support_iff.mpr hm1
      rw [if_neg hnotmem, add_zero] at hc
      exact hc.symm
    · exact hg0 m hm1
  have hc0 : ∀ m : Fin 3 →₀ ℕ, m 2 = 0 → MvPolynomial.coeff m g0 = 0 := by
    intro m hm2
    by_cases hm0 : m 0 = 0
    · by_cases hm1 : m 1 = 0
      · have hm : m = 0 := by
          ext j; fin_cases j <;> assumption
        subst hm
        have hev : MvPolynomial.constantCoeff g0 = 0 := by
          have hfg : MvPolynomial.constantCoeff f = MvPolynomial.constantCoeff g0 := by
            have := congrArg ev0 (hfa.trans (by rw [hgb]))
            simpa [ev0] using this
          have hf' : MvPolynomial.constantCoeff f = 0 := by
            simpa [ev0] using hf
          rw [← hfg, hf']
        rw [← MvPolynomial.constantCoeff_eq]
        exact hev
      · exact hg0 m hm1
    · exact hg0_0 m hm0
  obtain ⟨c, hc⟩ := exists_mul_X_of_coeff_zero hc0
  exact ⟨a, b, c, by rw [hfa, hgb, hc]; ring⟩

lemma algebraMap_P_R_injective : Function.Injective (algebraMap P R) :=
  IsLocalization.injective R
    (le_nonZeroDivisors_of_noZeroDivisors (S := pMax.primeCompl) (fun h => absurd pMax.zero_mem h))

lemma exact_d1_evR : ∀ r : R, evR r = 0 → ∃ v : Fin 3 → R, d1 v = r := by
  intro r hr
  induction r using Localization.induction_on with
  | H data =>
    rcases data with ⟨f, s⟩
    have hmul : algebraMap P R s.1 * Localization.mk f s = algebraMap P R f :=
      loc_mul_mk f s
    have hf0 : ev0 f = 0 := by
      have := congrArg evR hmul
      simp only [map_mul, hr, mul_zero, evR_algebraMap] at this
      exact this.symm
    obtain ⟨a, b, c, hfabc⟩ := ker_ev0_poly f hf0
    refine ⟨![Localization.mk a s, Localization.mk b s, Localization.mk c s], ?_⟩
    have hs_unit : IsUnit (algebraMap P R s.1) := IsLocalization.map_units R s
    apply hs_unit.mul_left_cancel
    rw [hmul, hfabc]
    have hd1_eval : d1 ![Localization.mk a s, Localization.mk b s, Localization.mk c s] =
        algebraMap P R (MvPolynomial.X 0) * Localization.mk a s +
        algebraMap P R (MvPolynomial.X 1) * Localization.mk b s +
        algebraMap P R (MvPolynomial.X 2) * Localization.mk c s := rfl
    rw [hd1_eval]
    simp only [mul_add, ← mul_assoc]
    have h1 : algebraMap P R s.1 * algebraMap P R (MvPolynomial.X 0) * Localization.mk a s =
        algebraMap P R (MvPolynomial.X 0) * algebraMap P R a := by
      rw [mul_comm (algebraMap P R s.1), mul_assoc, loc_mul_mk]
    have h2 : algebraMap P R s.1 * algebraMap P R (MvPolynomial.X 1) * Localization.mk b s =
        algebraMap P R (MvPolynomial.X 1) * algebraMap P R b := by
      rw [mul_comm (algebraMap P R s.1), mul_assoc, loc_mul_mk]
    have h3 : algebraMap P R s.1 * algebraMap P R (MvPolynomial.X 2) * Localization.mk c s =
        algebraMap P R (MvPolynomial.X 2) * algebraMap P R c := by
      rw [mul_comm (algebraMap P R s.1), mul_assoc, loc_mul_mk]
    rw [h1, h2, h3]
    simp [map_add, map_mul]

lemma clear_denom1 (r : R) :
    ∃ (a : P) (s : pMax.primeCompl), Localization.mk a s = r := by
  induction r using Localization.induction_on with
  | H data => exact ⟨data.1, data.2, rfl⟩

lemma clear_denom3 (v : Fin 3 → R) :
    ∃ (s : pMax.primeCompl) (f : Fin 3 → P),
      ∀ i, algebraMap P R s.1 * v i = algebraMap P R (f i) := by
  obtain ⟨a0, s0, h0⟩ := clear_denom1 (v 0)
  obtain ⟨a1, s1, h1⟩ := clear_denom1 (v 1)
  obtain ⟨a2, s2, h2⟩ := clear_denom1 (v 2)
  refine ⟨s0 * s1 * s2, ![a0 * s1.1 * s2.1, a1 * s0.1 * s2.1, a2 * s0.1 * s1.1], ?_⟩
  intro i
  fin_cases i
  · dsimp; rw [← h0]; simp only [map_mul]
    calc algebraMap P R s0.1 * algebraMap P R s1.1 * algebraMap P R s2.1 * Localization.mk a0 s0
        = (algebraMap P R s0.1 * Localization.mk a0 s0) * algebraMap P R s1.1 * algebraMap P R s2.1 := by ring
      _ = algebraMap P R a0 * algebraMap P R s1.1 * algebraMap P R s2.1 := by rw [loc_mul_mk]
  · dsimp; rw [← h1]; simp only [map_mul]
    calc algebraMap P R s0.1 * algebraMap P R s1.1 * algebraMap P R s2.1 * Localization.mk a1 s1
        = (algebraMap P R s1.1 * Localization.mk a1 s1) * algebraMap P R s0.1 * algebraMap P R s2.1 := by ring
      _ = algebraMap P R a1 * algebraMap P R s0.1 * algebraMap P R s2.1 := by rw [loc_mul_mk]
  · dsimp; rw [← h2]; simp only [map_mul]
    calc algebraMap P R s0.1 * algebraMap P R s1.1 * algebraMap P R s2.1 * Localization.mk a2 s2
        = (algebraMap P R s2.1 * Localization.mk a2 s2) * algebraMap P R s0.1 * algebraMap P R s1.1 := by ring
      _ = algebraMap P R a2 * algebraMap P R s0.1 * algebraMap P R s1.1 := by rw [loc_mul_mk]

lemma exact_d2_d1 : ∀ v : Fin 3 → R, d1 v = 0 → ∃ w : Fin 3 → R, d2 w = v := by
  intro v hv
  obtain ⟨s, f, hf⟩ := clear_denom3 v
  have hpoly : MvPolynomial.X 0 * f 0 + MvPolynomial.X 1 * f 1 + MvPolynomial.X 2 * f 2 = 0 := by
    apply algebraMap_P_R_injective
    simp only [map_add, map_mul, map_zero]
    rw [← hf 0, ← hf 1, ← hf 2]
    have hmul : algebraMap P R s.1 * d1 v = 0 := by rw [hv, mul_zero]
    rw [d1_apply] at hmul
    change _ = (0 : R)
    have h0 : xVar 0 = algebraMap P R (MvPolynomial.X 0) := rfl
    have h1 : xVar 1 = algebraMap P R (MvPolynomial.X 1) := rfl
    have h2 : xVar 2 = algebraMap P R (MvPolynomial.X 2) := rfl
    rw [h0, h1, h2] at hmul
    linear_combination hmul
  obtain ⟨b0, b1, hb, hb0⟩ := split_X (i := 0) (f 1)
  obtain ⟨c0, c1, hc, hc0⟩ := split_X (i := 0) (f 2)
  have h0eq : MvPolynomial.X 1 * b0 = MvPolynomial.X 2 * (-c0) := by
    ext m
    by_cases hm0 : m 0 = 0
    · have hcoeff := congrArg (MvPolynomial.coeff m) hpoly
      rw [hb, hc] at hcoeff
      have hX0 : MvPolynomial.coeff m (MvPolynomial.X 0 * (f 0 + MvPolynomial.X 1 * b1 + MvPolynomial.X 2 * c1)) = 0 := by
        rw [MvPolynomial.coeff_X_mul']
        have hnotmem : (0 : Fin 3) ∉ m.support := Finsupp.notMem_support_iff.mpr hm0
        rw [if_neg hnotmem]
      have hre : MvPolynomial.X 0 * f 0 + MvPolynomial.X 1 * (b0 + MvPolynomial.X 0 * b1) +
          MvPolynomial.X 2 * (c0 + MvPolynomial.X 0 * c1) =
          MvPolynomial.X 0 * (f 0 + MvPolynomial.X 1 * b1 + MvPolynomial.X 2 * c1) +
          (MvPolynomial.X 1 * b0 + MvPolynomial.X 2 * c0) := by ring
      rw [hre, MvPolynomial.coeff_add, hX0, zero_add, MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at hcoeff
      rw [mul_neg, MvPolynomial.coeff_neg]
      linarith
    · rw [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul']
      split_ifs with h1 h2 h2
      · rw [hb0 _ (by simp [Finsupp.tsub_apply, hm0]), MvPolynomial.coeff_neg,
            hc0 _ (by simp [Finsupp.tsub_apply, hm0]), neg_zero]
      · rw [hb0 _ (by simp [Finsupp.tsub_apply, hm0])]
      · rw [MvPolynomial.coeff_neg, hc0 _ (by simp [Finsupp.tsub_apply, hm0]), neg_zero]
      · rfl
  obtain ⟨w2, hw2b, hw2c⟩ := X_dvd_of_X_mul_eq_X_mul (by decide : (1 : Fin 3) ≠ 2) h0eq
  have hc0eq : c0 = -(MvPolynomial.X 1 * w2) := by linear_combination -hw2c
  have hf0eq : f 0 = -(MvPolynomial.X 1 * b1) - MvPolynomial.X 2 * c1 := by
    apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 3))
    linear_combination hpoly - MvPolynomial.X 1 * hb - MvPolynomial.X 2 * hc -
      MvPolynomial.X 1 * hw2b - MvPolynomial.X 2 * hc0eq
  refine ⟨![Localization.mk b1 s, Localization.mk c1 s, Localization.mk (-w2) s], ?_⟩
  funext i
  have hs_unit : IsUnit (algebraMap P R s.1) := IsLocalization.map_units R s
  apply hs_unit.mul_left_cancel
  rw [hf i]
  fin_cases i
  · change algebraMap P R s.1 * d2 ![Localization.mk b1 s, Localization.mk c1 s, Localization.mk (-w2) s] 0 =
      algebraMap P R (f 0)
    rw [d2_apply_0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hf0eq, map_sub, map_neg, map_mul, map_mul]
    have hx1 : xVar 1 = algebraMap P R (MvPolynomial.X 1) := rfl
    have hx2 : xVar 2 = algebraMap P R (MvPolynomial.X 2) := rfl
    rw [hx1, hx2]
    have h1 : algebraMap P R s.1 * (-(algebraMap P R (MvPolynomial.X 1) * Localization.mk b1 s) -
        algebraMap P R (MvPolynomial.X 2) * Localization.mk c1 s) =
        -(algebraMap P R (MvPolynomial.X 1) * (algebraMap P R s.1 * Localization.mk b1 s)) -
        algebraMap P R (MvPolynomial.X 2) * (algebraMap P R s.1 * Localization.mk c1 s) := by ring
    rw [h1, loc_mul_mk, loc_mul_mk]
  · change algebraMap P R s.1 * d2 ![Localization.mk b1 s, Localization.mk c1 s, Localization.mk (-w2) s] 1 =
      algebraMap P R (f 1)
    rw [d2_apply_1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hb, hw2b, map_add, map_mul, map_mul]
    have hx0 : xVar 0 = algebraMap P R (MvPolynomial.X 0) := rfl
    have hx2 : xVar 2 = algebraMap P R (MvPolynomial.X 2) := rfl
    rw [hx0, hx2]
    have h1 : algebraMap P R s.1 * (algebraMap P R (MvPolynomial.X 0) * Localization.mk b1 s -
        algebraMap P R (MvPolynomial.X 2) * Localization.mk (-w2) s) =
        algebraMap P R (MvPolynomial.X 0) * (algebraMap P R s.1 * Localization.mk b1 s) -
        algebraMap P R (MvPolynomial.X 2) * (algebraMap P R s.1 * Localization.mk (-w2) s) := by ring
    rw [h1, loc_mul_mk, loc_mul_mk, map_neg]
    ring
  · change algebraMap P R s.1 * d2 ![Localization.mk b1 s, Localization.mk c1 s, Localization.mk (-w2) s] 2 =
      algebraMap P R (f 2)
    rw [d2_apply_2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hc, hc0eq, map_add, map_neg, map_mul, map_mul]
    have hx0 : xVar 0 = algebraMap P R (MvPolynomial.X 0) := rfl
    have hx1 : xVar 1 = algebraMap P R (MvPolynomial.X 1) := rfl
    rw [hx0, hx1]
    have h1 : algebraMap P R s.1 * (algebraMap P R (MvPolynomial.X 0) * Localization.mk c1 s +
        algebraMap P R (MvPolynomial.X 1) * Localization.mk (-w2) s) =
        algebraMap P R (MvPolynomial.X 0) * (algebraMap P R s.1 * Localization.mk c1 s) +
        algebraMap P R (MvPolynomial.X 1) * (algebraMap P R s.1 * Localization.mk (-w2) s) := by ring
    rw [h1, loc_mul_mk, loc_mul_mk, map_neg]
    ring

lemma exact_d3_d2 : ∀ w : Fin 3 → R, d2 w = 0 → ∃ c : R, d3 c = w := by
  intro w hw
  obtain ⟨s, f, hf⟩ := clear_denom3 w
  have heq0 : -(MvPolynomial.X 1 * f 0) - MvPolynomial.X 2 * f 1 = 0 := by
    apply algebraMap_P_R_injective
    simp only [map_sub, map_neg, map_mul, map_zero]
    rw [← hf 0, ← hf 1]
    have hmul : algebraMap P R s.1 * (d2 w 0) = 0 := by rw [hw]; simp
    rw [d2_apply_0] at hmul
    have hx1 : xVar 1 = algebraMap P R (MvPolynomial.X 1) := rfl
    have hx2 : xVar 2 = algebraMap P R (MvPolynomial.X 2) := rfl
    rw [hx1, hx2] at hmul
    linear_combination hmul
  have heq1 : MvPolynomial.X 0 * f 0 - MvPolynomial.X 2 * f 2 = 0 := by
    apply algebraMap_P_R_injective
    simp only [map_sub, map_mul, map_zero]
    rw [← hf 0, ← hf 2]
    have hmul : algebraMap P R s.1 * (d2 w 1) = 0 := by rw [hw]; simp
    rw [d2_apply_1] at hmul
    have hx0 : xVar 0 = algebraMap P R (MvPolynomial.X 0) := rfl
    have hx2 : xVar 2 = algebraMap P R (MvPolynomial.X 2) := rfl
    rw [hx0, hx2] at hmul
    linear_combination hmul
  have h02 : MvPolynomial.X 0 * f 0 = MvPolynomial.X 2 * f 2 := by linear_combination heq1
  obtain ⟨q, hq0, hq2⟩ := X_dvd_of_X_mul_eq_X_mul (by decide : (0 : Fin 3) ≠ 2) h02
  have hq1 : f 1 = -(MvPolynomial.X 1 * q) := by
    apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (2 : Fin 3))
    linear_combination -heq0 - MvPolynomial.X 1 * hq0
  refine ⟨Localization.mk q s, ?_⟩
  funext i
  have hs_unit : IsUnit (algebraMap P R s.1) := IsLocalization.map_units R s
  apply hs_unit.mul_left_cancel
  rw [hf i]
  fin_cases i
  · change algebraMap P R s.1 * d3 (Localization.mk q s) 0 = algebraMap P R (f 0)
    rw [d3_apply_0, hq0, map_mul]
    have hx2 : xVar 2 = algebraMap P R (MvPolynomial.X 2) := rfl
    rw [hx2]
    calc algebraMap P R s.1 * (algebraMap P R (MvPolynomial.X 2) * Localization.mk q s)
        = algebraMap P R (MvPolynomial.X 2) * (algebraMap P R s.1 * Localization.mk q s) := by ring
      _ = algebraMap P R (MvPolynomial.X 2) * algebraMap P R q := by rw [loc_mul_mk]
  · change algebraMap P R s.1 * d3 (Localization.mk q s) 1 = algebraMap P R (f 1)
    rw [d3_apply_1, hq1, map_neg, map_mul]
    have hx1 : xVar 1 = algebraMap P R (MvPolynomial.X 1) := rfl
    rw [hx1]
    calc algebraMap P R s.1 * -(algebraMap P R (MvPolynomial.X 1) * Localization.mk q s)
        = -(algebraMap P R (MvPolynomial.X 1) * (algebraMap P R s.1 * Localization.mk q s)) := by ring
      _ = -(algebraMap P R (MvPolynomial.X 1) * algebraMap P R q) := by rw [loc_mul_mk]
  · change algebraMap P R s.1 * d3 (Localization.mk q s) 2 = algebraMap P R (f 2)
    rw [d3_apply_2, hq2, map_mul]
    have hx0 : xVar 0 = algebraMap P R (MvPolynomial.X 0) := rfl
    rw [hx0]
    calc algebraMap P R s.1 * (algebraMap P R (MvPolynomial.X 0) * Localization.mk q s)
        = algebraMap P R (MvPolynomial.X 0) * (algebraMap P R s.1 * Localization.mk q s) := by ring
      _ = algebraMap P R (MvPolynomial.X 0) * algebraMap P R q := by rw [loc_mul_mk]

lemma d3_injective : Function.Injective d3 := by
  intro c1 c2 h
  have h0 : xVar 2 * c1 = xVar 2 * c2 := congrFun h 0
  have hdiff : xVar 2 * (c1 - c2) = 0 := by linear_combination h0
  have hnz : xVar 2 ≠ 0 := by
    intro hz
    have := algebraMap_P_R_injective (hz.trans (map_zero _).symm)
    exact MvPolynomial.X_ne_zero 2 this
  have hdom : IsDomain R := IsLocalization.isDomain_localization
    (le_nonZeroDivisors_of_noZeroDivisors (S := pMax.primeCompl) (fun h => absurd pMax.zero_mem h))
  have hc : c1 - c2 = 0 := (mul_eq_zero.mp hdiff).resolve_left hnz
  exact sub_eq_zero.mp hc

-- Koszul chain complex in ModuleCat.{0} R
noncomputable def koszulX : ℕ → ModuleCat.{0} R
  | 0 => ModuleCat.of R R
  | 1 => ModuleCat.of R (Fin 3 → R)
  | 2 => ModuleCat.of R (Fin 3 → R)
  | 3 => ModuleCat.of R R
  | _ + 4 => ModuleCat.of R PUnit

noncomputable def koszulD : (i j : ℕ) → koszulX i ⟶ koszulX j
  | 1, 0 => ModuleCat.ofHom d1
  | 2, 1 => ModuleCat.ofHom d2
  | 3, 2 => ModuleCat.ofHom d3
  | _, _ => 0

lemma koszulD_comp_0 : koszulD 2 1 ≫ koszulD 1 0 = 0 := by
  change ModuleCat.ofHom d2 ≫ ModuleCat.ofHom d1 = 0
  rw [← ModuleCat.ofHom_comp, d1_comp_d2]
  rfl

lemma koszulD_comp_1 : koszulD 3 2 ≫ koszulD 2 1 = 0 := by
  change ModuleCat.ofHom d3 ≫ ModuleCat.ofHom d2 = 0
  rw [← ModuleCat.ofHom_comp, d2_comp_d3]
  rfl

noncomputable def koszulComplex : ChainComplex (ModuleCat.{0} R) ℕ where
  X := koszulX
  d := koszulD
  shape i j hij := by
    match i, j with
    | 1, 0 => exfalso; exact hij rfl
    | 2, 1 => exfalso; exact hij rfl
    | 3, 2 => exfalso; exact hij rfl
    | 0, _ => rfl
    | 1, _ + 1 => rfl
    | 2, 0 => rfl
    | 2, _ + 2 => rfl
    | 3, 0 => rfl
    | 3, 1 => rfl
    | 3, _ + 3 => rfl
    | _ + 4, _ => rfl
  d_comp_d' i j k hij hjk := by
    have hi : i = k + 2 := by
      change j + 1 = i at hij
      change k + 1 = j at hjk
      omega
    have hj : j = k + 1 := hjk.symm
    subst hi; subst hj
    match k with
    | 0 => exact koszulD_comp_0
    | 1 => exact koszulD_comp_1
    | m + 2 =>
      have h0 : koszulD (m + 4) (m + 3) = 0 := rfl
      rw [h0, Limits.zero_comp]

-- IsLocalRing.residue R as R-linear map R -> ResidueField R
noncomputable def residueLin : R →ₗ[R] IsLocalRing.ResidueField R :=
  (IsLocalRing.maximalIdeal R).mkQ

lemma residueLin_comp_d1 : residueLin.comp d1 = 0 := by
  apply LinearMap.ext
  intro v
  change (IsLocalRing.maximalIdeal R).mkQ (d1 v) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← ker_evR_eq_maximalIdeal, RingHom.mem_ker]
  dsimp [d1]
  simp [evR_xVar]

lemma koszulProjective (n : ℕ) : Projective (koszulComplex.X n) := by
  match n with
  | 0 => change Projective (ModuleCat.of R R); infer_instance
  | 1 => change Projective (ModuleCat.of R (Fin 3 → R)); infer_instance
  | 2 => change Projective (ModuleCat.of R (Fin 3 → R)); infer_instance
  | 3 => change Projective (ModuleCat.of R R); infer_instance
  | _ + 4 =>
    change Projective (ModuleCat.of R PUnit)
    exact IsZero.projective (ModuleCat.isZero_iff_subsingleton.mpr inferInstance)

noncomputable def koszulPi :
    koszulComplex ⟶ (ChainComplex.single₀ (ModuleCat.{0} R)).obj
      (ModuleCat.of R (IsLocalRing.ResidueField R)) :=
  (ChainComplex.toSingle₀Equiv koszulComplex _).symm
    ⟨ModuleCat.ofHom residueLin, ModuleCat.hom_ext residueLin_comp_d1⟩

lemma koszulPi_f_zero : koszulPi.f 0 = ModuleCat.ofHom residueLin :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero (C := koszulComplex)
    (ModuleCat.ofHom residueLin) (ModuleCat.hom_ext residueLin_comp_d1)

lemma koszulRes_quasiIsoAt_zero : QuasiIsoAt koszulPi 0 := by
  rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
  · constructor
    · rw [ShortComplex.moduleCat_exact_iff]
      intro (r : R) hr
      have hr' : evR r = 0 := by
        change (koszulPi.f 0) r = 0 at hr
        rw [koszulPi_f_zero] at hr
        change (IsLocalRing.maximalIdeal R).mkQ r = 0 at hr
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← ker_evR_eq_maximalIdeal] at hr
        exact hr
      exact exact_d1_evR r hr'
    · rw [ModuleCat.epi_iff_surjective]
      change Function.Surjective (koszulPi.f 0)
      rw [koszulPi_f_zero]
      exact Submodule.mkQ_surjective _
  all_goals rfl

lemma koszulRes_quasiIsoAt_succ (m : ℕ) : QuasiIsoAt koszulPi (m + 1) := by
  rw [quasiIsoAt_iff_exactAt' _ (m + 1) (ChainComplex.exactAt_succ_single_obj _ _)]
  rw [HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp)]
  rw [ShortComplex.moduleCat_exact_iff]
  match m with
  | 0 => exact exact_d2_d1
  | 1 => exact exact_d3_d2
  | 2 =>
    intro c hc
    have hc0 : c = 0 := d3_injective (hc.trans (map_zero d3).symm)
    exact ⟨PUnit.unit, by rw [hc0]; rfl⟩
  | _ + 3 =>
    intro (x : PUnit) _
    cases x
    exact ⟨PUnit.unit, rfl⟩

noncomputable def koszulRes : ProjectiveResolution (ModuleCat.of R (IsLocalRing.ResidueField R)) where
  complex := koszulComplex
  projective := koszulProjective
  π := koszulPi
  quasiIso := ⟨fun n => by
    cases n with
    | zero => exact koszulRes_quasiIsoAt_zero
    | succ m => exact koszulRes_quasiIsoAt_succ m⟩

-- Concrete tensor complex for any R-module X
noncomputable def tensorPiEquiv (X : Type) [AddCommGroup X] [Module R X] :
    TensorProduct R X (Fin 3 → R) ≃ₗ[R] (Fin 3 → X) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (LinearMap.mk₂ R (fun (x : X) (v : Fin 3 → R) (i : Fin 3) => v i • x)
      (fun x1 x2 v => by funext i; simp [smul_add])
      (fun r x v => by funext i; simp [smul_smul, mul_comm])
      (fun x v1 v2 => by funext i; simp [add_smul])
      (fun r x v => by funext i; simp [smul_smul])))
    { toFun := fun f =>
        f 0 ⊗ₜ[R] (Pi.single 0 1 : Fin 3 → R) +
        f 1 ⊗ₜ[R] (Pi.single 1 1 : Fin 3 → R) +
        f 2 ⊗ₜ[R] (Pi.single 2 1 : Fin 3 → R)
      map_add' := fun f g => by
        simp only [Pi.add_apply, TensorProduct.add_tmul]
        abel
      map_smul' := fun r f => by
        simp only [Pi.smul_apply, RingHom.id_apply, TensorProduct.smul_tmul', smul_add] }
    (by
      apply LinearMap.ext; intro f; funext i
      fin_cases i <;> simp)
    (by
      apply TensorProduct.ext
      apply LinearMap.ext; intro x; apply LinearMap.ext; intro v
      have hv : v = v 0 • (Pi.single 0 1 : Fin 3 → R) +
          v 1 • (Pi.single 1 1 : Fin 3 → R) +
          v 2 • (Pi.single 2 1 : Fin 3 → R) := by
        funext i; fin_cases i <;> simp
      change (v 0 • x) ⊗ₜ[R] (Pi.single 0 1 : Fin 3 → R) +
          (v 1 • x) ⊗ₜ[R] (Pi.single 1 1 : Fin 3 → R) +
          (v 2 • x) ⊗ₜ[R] (Pi.single 2 1 : Fin 3 → R) = x ⊗ₜ[R] v
      calc (v 0 • x) ⊗ₜ[R] (Pi.single 0 1 : Fin 3 → R) +
            (v 1 • x) ⊗ₜ[R] (Pi.single 1 1 : Fin 3 → R) +
            (v 2 • x) ⊗ₜ[R] (Pi.single 2 1 : Fin 3 → R)
          = x ⊗ₜ[R] (v 0 • (Pi.single 0 1 : Fin 3 → R)) +
            x ⊗ₜ[R] (v 1 • (Pi.single 1 1 : Fin 3 → R)) +
            x ⊗ₜ[R] (v 2 • (Pi.single 2 1 : Fin 3 → R)) := by
              simp only [TensorProduct.smul_tmul]
        _ = x ⊗ₜ[R] (v 0 • (Pi.single 0 1 : Fin 3 → R) +
            v 1 • (Pi.single 1 1 : Fin 3 → R) +
            v 2 • (Pi.single 2 1 : Fin 3 → R)) := by
              simp only [TensorProduct.tmul_add]
        _ = x ⊗ₜ[R] v := by rw [← hv])

noncomputable def diff1 (X : Type) [AddCommGroup X] [Module R X] : (Fin 3 → X) →ₗ[R] X where
  toFun v := xVar 0 • v 0 + xVar 1 • v 1 + xVar 2 • v 2
  map_add' a b := by dsimp; simp only [smul_add]; abel
  map_smul' r a := by
    dsimp
    simp only [smul_add, smul_smul, mul_comm]

@[simp] lemma diff1_apply (X : Type) [AddCommGroup X] [Module R X] (v : Fin 3 → X) :
    diff1 X v = xVar 0 • v 0 + xVar 1 • v 1 + xVar 2 • v 2 := rfl

noncomputable def diff2 (X : Type) [AddCommGroup X] [Module R X] : (Fin 3 → X) →ₗ[R] (Fin 3 → X) where
  toFun w
    | 0 => -(xVar 1 • w 0) - xVar 2 • w 1
    | 1 => xVar 0 • w 0 - xVar 2 • w 2
    | 2 => xVar 0 • w 1 + xVar 1 • w 2
  map_add' a b := by
    funext i; fin_cases i <;> dsimp <;> simp only [smul_add] <;> abel
  map_smul' r a := by
    funext i; fin_cases i <;> dsimp <;> simp only [smul_add, smul_sub, smul_neg, smul_smul, mul_comm]

@[simp] lemma diff2_apply_0 (X : Type) [AddCommGroup X] [Module R X] (w : Fin 3 → X) :
    diff2 X w 0 = -(xVar 1 • w 0) - xVar 2 • w 1 := rfl
@[simp] lemma diff2_apply_1 (X : Type) [AddCommGroup X] [Module R X] (w : Fin 3 → X) :
    diff2 X w 1 = xVar 0 • w 0 - xVar 2 • w 2 := rfl
@[simp] lemma diff2_apply_2 (X : Type) [AddCommGroup X] [Module R X] (w : Fin 3 → X) :
    diff2 X w 2 = xVar 0 • w 1 + xVar 1 • w 2 := rfl

noncomputable def diff3 (X : Type) [AddCommGroup X] [Module R X] : X →ₗ[R] (Fin 3 → X) where
  toFun c
    | 0 => xVar 2 • c
    | 1 => -(xVar 1 • c)
    | 2 => xVar 0 • c
  map_add' a b := by
    funext i; fin_cases i <;> dsimp <;> simp only [smul_add] <;> abel
  map_smul' r a := by
    funext i; fin_cases i <;> dsimp <;> simp only [smul_neg, smul_smul, mul_comm]

@[simp] lemma diff3_apply_0 (X : Type) [AddCommGroup X] [Module R X] (c : X) :
    diff3 X c 0 = xVar 2 • c := rfl
@[simp] lemma diff3_apply_1 (X : Type) [AddCommGroup X] [Module R X] (c : X) :
    diff3 X c 1 = -(xVar 1 • c) := rfl
@[simp] lemma diff3_apply_2 (X : Type) [AddCommGroup X] [Module R X] (c : X) :
    diff3 X c 2 = xVar 0 • c := rfl

lemma diff1_comp_diff2 (X : Type) [AddCommGroup X] [Module R X] :
    (diff1 X).comp (diff2 X) = 0 := by
  apply LinearMap.ext; intro w
  change diff1 X (diff2 X w) = 0
  rw [diff1_apply, diff2_apply_0, diff2_apply_1, diff2_apply_2]
  simp only [smul_add, smul_sub, smul_neg, smul_smul]
  have h01 : xVar 0 * xVar 1 = xVar 1 * xVar 0 := mul_comm _ _
  have h02 : xVar 0 * xVar 2 = xVar 2 * xVar 0 := mul_comm _ _
  have h12 : xVar 1 * xVar 2 = xVar 2 * xVar 1 := mul_comm _ _
  rw [h01, h02, h12]
  abel

lemma diff2_comp_diff3 (X : Type) [AddCommGroup X] [Module R X] :
    (diff2 X).comp (diff3 X) = 0 := by
  apply LinearMap.ext; intro c; funext i
  fin_cases i
  · change diff2 X (diff3 X c) 0 = 0
    rw [diff2_apply_0, diff3_apply_0, diff3_apply_1]
    simp only [smul_neg, smul_smul, mul_comm (xVar 1) (xVar 2)]; abel
  · change diff2 X (diff3 X c) 1 = 0
    rw [diff2_apply_1, diff3_apply_0, diff3_apply_2]
    simp only [smul_smul, mul_comm (xVar 0) (xVar 2)]; abel
  · change diff2 X (diff3 X c) 2 = 0
    rw [diff2_apply_2, diff3_apply_1, diff3_apply_2]
    simp only [smul_neg, smul_smul, mul_comm (xVar 0) (xVar 1)]; abel

noncomputable def concreteX (X : Type) [AddCommGroup X] [Module R X] : ℕ → ModuleCat.{0} R
  | 0 => ModuleCat.of R X
  | 1 => ModuleCat.of R (Fin 3 → X)
  | 2 => ModuleCat.of R (Fin 3 → X)
  | 3 => ModuleCat.of R X
  | _ + 4 => ModuleCat.of R PUnit

noncomputable def concreteD (X : Type) [AddCommGroup X] [Module R X] :
    (i j : ℕ) → concreteX X i ⟶ concreteX X j
  | 1, 0 => ModuleCat.ofHom (diff1 X)
  | 2, 1 => ModuleCat.ofHom (diff2 X)
  | 3, 2 => ModuleCat.ofHom (diff3 X)
  | _, _ => 0

lemma concreteD_comp_0 (X : Type) [AddCommGroup X] [Module R X] :
    concreteD X 2 1 ≫ concreteD X 1 0 = 0 := by
  change ModuleCat.ofHom (diff2 X) ≫ ModuleCat.ofHom (diff1 X) = 0
  rw [← ModuleCat.ofHom_comp, diff1_comp_diff2]
  rfl

lemma concreteD_comp_1 (X : Type) [AddCommGroup X] [Module R X] :
    concreteD X 3 2 ≫ concreteD X 2 1 = 0 := by
  change ModuleCat.ofHom (diff3 X) ≫ ModuleCat.ofHom (diff2 X) = 0
  rw [← ModuleCat.ofHom_comp, diff2_comp_diff3]
  rfl

noncomputable def concreteComplex (X : Type) [AddCommGroup X] [Module R X] :
    ChainComplex (ModuleCat.{0} R) ℕ where
  X := concreteX X
  d := concreteD X
  shape i j hij := by
    match i, j with
    | 1, 0 => exfalso; exact hij rfl
    | 2, 1 => exfalso; exact hij rfl
    | 3, 2 => exfalso; exact hij rfl
    | 0, _ => rfl
    | 1, _ + 1 => rfl
    | 2, 0 => rfl
    | 2, _ + 2 => rfl
    | 3, 0 => rfl
    | 3, 1 => rfl
    | 3, _ + 3 => rfl
    | _ + 4, _ => rfl
  d_comp_d' i j k hij hjk := by
    have hi : i = k + 2 := by
      change j + 1 = i at hij
      change k + 1 = j at hjk
      omega
    have hj : j = k + 1 := hjk.symm
    subst hi; subst hj
    match k with
    | 0 => exact concreteD_comp_0 X
    | 1 => exact concreteD_comp_1 X
    | m + 2 =>
      have h0 : concreteD X (m + 4) (m + 3) = 0 := rfl
      rw [h0, Limits.zero_comp]

noncomputable def tensorKoszulIso (X : Type) [AddCommGroup X] [Module R X] :
    (((MonoidalCategory.tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R X)).mapHomologicalComplex _).obj
      koszulComplex ≅ concreteComplex X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => match n with
      | 0 => (TensorProduct.rid R X).toModuleIso
      | 1 => (tensorPiEquiv X).toModuleIso
      | 2 => (tensorPiEquiv X).toModuleIso
      | 3 => (TensorProduct.rid R X).toModuleIso
      | _ + 4 =>
        (LinearEquiv.ofSubsingleton (TensorProduct R X PUnit) PUnit).toModuleIso)
    (by
      intro i j hij
      have hi : i = j + 1 := hij.symm
      subst hi
      match j with
      | 0 =>
        apply ModuleCat.hom_ext
        apply TensorProduct.ext
        apply LinearMap.ext; intro x; apply LinearMap.ext; intro v
        change xVar 0 • (v 0 • x) + xVar 1 • (v 1 • x) + xVar 2 • (v 2 • x) =
          (xVar 0 * v 0 + xVar 1 * v 1 + xVar 2 * v 2) • x
        simp only [add_smul, smul_smul]
      | 1 =>
        apply ModuleCat.hom_ext
        apply TensorProduct.ext
        apply LinearMap.ext; intro x; apply LinearMap.ext; intro w; funext k
        fin_cases k
        · change -(xVar 1 • (w 0 • x)) - xVar 2 • (w 1 • x) =
            (-(xVar 1 * w 0) - xVar 2 * w 1) • x
          simp only [sub_smul, neg_smul, smul_smul]
        · change xVar 0 • (w 0 • x) - xVar 2 • (w 2 • x) =
            (xVar 0 * w 0 - xVar 2 * w 2) • x
          simp only [sub_smul, smul_smul]
        · change xVar 0 • (w 1 • x) + xVar 1 • (w 2 • x) =
            (xVar 0 * w 1 + xVar 1 * w 2) • x
          simp only [add_smul, smul_smul]
      | 2 =>
        apply ModuleCat.hom_ext
        apply TensorProduct.ext
        apply LinearMap.ext; intro x; apply LinearMap.ext; intro (c : R); funext k
        fin_cases k
        · change xVar 2 • (c • x) = (xVar 2 * c) • x
          simp only [smul_smul]
        · change -(xVar 1 • (c • x)) = (-(xVar 1 * c)) • x
          simp only [neg_smul, smul_smul]
        · change xVar 0 • (c • x) = (xVar 0 * c) • x
          simp only [smul_smul]
      | m + 3 =>
        have hd1 : (concreteComplex X).d (m + 4) (m + 3) = 0 := rfl
        have hd2 : koszulComplex.d (m + 4) (m + 3) = 0 := rfl
        change _ ≫ (concreteComplex X).d (m + 4) (m + 3) =
          (((MonoidalCategory.tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R X)).map
            (koszulComplex.d (m + 4) (m + 3))) ≫ _
        rw [hd1, hd2, Functor.map_zero]
        exact Limits.comp_zero.trans Limits.zero_comp.symm)

-- Homology length formula for a short complex A --f--> B --g--> C
lemma length_shortComplex_homology (S : ShortComplex (ModuleCat.{0} R)) :
    Module.length R S.homology + Module.length R (LinearMap.range S.f.hom) +
      Module.length R (LinearMap.range S.g.hom) = Module.length R S.X₂ := by
  have hiso : S.homology ≅ ModuleCat.of R
      (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    S.moduleCatHomologyIso
  rw [hiso.toLinearEquiv.length_eq]
  have h1 : Module.length R S.X₂ =
      Module.length R (LinearMap.ker S.g.hom) + Module.length R (LinearMap.range S.g.hom) :=
    Module.length_eq_add_of_exact (LinearMap.ker S.g.hom).subtype S.g.hom.rangeRestrict
      (Submodule.subtype_injective _) S.g.hom.surjective_rangeRestrict
      (fun x => by simp [LinearMap.rangeRestrict, Subtype.ext_iff])
  have h2 : Module.length R (LinearMap.ker S.g.hom) =
      Module.length R (LinearMap.range S.moduleCatToCycles) +
      Module.length R (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    Module.length_eq_add_of_exact
      (LinearMap.range S.moduleCatToCycles).subtype
      (LinearMap.range S.moduleCatToCycles).mkQ
      (Submodule.subtype_injective _)
      (Submodule.mkQ_surjective _)
      (LinearMap.exact_subtype_mkQ _)
  let toRange : LinearMap.range S.moduleCatToCycles →ₗ[R] LinearMap.range S.f.hom :=
    { toFun := fun y => ⟨y.1.1, by
        rcases y.2 with ⟨a, ha⟩
        exact ⟨a, congrArg Subtype.val ha⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrange : LinearMap.range S.moduleCatToCycles ≃ₗ[R] LinearMap.range S.f.hom :=
    LinearEquiv.ofBijective toRange
      ⟨by
        intro a b hab
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun z : LinearMap.range S.f.hom => z.1) hab,
       by
        rintro ⟨y, a, rfl⟩
        exact ⟨⟨⟨S.f.hom a, S.moduleCat_zero_apply a⟩, ⟨a, rfl⟩⟩, rfl⟩⟩
  rw [h1, h2, hrange.length_eq]
  abel

lemma betti_eq_concrete_homology_length (X : Type) [AddCommGroup X] [Module R X] (i : ℕ) :
    OMA.S_mo_472315.betti R X i = Module.length R ((concreteComplex X).homology i) := by
  unfold OMA.S_mo_472315.betti
  let iso1 := koszulRes.isoLeftDerivedObj
    ((MonoidalCategory.tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R X)) i
  let iso2 := (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) i).mapIso
    (tensorKoszulIso X)
  exact (iso1 ≪≫ iso2).toLinearEquiv.length_eq

lemma betti_eq_zero_of_ge_four (X : Type) [AddCommGroup X] [Module R X] (i : ℕ) (hi : 4 ≤ i) :
    OMA.S_mo_472315.betti R X i = 0 := by
  rw [betti_eq_concrete_homology_length]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hzero : IsZero ((concreteComplex X).X (k + 4)) := by
    change IsZero (ModuleCat.of R PUnit)
    exact ModuleCat.isZero_iff_subsingleton.mpr inferInstance
  have hex : (concreteComplex X).ExactAt (k + 4) :=
    ShortComplex.exact_of_isZero_X₂ _ hzero
  have hhzero : IsZero ((concreteComplex X).homology (k + 4)) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp hex
  have _ : Subsingleton ((concreteComplex X).homology (k + 4)) :=
    ModuleCat.isZero_iff_subsingleton.mp hhzero
  exact Module.length_eq_zero

lemma tsum_betti_eq (X : Type) [AddCommGroup X] [Module R X] :
    (∑' i : ℕ, OMA.S_mo_472315.betti R X i) =
      OMA.S_mo_472315.betti R X 0 + OMA.S_mo_472315.betti R X 1 +
      OMA.S_mo_472315.betti R X 2 + OMA.S_mo_472315.betti R X 3 := by
  rw [tsum_eq_sum (s := Finset.range 4)]
  · simp [Finset.sum_range_succ, add_assoc]
  · intro i hi
    simp only [Finset.mem_range, not_lt] at hi
    exact betti_eq_zero_of_ge_four X i hi

-- Generic length equations for degrees 0, 1, 2, 3 of concreteComplex X
lemma concrete_homology_length_0 (X : Type) [AddCommGroup X] [Module R X] :
    Module.length R ((concreteComplex X).homology 0) + Module.length R (LinearMap.range (diff1 X)) =
      Module.length R X := by
  let S := (concreteComplex X).sc' 1 0 0
  have hiso : (concreteComplex X).homology 0 ≅ S.homology :=
    (concreteComplex X).homologyIsoSc' 1 0 0 (by simp) (by simp)
  rw [hiso.toLinearEquiv.length_eq]
  have h := length_shortComplex_homology S
  have hrg : Module.length R (LinearMap.range S.g.hom) = 0 := by
    have hg0 : S.g.hom = 0 := rfl
    rw [hg0, LinearMap.range_zero]
    exact Module.length_bot
  rw [hrg, add_zero] at h
  exact h

lemma concrete_homology_length_1 (X : Type) [AddCommGroup X] [Module R X] :
    Module.length R ((concreteComplex X).homology 1) +
      Module.length R (LinearMap.range (diff2 X)) +
      Module.length R (LinearMap.range (diff1 X)) =
      Module.length R (Fin 3 → X) := by
  let S := (concreteComplex X).sc' 2 1 0
  have hiso : (concreteComplex X).homology 1 ≅ S.homology :=
    (concreteComplex X).homologyIsoSc' 2 1 0 (by simp) (by simp)
  rw [hiso.toLinearEquiv.length_eq]
  exact length_shortComplex_homology S

lemma concrete_homology_length_2 (X : Type) [AddCommGroup X] [Module R X] :
    Module.length R ((concreteComplex X).homology 2) +
      Module.length R (LinearMap.range (diff3 X)) +
      Module.length R (LinearMap.range (diff2 X)) =
      Module.length R (Fin 3 → X) := by
  let S := (concreteComplex X).sc' 3 2 1
  have hiso : (concreteComplex X).homology 2 ≅ S.homology :=
    (concreteComplex X).homologyIsoSc' 3 2 1 (by simp) (by simp)
  rw [hiso.toLinearEquiv.length_eq]
  exact length_shortComplex_homology S

lemma concrete_homology_length_3 (X : Type) [AddCommGroup X] [Module R X] :
    Module.length R ((concreteComplex X).homology 3) +
      Module.length R (LinearMap.range (diff3 X)) =
      Module.length R X := by
  let S := (concreteComplex X).sc' 4 3 2
  have hiso : (concreteComplex X).homology 3 ≅ S.homology :=
    (concreteComplex X).homologyIsoSc' 4 3 2 (by simp) (by simp)
  rw [hiso.toLinearEquiv.length_eq]
  have h := length_shortComplex_homology S
  have hrf : Module.length R (LinearMap.range S.f.hom) = 0 := by
    have hf0 : S.f.hom = 0 := rfl
    rw [hf0, LinearMap.range_zero]
    exact Module.length_bot
  rw [hrf, add_zero] at h
  exact h

-- Compute Betti numbers of NMod: diff1 = diff2 = diff3 = 0 so betas are 2, 6, 6, 2, sum = 16
lemma smul_xVar_NMod (i : Fin 3) (v : NMod) : xVar i • v = 0 := by
  funext j
  change evR (xVar i) * v j = 0
  rw [evR_xVar, zero_mul]

lemma diff1_NMod_eq_zero : diff1 NMod = 0 := by
  apply LinearMap.ext; intro v; funext j
  simp [smul_xVar_NMod]

lemma diff2_NMod_eq_zero : diff2 NMod = 0 := by
  apply LinearMap.ext; intro w; funext i j
  fin_cases i
  · change (diff2 NMod w 0) j = 0; rw [diff2_apply_0, smul_xVar_NMod, smul_xVar_NMod]; simp
  · change (diff2 NMod w 1) j = 0; rw [diff2_apply_1, smul_xVar_NMod, smul_xVar_NMod]; simp
  · change (diff2 NMod w 2) j = 0; rw [diff2_apply_2, smul_xVar_NMod, smul_xVar_NMod]; simp

lemma diff3_NMod_eq_zero : diff3 NMod = 0 := by
  apply LinearMap.ext; intro c; funext i j
  fin_cases i
  · change (diff3 NMod c 0) j = 0; rw [diff3_apply_0, smul_xVar_NMod]; rfl
  · change (diff3 NMod c 1) j = 0; rw [diff3_apply_1, smul_xVar_NMod]; simp
  · change (diff3 NMod c 2) j = 0; rw [diff3_apply_2, smul_xVar_NMod]; rfl

lemma sum_betti_NMod : (∑' i : ℕ, OMA.S_mo_472315.betti R NMod i) = 16 := by
  rw [tsum_betti_eq]
  simp only [betti_eq_concrete_homology_length]
  have h0 := concrete_homology_length_0 NMod
  have h1 := concrete_homology_length_1 NMod
  have h2 := concrete_homology_length_2 NMod
  have h3 := concrete_homology_length_3 NMod
  rw [diff1_NMod_eq_zero] at h0 h1
  rw [diff2_NMod_eq_zero] at h1 h2
  rw [diff3_NMod_eq_zero] at h2 h3
  have hr1 : Module.length R (LinearMap.range (0 : (Fin 3 → NMod) →ₗ[R] NMod)) = 0 := by
    rw [LinearMap.range_zero]; exact Module.length_bot
  have hr2 : Module.length R (LinearMap.range (0 : (Fin 3 → NMod) →ₗ[R] (Fin 3 → NMod))) = 0 := by
    rw [LinearMap.range_zero]; exact Module.length_bot
  have hr3 : Module.length R (LinearMap.range (0 : NMod →ₗ[R] (Fin 3 → NMod))) = 0 := by
    rw [LinearMap.range_zero]; exact Module.length_bot
  rw [hr1, add_zero, length_R_NMod] at h0
  rw [hr1, hr2, add_zero, add_zero, Module.length_pi, length_R_NMod] at h1
  rw [hr2, hr3, add_zero, add_zero, Module.length_pi, length_R_NMod] at h2
  rw [hr3, add_zero, length_R_NMod] at h3
  rw [h0, h1, h2, h3]
  norm_num

-- Compute ranges of diff1, diff2, diff3 on MMod
lemma range_diff1_MMod : LinearMap.range (diff1 MMod) = LinearMap.range fSES := by
  ext m
  constructor
  · rintro ⟨w, rfl⟩
    have hv : (diff1 MMod w).v = 0 := by
      rw [diff1_apply, smul_x0_MMod, smul_x1_MMod, smul_x2_MMod]
      simp
    exact (exact_fSES_gSES _).mp (by funext i; exact hv)
  · rintro ⟨a, rfl⟩
    refine ⟨![⟨0, a 0⟩, 0, 0], ?_⟩
    rw [diff1_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [smul_x0_MMod, smul_x1_MMod, smul_x2_MMod]
    apply MMod.ext <;> funext j
    · fin_cases j <;> simp [fSES] <;> rfl
    · simp [fSES]

lemma length_range_diff1_MMod : Module.length R (LinearMap.range (diff1 MMod)) = 2 := by
  rw [range_diff1_MMod]
  have heq : (Fin 1 → NMod) ≃ₗ[R] LinearMap.range fSES :=
    LinearEquiv.ofInjective fSES fSES_injective
  rw [← heq.length_eq, Module.length_pi, length_R_NMod]
  norm_num

lemma length_range_diff2_MMod : Module.length R (LinearMap.range (diff2 MMod)) = 6 := by
  let U3 : Submodule R (Fin 3 → MMod) :=
    { carrier := {y | ∀ i, (y i).v = 0}
      add_mem' := fun {a b} ha hb i => by simp [ha i, hb i]
      zero_mem' := fun _ => rfl
      smul_mem' := fun r {a} ha i => by
        change (psiR r).val • (a i).v = 0
        rw [ha i, smul_zero] }
  have hrange : LinearMap.range (diff2 MMod) = U3 := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩ i
      fin_cases i
      · change (diff2 MMod w 0).v = 0
        rw [diff2_apply_0, smul_x1_MMod, smul_x2_MMod]; funext j; simp
      · change (diff2 MMod w 1).v = 0
        rw [diff2_apply_1, smul_x0_MMod, smul_x2_MMod]; funext j; simp
      · change (diff2 MMod w 2).v = 0
        rw [diff2_apply_2, smul_x0_MMod, smul_x1_MMod]; funext j; simp
    · intro hy
      let v0 : NMod := ![(y 1).u 0, -((y 0).u 0)]
      let v1 : NMod := ![-((y 0).u 1), (y 2).u 1]
      let v2 : NMod := ![-((y 0).u 0) - (y 1).u 1, (y 2).u 0 + (y 0).u 1]
      refine ⟨![⟨0, v0⟩, ⟨0, v1⟩, ⟨0, v2⟩], ?_⟩
      funext i
      fin_cases i
      · change diff2 MMod ![⟨0, v0⟩, ⟨0, v1⟩, ⟨0, v2⟩] 0 = y 0
        rw [diff2_apply_0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [smul_x1_MMod, smul_x2_MMod]
        apply MMod.ext
        · funext j; fin_cases j <;> simp [v0, v1]
        · rw [hy 0]; funext j; simp
      · change diff2 MMod ![⟨0, v0⟩, ⟨0, v1⟩, ⟨0, v2⟩] 1 = y 1
        rw [diff2_apply_1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val]
        rw [smul_x0_MMod, smul_x2_MMod]
        apply MMod.ext
        · funext j; fin_cases j <;> simp [v0, v2] <;> ring
        · rw [hy 1]; funext j; simp
      · change diff2 MMod ![⟨0, v0⟩, ⟨0, v1⟩, ⟨0, v2⟩] 2 = y 2
        rw [diff2_apply_2]
        simp only [Matrix.cons_val_one, Matrix.cons_val]
        rw [smul_x0_MMod, smul_x1_MMod]
        apply MMod.ext
        · funext j; fin_cases j <;> simp [v1, v2] <;> ring
        · rw [hy 2]; funext j; simp
  rw [hrange]
  let e : (Fin 3 → NMod) ≃ₗ[R] U3 :=
    { toFun := fun a => ⟨fun i => ⟨a i, 0⟩, fun _ => rfl⟩
      invFun := fun y i => (y.1 i).u
      left_inv := fun _ => rfl
      right_inv := fun y => by
        apply Subtype.ext
        funext i
        apply MMod.ext
        · rfl
        · exact (y.2 i).symm
      map_add' := fun _ _ => by
        apply Subtype.ext; funext i; apply MMod.ext
        · rfl
        · change (0 : NMod) = 0 + 0; simp
      map_smul' := fun r a => by
        apply Subtype.ext
        funext i
        apply MMod.ext
        · funext j
          change evR r * a i j = (psiR r).val * a i j + matAction (psiR r).eps 0 j
          have hval : (psiR r).val = evR r := toRat_psiR r
          fin_cases j <;> simp [matAction, hval]
        · change (0 : NMod) = fun j => (psiR r).val * 0
          funext j; simp }
  rw [← e.length_eq, Module.length_pi, length_R_NMod]
  norm_num

lemma length_range_diff3_MMod : Module.length R (LinearMap.range (diff3 MMod)) = 2 := by
  have hker : LinearMap.ker (diff3 MMod) = LinearMap.range fSES := by
    ext m
    constructor
    · intro hm
      have h2 : diff3 MMod m 2 = 0 := congrFun hm 2
      rw [diff3_apply_2, smul_x0_MMod] at h2
      have hv : m.v = 0 := congrArg MMod.u h2
      exact (exact_fSES_gSES _).mp (by funext i; exact hv)
    · rintro ⟨a, rfl⟩
      funext i
      fin_cases i
      · change diff3 MMod (fSES a) 0 = 0
        rw [diff3_apply_0, smul_x2_MMod]; apply MMod.ext <;> funext j <;> (fin_cases j <;> simp [fSES])
      · change diff3 MMod (fSES a) 1 = 0
        rw [diff3_apply_1, smul_x1_MMod]; apply MMod.ext <;> funext j <;> (fin_cases j <;> simp [fSES])
      · change diff3 MMod (fSES a) 2 = 0
        rw [diff3_apply_2, smul_x0_MMod]; apply MMod.ext <;> funext j <;> (fin_cases j <;> simp [fSES])
  have hadd : Module.length R MMod =
      Module.length R (LinearMap.ker (diff3 MMod)) + Module.length R (LinearMap.range (diff3 MMod)) :=
    Module.length_eq_add_of_exact (LinearMap.ker (diff3 MMod)).subtype (diff3 MMod).rangeRestrict
      (Submodule.subtype_injective _) (diff3 MMod).surjective_rangeRestrict
      (fun x => by simp [LinearMap.rangeRestrict, Subtype.ext_iff])
  rw [length_R_MMod, hker] at hadd
  have heq : (Fin 1 → NMod) ≃ₗ[R] LinearMap.range fSES :=
    LinearEquiv.ofInjective fSES fSES_injective
  have hlen : Module.length R (LinearMap.range fSES) = 2 := by
    rw [← heq.length_eq, Module.length_pi, length_R_NMod]
    norm_num
  rw [hlen] at hadd
  have hfin : Module.length R (LinearMap.range (diff3 MMod)) ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at hadd
    exact absurd hadd (by decide)
  lift Module.length R (LinearMap.range (diff3 MMod)) to ℕ using hfin with k hk
  norm_cast at hadd ⊢
  omega

lemma sum_betti_MMod : (∑' i : ℕ, OMA.S_mo_472315.betti R MMod i) = 12 := by
  rw [tsum_betti_eq]
  simp only [betti_eq_concrete_homology_length]
  have h0 := concrete_homology_length_0 MMod
  have h1 := concrete_homology_length_1 MMod
  have h2 := concrete_homology_length_2 MMod
  have h3 := concrete_homology_length_3 MMod
  rw [length_range_diff1_MMod, length_R_MMod] at h0
  rw [length_range_diff2_MMod, length_range_diff1_MMod, Module.length_pi, length_R_MMod] at h1
  rw [length_range_diff3_MMod, length_range_diff2_MMod, Module.length_pi, length_R_MMod] at h2
  rw [length_range_diff3_MMod, length_R_MMod] at h3
  have hsolve : ∀ (x : ℕ∞) (a b : ℕ), x + (a : ℕ∞) = (b : ℕ∞) → x = ((b - a : ℕ) : ℕ∞) := by
    intro x a b h
    have hx : x ≠ ⊤ := by
      intro ht; rw [ht, top_add] at h
      exact absurd h.symm (WithTop.coe_ne_top)
    lift x to ℕ using hx
    norm_cast at h ⊢
    omega
  have hb0 : Module.length R ((concreteComplex MMod).homology 0) = 2 :=
    hsolve _ 2 4 h0
  have hb1 : Module.length R ((concreteComplex MMod).homology 1) = 4 := by
    have h1' : Module.length R ((concreteComplex MMod).homology 1) + (8 : ℕ∞) = (12 : ℕ∞) := by
      rw [add_assoc] at h1
      have h62 : (6 : ℕ∞) + 2 = 8 := by norm_num
      have h34 : ENat.card (Fin 3) * (4 : ℕ∞) = 12 := by norm_num
      rwa [h62, h34] at h1
    exact hsolve _ 8 12 h1'
  have hb2 : Module.length R ((concreteComplex MMod).homology 2) = 4 := by
    have h2' : Module.length R ((concreteComplex MMod).homology 2) + (8 : ℕ∞) = (12 : ℕ∞) := by
      rw [add_assoc] at h2
      have h26 : (2 : ℕ∞) + 6 = 8 := by norm_num
      have h34 : ENat.card (Fin 3) * (4 : ℕ∞) = 12 := by norm_num
      rwa [h26, h34] at h2
    exact hsolve _ 8 12 h2'
  have hb3 : Module.length R ((concreteComplex MMod).homology 3) = 2 :=
    hsolve _ 2 4 h3
  rw [hb0, hb1, hb2, hb3]
  norm_num

end MO472315Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472315.main) := by
  intro h
  have hineq := h MO472315Proof.R MO472315Proof.NMod MO472315Proof.MMod 1 1
    Nat.one_pos Nat.one_pos MO472315Proof.isFiniteLength_NMod
    MO472315Proof.fSES MO472315Proof.gSES
    MO472315Proof.fSES_injective MO472315Proof.gSES_surjective MO472315Proof.exact_fSES_gSES
  rw [MO472315Proof.sum_betti_NMod, MO472315Proof.sum_betti_MMod] at hineq
  norm_num at hineq
