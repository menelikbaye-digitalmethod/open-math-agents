import OMAStatements.S_mo_114619

open Filter Topology
open scoped BigOperators Pointwise

namespace Mo114619Disproof

/-! ### Part 1: Coordinate ring `A` of `S²` inside `K = ℝ(u, v)` -/

private abbrev R2 := MvPolynomial (Fin 2) ℝ
private abbrev K := FractionRing R2

private noncomputable def U : R2 := MvPolynomial.X 0
private noncomputable def V : R2 := MvPolynomial.X 1
private noncomputable def D : R2 := U ^ 2 + V ^ 2 + 1

private lemma D_ne_zero : D ≠ 0 := by
  intro h
  have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℝ))) h
  simp [D, U, V] at h0

private lemma U_ne_zero : U ≠ 0 := by
  intro h
  have h0 := congrArg (MvPolynomial.eval ![(1 : ℝ), 0]) h
  simp [U] at h0

private noncomputable def uK : K := algebraMap R2 K U
private noncomputable def vK : K := algebraMap R2 K V
private noncomputable def dK : K := algebraMap R2 K D

private lemma dK_ne_zero : dK ≠ 0 := by
  intro h
  apply D_ne_zero
  exact IsFractionRing.injective R2 K (by simpa [dK] using h)

private lemma uK_ne_zero : uK ≠ 0 := by
  intro h
  apply U_ne_zero
  exact IsFractionRing.injective R2 K (by simpa [uK] using h)

private lemma dK_eq : dK = uK ^ 2 + vK ^ 2 + 1 := by
  simp [dK, uK, vK, D]

private noncomputable def xK : K := 2 * uK / dK
private noncomputable def yK : K := 2 * vK / dK
private noncomputable def zK : K := (uK ^ 2 + vK ^ 2 - 1) / dK

private lemma xK_ne_zero : xK ≠ 0 := by
  unfold xK
  exact div_ne_zero (mul_ne_zero two_ne_zero uK_ne_zero) dK_ne_zero

private lemma sphere_K : xK ^ 2 + yK ^ 2 + zK ^ 2 = 1 := by
  have hd : dK ≠ 0 := dK_ne_zero
  unfold xK yK zK
  rw [dK_eq] at hd ⊢
  field_simp [hd]
  ring

private noncomputable def phiA : MvPolynomial (Fin 3) ℝ →+* K :=
  MvPolynomial.eval₂Hom ((algebraMap R2 K).comp MvPolynomial.C) ![xK, yK, zK]

private noncomputable def A : Subring K := phiA.range

private noncomputable def xA : A :=
  ⟨xK, ⟨MvPolynomial.X 0, by simp [phiA]⟩⟩

private noncomputable def yA : A :=
  ⟨yK, ⟨MvPolynomial.X 1, by simp [phiA]⟩⟩

private noncomputable def zA : A :=
  ⟨zK, ⟨MvPolynomial.X 2, by simp [phiA]⟩⟩

private lemma xA_ne_zero : xA ≠ 0 := by
  intro h
  exact xK_ne_zero (congrArg Subtype.val h)

private lemma sphere_A : xA ^ 2 + yA ^ 2 + zA ^ 2 = 1 := by
  apply Subtype.ext
  simpa [xA, yA, zA] using sphere_K

/-! ### Part 2: Point evaluation homomorphisms on `A` for points on `S²` -/

private abbrev LD := Localization.Away D

private noncomputable def toK : LD →+* K :=
  IsLocalization.Away.lift D (isUnit_iff_ne_zero.mpr dK_ne_zero)

private lemma toK_algebraMap (r : R2) : toK (algebraMap R2 LD r) = algebraMap R2 K r :=
  IsLocalization.Away.lift_eq (x := D) (isUnit_iff_ne_zero.mpr dK_ne_zero) r

private lemma toK_injective : Function.Injective toK := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (Submonoid.powers D) z
  have h1 : toK (z * algebraMap R2 LD s.1) = toK (algebraMap R2 LD r) := congrArg toK hrs
  rw [map_mul, hz, zero_mul, toK_algebraMap] at h1
  have hr : r = 0 := IsFractionRing.injective R2 K (by simpa using h1.symm)
  rw [hr, map_zero] at hrs
  have hu : IsUnit (algebraMap R2 LD s.1) := IsLocalization.map_units LD s
  exact hu.mul_left_eq_zero.mp hrs

private noncomputable def xLD : LD :=
  IsLocalization.mk' LD (2 * U) ⟨D, Submonoid.mem_powers D⟩

private noncomputable def yLD : LD :=
  IsLocalization.mk' LD (2 * V) ⟨D, Submonoid.mem_powers D⟩

private noncomputable def zLD : LD :=
  IsLocalization.mk' LD (U ^ 2 + V ^ 2 - 1) ⟨D, Submonoid.mem_powers D⟩

private lemma toK_mk' (r : R2) :
    toK (IsLocalization.mk' LD r ⟨D, Submonoid.mem_powers D⟩) = algebraMap R2 K r / dK := by
  have hspec := IsLocalization.mk'_spec' LD r ⟨D, Submonoid.mem_powers D⟩
  have h := congrArg toK hspec
  rw [map_mul, toK_algebraMap, toK_algebraMap] at h
  exact eq_div_of_mul_eq dK_ne_zero (by rw [mul_comm]; exact h)

private lemma toK_xLD : toK xLD = xK := by
  rw [xLD, toK_mk', map_mul, map_ofNat]
  rfl

private lemma toK_yLD : toK yLD = yK := by
  rw [yLD, toK_mk', map_mul, map_ofNat]
  rfl

private lemma toK_zLD : toK zLD = zK := by
  rw [zLD, toK_mk']
  simp [zK, uK, vK]

private noncomputable def phiLD : MvPolynomial (Fin 3) ℝ →+* LD :=
  MvPolynomial.eval₂Hom ((algebraMap R2 LD).comp MvPolynomial.C) ![xLD, yLD, zLD]

private lemma toK_comp_phiLD : toK.comp phiLD = phiA := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, phiLD, phiA, MvPolynomial.eval₂Hom_C]
    exact toK_algebraMap (MvPolynomial.C r)
  · intro i
    fin_cases i
    · simpa [phiLD, phiA] using toK_xLD
    · simpa [phiLD, phiA] using toK_yLD
    · simpa [phiLD, phiA] using toK_zLD

private noncomputable def stereo (a b : ℝ) : Fin 3 → ℝ :=
  ![2 * a / (a ^ 2 + b ^ 2 + 1), 2 * b / (a ^ 2 + b ^ 2 + 1),
    (a ^ 2 + b ^ 2 - 1) / (a ^ 2 + b ^ 2 + 1)]

private lemma eval_D_ne_zero (a b : ℝ) : MvPolynomial.eval ![a, b] D ≠ 0 := by
  have h : MvPolynomial.eval ![a, b] D = a ^ 2 + b ^ 2 + 1 := by
    simp [D, U, V]
  rw [h]
  nlinarith

private noncomputable def evLD (a b : ℝ) : LD →+* ℝ :=
  IsLocalization.Away.lift D (isUnit_iff_ne_zero.mpr (eval_D_ne_zero a b))

private lemma evLD_algebraMap (a b : ℝ) (r : R2) :
    evLD a b (algebraMap R2 LD r) = MvPolynomial.eval ![a, b] r :=
  IsLocalization.Away.lift_eq (x := D) (isUnit_iff_ne_zero.mpr (eval_D_ne_zero a b)) r

private lemma evLD_mk' (a b : ℝ) (r : R2) :
    evLD a b (IsLocalization.mk' LD r ⟨D, Submonoid.mem_powers D⟩) =
      MvPolynomial.eval ![a, b] r / (a ^ 2 + b ^ 2 + 1) := by
  have hspec := IsLocalization.mk'_spec' LD r ⟨D, Submonoid.mem_powers D⟩
  have h := congrArg (evLD a b) hspec
  rw [map_mul, evLD_algebraMap, evLD_algebraMap] at h
  have hD : MvPolynomial.eval ![a, b] D = a ^ 2 + b ^ 2 + 1 := by simp [D, U, V]
  rw [hD] at h
  exact eq_div_of_mul_eq (by nlinarith) (by rw [mul_comm]; exact h)

private lemma evLD_comp_phiLD (a b : ℝ) :
    (evLD a b).comp phiLD = MvPolynomial.eval (stereo a b) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, phiLD, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C]
    rw [evLD_algebraMap]
    simp
  · intro i
    fin_cases i
    · simp only [RingHom.comp_apply, phiLD, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
      change evLD a b xLD = stereo a b 0
      rw [xLD, evLD_mk']
      simp [stereo, U]
    · simp only [RingHom.comp_apply, phiLD, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
      change evLD a b yLD = stereo a b 1
      rw [yLD, evLD_mk']
      simp [stereo, V]
    · simp only [RingHom.comp_apply, phiLD, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
      change evLD a b zLD = stereo a b 2
      rw [zLD, evLD_mk']
      simp [stereo, U, V]

private lemma eval_stereo_eq_zero_of_phiA_eq_zero {q : MvPolynomial (Fin 3) ℝ}
    (hq : phiA q = 0) (a b : ℝ) :
    MvPolynomial.eval (stereo a b) q = 0 := by
  have hld : phiLD q = 0 := by
    apply toK_injective
    rw [map_zero]
    have := congrArg (fun f => f q) toK_comp_phiLD
    simpa [RingHom.comp_apply, hq] using this
  have h := congrArg (fun f => f q) (evLD_comp_phiLD a b)
  simp only [RingHom.comp_apply, hld, map_zero] at h
  exact h.symm

private lemma eval_eq_zero_of_phiA_eq_zero {q : MvPolynomial (Fin 3) ℝ}
    (hq : phiA q = 0) (p : Fin 3 → ℝ) (hp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1) :
    MvPolynomial.eval p q = 0 := by
  by_cases hp2 : p 2 = 1
  · have hp0 : p 0 = 0 := by nlinarith
    have hp1 : p 1 = 0 := by nlinarith
    have hpeq : p = ![0, 0, 1] := by
      ext i
      fin_cases i <;> simp [hp0, hp1, hp2]
    rw [hpeq]
    have h2n_zero : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using hinv.const_mul (2 : ℝ)
    have htend : Tendsto (fun n : ℕ => stereo (n : ℝ) 0) atTop (𝓝 ![0, 0, 1]) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · change Tendsto (fun n : ℕ => 2 * (n : ℝ) / ((n : ℝ) ^ 2 + 0 ^ 2 + 1)) atTop (𝓝 0)
        refine squeeze_zero_norm' ?_ h2n_zero
        rw [eventually_atTop]
        refine ⟨1, fun n hn => ?_⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        rw [div_le_div_iff₀ (by positivity) hn0]
        nlinarith
      · change Tendsto (fun n : ℕ => 2 * (0 : ℝ) / ((n : ℝ) ^ 2 + 0 ^ 2 + 1)) atTop (𝓝 0)
        simp
      · change Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 + 0 ^ 2 - 1) / ((n : ℝ) ^ 2 + 0 ^ 2 + 1))
            atTop (𝓝 1)
        have hrewrite : ∀ n : ℕ,
            ((n : ℝ) ^ 2 + 0 ^ 2 - 1) / ((n : ℝ) ^ 2 + 0 ^ 2 + 1) =
              1 - 2 / ((n : ℝ) ^ 2 + 1) := by
          intro n
          have hpos : (n : ℝ) ^ 2 + 1 ≠ 0 := by positivity
          field_simp [hpos]
          ring
        simp_rw [hrewrite]
        have hzero : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) ^ 2 + 1)) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ h2n_zero
          rw [eventually_atTop]
          refine ⟨1, fun n hn => ?_⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
          rw [div_le_div_iff₀ (by positivity) hn0]
          nlinarith
        simpa using tendsto_const_nhds.sub hzero
    have hcont : Continuous (fun x : Fin 3 → ℝ => MvPolynomial.eval x q) :=
      MvPolynomial.continuous_eval q
    have hlim : Tendsto (fun n : ℕ => MvPolynomial.eval (stereo (n : ℝ) 0) q) atTop
        (𝓝 (MvPolynomial.eval ![0, 0, 1] q)) :=
      (hcont.tendsto ![0, 0, 1]).comp htend
    have hconst : Tendsto (fun n : ℕ => MvPolynomial.eval (stereo (n : ℝ) 0) q) atTop (𝓝 0) := by
      have : (fun n : ℕ => MvPolynomial.eval (stereo (n : ℝ) 0) q) = fun _ => 0 := by
        ext n
        exact eval_stereo_eq_zero_of_phiA_eq_zero hq (n : ℝ) 0
      rw [this]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hconst
  · have h1m : 1 - p 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hp2)
    set a := p 0 / (1 - p 2)
    set b := p 1 / (1 - p 2)
    have hden : a ^ 2 + b ^ 2 + 1 = 2 / (1 - p 2) := by
      dsimp [a, b]
      field_simp [h1m]
      nlinarith
    have hnum : a ^ 2 + b ^ 2 - 1 = 2 * p 2 / (1 - p 2) := by
      dsimp [a, b]
      field_simp [h1m]
      nlinarith
    have hst : stereo a b = p := by
      ext i
      fin_cases i
      · change 2 * a / (a ^ 2 + b ^ 2 + 1) = p 0
        rw [hden]; dsimp [a]; field_simp [h1m]
      · change 2 * b / (a ^ 2 + b ^ 2 + 1) = p 1
        rw [hden]; dsimp [b]; field_simp [h1m]
      · change (a ^ 2 + b ^ 2 - 1) / (a ^ 2 + b ^ 2 + 1) = p 2
        rw [hnum, hden]; field_simp [h1m]
    rw [← hst]
    exact eval_stereo_eq_zero_of_phiA_eq_zero hq a b

private lemma eval_eq_of_phiA_eq {q₁ q₂ : MvPolynomial (Fin 3) ℝ}
    (h : phiA q₁ = phiA q₂) (p : Fin 3 → ℝ) (hp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1) :
    MvPolynomial.eval p q₁ = MvPolynomial.eval p q₂ := by
  have hsub : phiA (q₁ - q₂) = 0 := by rw [map_sub, h, sub_self]
  have hev := eval_eq_zero_of_phiA_eq_zero hsub p hp
  rw [map_sub] at hev
  linarith

private noncomputable def evalPt (p : Fin 3 → ℝ) (hp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1) :
    A →+* ℝ where
  toFun a := MvPolynomial.eval p a.2.choose
  map_one' := by
    have h : phiA (1 : A).2.choose = phiA 1 := by
      rw [(1 : A).2.choose_spec, map_one]
      rfl
    rw [eval_eq_of_phiA_eq h p hp, map_one]
  map_mul' a b := by
    have h : phiA (a * b).2.choose = phiA (a.2.choose * b.2.choose) := by
      rw [(a * b).2.choose_spec, map_mul, a.2.choose_spec, b.2.choose_spec]
      rfl
    rw [eval_eq_of_phiA_eq h p hp, map_mul]
  map_zero' := by
    have h : phiA (0 : A).2.choose = phiA 0 := by
      rw [(0 : A).2.choose_spec, map_zero]
      rfl
    rw [eval_eq_of_phiA_eq h p hp, map_zero]
  map_add' a b := by
    have h : phiA (a + b).2.choose = phiA (a.2.choose + b.2.choose) := by
      rw [(a + b).2.choose_spec, map_add, a.2.choose_spec, b.2.choose_spec]
      rfl
    rw [eval_eq_of_phiA_eq h p hp, map_add]

private lemma evalPt_spec (p : Fin 3 → ℝ) (hp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1) (a : A)
    (q : MvPolynomial (Fin 3) ℝ) (hq : phiA q = a.1) :
    evalPt p hp a = MvPolynomial.eval p q := by
  apply eval_eq_of_phiA_eq _ p hp
  rw [a.2.choose_spec, hq]

private lemma evalPt_x (p : Fin 3 → ℝ) (hp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1) :
    evalPt p hp xA = p 0 := by
  rw [evalPt_spec p hp xA (MvPolynomial.X 0) (by simp [phiA, xA])]
  simp

private lemma evalPt_y (p : Fin 3 → ℝ) (hp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1) :
    evalPt p hp yA = p 1 := by
  rw [evalPt_spec p hp yA (MvPolynomial.X 1) (by simp [phiA, yA])]
  simp

private lemma evalPt_z (p : Fin 3 → ℝ) (hp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1) :
    evalPt p hp zA = p 2 := by
  rw [evalPt_spec p hp zA (MvPolynomial.X 2) (by simp [phiA, zA])]
  simp

/-! ### Part 3: Cubic extension `L / K`, subring `F ⊆ L`, and reduction to `P` -/

private lemma exists_eval_ne_zero_R2 (g : R2) (hg : g ≠ 0) :
    ∃ a c : ℝ, MvPolynomial.eval ![a, c] g ≠ 0 := by
  by_contra h
  push Not at h
  apply hg
  apply MvPolynomial.funext
  intro x
  have hx : x = ![x 0, x 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hx, map_zero]
  exact h (x 0) (x 1)

private noncomputable def pCub : Polynomial K :=
  Polynomial.X ^ 3 - Polynomial.C xK

private lemma pCub_monic : pCub.Monic := by
  unfold pCub
  exact Polynomial.monic_X_pow_sub_C xK (by norm_num)

private lemma pCub_natDegree : pCub.natDegree = 3 := by
  unfold pCub
  exact Polynomial.natDegree_X_pow_sub_C

private lemma rootMultiplicity_cube (p : Polynomial ℝ) (hp : p ≠ 0) :
    Polynomial.rootMultiplicity 0 (p ^ 3) = 3 * Polynomial.rootMultiplicity 0 p := by
  have hp2 : p * p ≠ 0 := mul_ne_zero hp hp
  have hp3 : p * (p * p) ≠ 0 := mul_ne_zero hp hp2
  have heq : p ^ 3 = p * (p * p) := by ring
  rw [heq, Polynomial.rootMultiplicity_mul hp3, Polynomial.rootMultiplicity_mul hp2]
  omega

private lemma pCub_no_root (α : K) : ¬ pCub.IsRoot α := by
  intro hroot
  have hα3 : α ^ 3 = xK := by
    rw [Polynomial.IsRoot.def, pCub] at hroot
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hroot
    exact sub_eq_zero.mp hroot
  obtain ⟨f, g, hg, hαeq⟩ := IsFractionRing.div_surjective (A := R2) α
  have hg_ne : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hgK : algebraMap R2 K g ≠ 0 := by
    intro h0
    exact hg_ne (IsFractionRing.injective R2 K (by simpa using h0))
  have hrelK : algebraMap R2 K (f ^ 3 * D) = algebraMap R2 K (2 * U * g ^ 3) := by
    have h1 : (algebraMap R2 K f / algebraMap R2 K g) ^ 3 = 2 * uK / dK := by
      simpa [hαeq, xK] using hα3
    rw [div_pow] at h1
    have h2 : algebraMap R2 K f ^ 3 * dK = 2 * uK * algebraMap R2 K g ^ 3 := by
      have hgK3 : algebraMap R2 K g ^ 3 ≠ 0 := pow_ne_zero 3 hgK
      have hdK : dK ≠ 0 := dK_ne_zero
      field_simp [hgK3, hdK] at h1
      rw [h1]
      ring
    simpa [dK, uK, map_mul, map_pow, map_ofNat] using h2
  have hrel : f ^ 3 * D = 2 * U * g ^ 3 := IsFractionRing.injective R2 K hrelK
  obtain ⟨a, c, hac⟩ := exists_eval_ne_zero_R2 g hg_ne
  let ψ : R2 →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C c]
  have heval_ψ : ∀ r : R2, Polynomial.eval a (ψ r) = MvPolynomial.eval ![a, c] r := by
    intro r
    have hcomp : (Polynomial.evalRingHom a).comp ψ = MvPolynomial.eval ![a, c] := by
      apply MvPolynomial.ringHom_ext
      · intro s; simp [ψ]
      · intro i; fin_cases i <;> simp [ψ]
    exact congrArg (fun φ => φ r) hcomp
  have hψg_ne : ψ g ≠ 0 := by
    intro h0
    apply hac
    rw [← heval_ψ g, h0, Polynomial.eval_zero]
  have hψD : ψ D = Polynomial.X ^ 2 + Polynomial.C (c ^ 2 + 1) := by
    simp [ψ, D, U, V, map_add, map_pow, map_one]
    ring
  have hψD_eval0 : Polynomial.eval 0 (ψ D) ≠ 0 := by
    rw [hψD]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    nlinarith
  have hψD_ne : ψ D ≠ 0 := by
    intro h0
    apply hψD_eval0
    rw [h0, Polynomial.eval_zero]
  have hψD_mult : Polynomial.rootMultiplicity 0 (ψ D) = 0 :=
    Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hr => absurd hr hψD_eval0
  have hψU : ψ (2 * U) = Polynomial.C 2 * Polynomial.X := by
    simp [ψ, U, map_mul, map_ofNat]
  have hψrel : (ψ f) ^ 3 * (ψ D) = Polynomial.C 2 * Polynomial.X * (ψ g) ^ 3 := by
    have h := congrArg ψ hrel
    simpa [map_mul, map_pow, hψU] using h
  have hrhs_ne : Polynomial.C (2 : ℝ) * Polynomial.X * (ψ g) ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr two_ne_zero) Polynomial.X_ne_zero)
      (pow_ne_zero 3 hψg_ne)
  have hψf_ne : ψ f ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), zero_mul] at hψrel
    exact hrhs_ne hψrel.symm
  have hml : Polynomial.rootMultiplicity 0 ((ψ f) ^ 3 * (ψ D)) =
      3 * Polynomial.rootMultiplicity 0 (ψ f) := by
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 3 hψf_ne) hψD_ne),
      rootMultiplicity_cube (ψ f) hψf_ne, hψD_mult, add_zero]
  have hmr : Polynomial.rootMultiplicity 0 (Polynomial.C (2 : ℝ) * Polynomial.X * (ψ g) ^ 3) =
      1 + 3 * Polynomial.rootMultiplicity 0 (ψ g) := by
    have h2X_ne : Polynomial.C (2 : ℝ) * Polynomial.X ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr two_ne_zero) Polynomial.X_ne_zero
    rw [Polynomial.rootMultiplicity_mul hrhs_ne,
      Polynomial.rootMultiplicity_mul h2X_ne,
      rootMultiplicity_cube (ψ g) hψg_ne]
    have hC2 : Polynomial.rootMultiplicity 0 (Polynomial.C (2 : ℝ)) = 0 :=
      Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hr => by simp [Polynomial.IsRoot] at hr
    have hX : Polynomial.rootMultiplicity (0 : ℝ) Polynomial.X = 1 := by
      simpa using Polynomial.rootMultiplicity_X_sub_C_self (x := (0 : ℝ))
    rw [hC2, hX, zero_add]
  have hmult := congrArg (Polynomial.rootMultiplicity 0) hψrel
  rw [hml, hmr] at hmult
  omega

private lemma pCub_irreducible : Irreducible pCub := by
  have hp_ne : pCub ≠ 0 := pCub_monic.ne_zero
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [pCub_natDegree] at hdeg
    omega
  · intro a b hab
    have ha_ne : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact hp_ne hab
    have hb_ne : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact hp_ne hab
    have hdeg : a.natDegree + b.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, pCub_natDegree]
    by_cases ha0 : a.natDegree = 0
    · left
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree ha_ne, ha0]; rfl)
    · by_cases hb0 : b.natDegree = 0
      · right
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hb_ne, hb0]; rfl)
      · exfalso
        have h1 : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        rcases h1 with h1 | h1
        · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
            (by rw [Polynomial.degree_eq_natDegree ha_ne, h1]; rfl)
          apply pCub_no_root r
          rw [Polynomial.IsRoot.def, hab, Polynomial.eval_mul,
            Polynomial.IsRoot.def.mp hr, zero_mul]
        · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
            (by rw [Polynomial.degree_eq_natDegree hb_ne, h1]; rfl)
          apply pCub_no_root r
          rw [Polynomial.IsRoot.def, hab, Polynomial.eval_mul,
            Polynomial.IsRoot.def.mp hr, mul_zero]

private abbrev L := AdjoinRoot pCub

private instance : Fact (Irreducible pCub) := ⟨pCub_irreducible⟩

private noncomputable def ofK : K →+* L := AdjoinRoot.of pCub
private noncomputable def θ : L := AdjoinRoot.root pCub

private lemma θ_cube : θ ^ 3 = ofK xK := by
  have h : Polynomial.eval₂ ofK θ pCub = 0 := AdjoinRoot.eval₂_root pCub
  dsimp only [pCub] at h
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  exact sub_eq_zero.mp h

private lemma linear_indep_1_θ_θ2 {c₀ c₁ c₂ : K}
    (h : ofK c₀ + ofK c₁ * θ + ofK c₂ * θ ^ 2 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  let pb := AdjoinRoot.powerBasis (pCub_monic.ne_zero)
  have hdim : pb.dim = 3 := by
    simp [pb, AdjoinRoot.powerBasis_dim, pCub_natDegree]
  let f : Fin pb.dim → K := fun i =>
    if i.1 = 0 then c₀ else if i.1 = 1 then c₁ else c₂
  have hsum : ∑ i : Fin pb.dim, f i • pb.basis i = 0 := by
    let e : Fin pb.dim ≃ Fin 3 := finCongr hdim
    rw [← e.symm.sum_comp]
    rw [Fin.sum_univ_three]
    have hsmul : ∀ (k : K) (x : L), k • x = ofK k * x := fun k x => Algebra.smul_def k x
    simp [e, f, pb, PowerBasis.coe_basis, hsmul]
    simpa [θ] using h
  have hf := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent f hsum
  refine ⟨?_, ?_, ?_⟩
  · simpa [f] using hf ⟨0, by omega⟩
  · simpa [f] using hf ⟨1, by omega⟩
  · simpa [f] using hf ⟨2, by omega⟩

/-! ### The rank-2 stably free module `P` and the subring `F ⊆ L` -/

private noncomputable def dotMap : (Fin 3 → A) →ₗ[A] A where
  toFun v := v 0 * xA + v 1 * yA + v 2 * zA
  map_add' v w := by simp; ring
  map_smul' r v := by simp [smul_eq_mul]; ring

private noncomputable def P : Submodule A (Fin 3 → A) := LinearMap.ker dotMap

private lemma mem_P_iff (v : Fin 3 → A) :
    v ∈ P ↔ v 0 * xA + v 1 * yA + v 2 * zA = 0 := Iff.rfl

private noncomputable def eAP_fin3 : (A × P) ≃ₗ[A] (Fin 3 → A) where
  toFun rv := ![rv.2.1 0 + rv.1 * xA, rv.2.1 1 + rv.1 * yA, rv.2.1 2 + rv.1 * zA]
  map_add' rv₁ rv₂ := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r rv := by
    ext i
    fin_cases i <;> simp [smul_eq_mul] <;> ring
  invFun w :=
    let d := w 0 * xA + w 1 * yA + w 2 * zA
    (d, ⟨![w 0 - d * xA, w 1 - d * yA, w 2 - d * zA], by
      rw [mem_P_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      have hs := sphere_A
      calc
        (w 0 - d * xA) * xA + (w 1 - d * yA) * yA + (w 2 - d * zA) * zA
            = d - d * (xA ^ 2 + yA ^ 2 + zA ^ 2) := by dsimp [d]; ring
        _ = 0 := by rw [hs]; ring⟩)
  left_inv rv := by
    rcases rv with ⟨r, ⟨v, hv⟩⟩
    rw [mem_P_iff] at hv
    have hs := sphere_A
    have hd : (v 0 + r * xA) * xA + (v 1 + r * yA) * yA + (v 2 + r * zA) * zA = r := by
      calc
        (v 0 + r * xA) * xA + (v 1 + r * yA) * yA + (v 2 + r * zA) * zA
            = (v 0 * xA + v 1 * yA + v 2 * zA) + r * (xA ^ 2 + yA ^ 2 + zA ^ 2) := by ring
        _ = r := by rw [hv, hs]; ring
    apply Prod.ext
    · simpa using hd
    · apply Subtype.ext
      ext i
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      fin_cases i <;> simp [hd]
  right_inv w := by
    ext i
    fin_cases i <;> simp

private noncomputable def ιFun (rv : A × P) : L :=
  ofK rv.1.1 + ofK (xA ^ 2 * rv.2.1 1).1 * θ + ofK (xA ^ 2 * rv.2.1 2).1 * θ ^ 2

private lemma ιFun_zero : ιFun 0 = 0 := by
  simp [ιFun]

private lemma ιFun_one : ιFun (1, 0) = 1 := by
  simp [ιFun]

private lemma ιFun_add (x y : A × P) : ιFun (x + y) = ιFun x + ιFun y := by
  simp only [ιFun, Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, Subring.coe_add,
    Subring.coe_mul, map_add, map_mul]
  ring

private lemma ιFun_neg (x : A × P) : ιFun (-x) = -ιFun x := by
  simp only [ιFun, Prod.fst_neg, Prod.snd_neg, Submodule.coe_neg, Pi.neg_apply, Subring.coe_neg,
    Subring.coe_mul, mul_neg, map_neg, map_mul]
  ring

private lemma ιFun_smul (r : A) (x : A × P) : ιFun (r • x) = ofK r.1 * ιFun x := by
  simp only [ιFun, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Submodule.coe_smul_of_tower,
    Pi.smul_apply, Subring.coe_mul, map_mul]
  ring

private lemma ιFun_injective : Function.Injective ιFun := by
  intro x y hxy
  have h0 : ιFun (x - y) = 0 := by
    rw [sub_eq_add_neg, ιFun_add, ιFun_neg, hxy, add_neg_cancel]
  rcases h : x - y with ⟨r, ⟨v, hv⟩⟩
  rw [h] at h0
  obtain ⟨hr0, h1, h2⟩ := linear_indep_1_θ_θ2 h0
  have hr : r = 0 := Subtype.ext hr0
  have hx2_ne : xA ^ 2 ≠ 0 := pow_ne_zero 2 xA_ne_zero
  have hv1 : v 1 = 0 := by
    have : xA ^ 2 * v 1 = 0 := Subtype.ext h1
    exact (mul_eq_zero.mp this).resolve_left hx2_ne
  have hv2 : v 2 = 0 := by
    have : xA ^ 2 * v 2 = 0 := Subtype.ext h2
    exact (mul_eq_zero.mp this).resolve_left hx2_ne
  have hv0 : v 0 = 0 := by
    rw [mem_P_iff, hv1, hv2, zero_mul, zero_mul, add_zero, add_zero] at hv
    exact (mul_eq_zero.mp hv).resolve_right xA_ne_zero
  have hsub0 : x - y = 0 := by
    rw [h]
    apply Prod.ext hr
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [hv0, hv1, hv2]
  exact sub_eq_zero.mp hsub0

private noncomputable def FSub : Subring L where
  carrier := Set.range ιFun
  zero_mem' := ⟨0, ιFun_zero⟩
  one_mem' := ⟨(1, 0), ιFun_one⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, ιFun_add x y⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, ιFun_neg x⟩
  mul_mem' := by
    rintro _ _ ⟨⟨r₁, ⟨v₁, hv₁⟩⟩, rfl⟩ ⟨⟨r₂, ⟨v₂, hv₂⟩⟩, rfl⟩
    rw [mem_P_iff] at hv₁ hv₂
    let r' : A := r₁ * r₂ + xA ^ 5 * (v₁ 1 * v₂ 2 + v₁ 2 * v₂ 1)
    let a' : A := r₁ * v₂ 0 + r₂ * v₁ 0 - xA ^ 2 * v₁ 2 * v₂ 2 * yA - xA * v₁ 1 * v₂ 1 * zA
    let b' : A := r₁ * v₂ 1 + r₂ * v₁ 1 + xA ^ 3 * v₁ 2 * v₂ 2
    let c' : A := r₁ * v₂ 2 + r₂ * v₁ 2 + xA ^ 2 * v₁ 1 * v₂ 1
    have hv' : ![a', b', c'] ∈ P := by
      rw [mem_P_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      dsimp [a', b', c']
      calc
        (r₁ * v₂ 0 + r₂ * v₁ 0 - xA ^ 2 * v₁ 2 * v₂ 2 * yA - xA * v₁ 1 * v₂ 1 * zA) * xA +
            (r₁ * v₂ 1 + r₂ * v₁ 1 + xA ^ 3 * v₁ 2 * v₂ 2) * yA +
            (r₁ * v₂ 2 + r₂ * v₁ 2 + xA ^ 2 * v₁ 1 * v₂ 1) * zA
            = r₁ * (v₂ 0 * xA + v₂ 1 * yA + v₂ 2 * zA) +
              r₂ * (v₁ 0 * xA + v₁ 1 * yA + v₁ 2 * zA) := by ring
        _ = 0 := by rw [hv₁, hv₂]; ring
    refine ⟨(r', ⟨![a', b', c'], hv'⟩), ?_⟩
    have hθ3 : θ ^ 3 = ofK xA.1 := θ_cube
    have hθ4 : θ ^ 4 = ofK xA.1 * θ := by
      calc θ ^ 4 = θ ^ 3 * θ := by ring
        _ = ofK xA.1 * θ := by rw [hθ3]
    have h1 : (![a', b', c'] : Fin 3 → A) 1 = b' := rfl
    have h2 : (![a', b', c'] : Fin 3 → A) 2 = c' := rfl
    simp only [ιFun, h1, h2, r', b', c', Subring.coe_add, Subring.coe_mul, Subring.coe_pow,
      map_add, map_mul, map_pow]
    linear_combination
      -(ofK xA.1 ^ 4 * (ofK (v₁ 1).1 * ofK (v₂ 2).1 + ofK (v₁ 2).1 * ofK (v₂ 1).1)) * hθ3
      -(ofK xA.1 ^ 4 * ofK (v₁ 2).1 * ofK (v₂ 2).1) * hθ4

private abbrev F : Type := FSub

private noncomputable def jA : A →+* F where
  toFun r := ⟨ιFun (r, 0), ⟨(r, 0), rfl⟩⟩
  map_one' := Subtype.ext ιFun_one
  map_mul' r s := Subtype.ext (by
    change ιFun (r * s, 0) = ιFun (r, 0) * ιFun (s, 0)
    simp [ιFun, map_mul])
  map_zero' := Subtype.ext ιFun_zero
  map_add' r s := Subtype.ext (by
    change ιFun (r + s, 0) = ιFun (r, 0) + ιFun (s, 0)
    simp [ιFun, map_add])

private lemma jA_injective : Function.Injective jA := by
  intro r s h
  have h1 : ιFun (r, 0) = ιFun (s, 0) := congrArg Subtype.val h
  exact congrArg Prod.fst (ιFun_injective h1)

private noncomputable def RSub : Subring F := jA.range

private noncomputable def eR : A ≃+* RSub :=
  RingEquiv.ofBijective (jA.rangeRestrict) ⟨fun _ _ h => jA_injective (congrArg Subtype.val h),
    jA.rangeRestrict_surjective⟩

private lemma RSub_smul_ιFun (r : A) (x : A × P) :
    (eR r : F) * ⟨ιFun x, ⟨x, rfl⟩⟩ = ⟨ιFun (r • x), ⟨r • x, rfl⟩⟩ := by
  apply Subtype.ext
  change ιFun (r, 0) * ιFun x = ιFun (r • x)
  rw [ιFun_smul]
  have hr : ιFun (r, 0) = ofK r.1 := by simp [ιFun]
  rw [hr]

private noncomputable def eF_equiv : (A × P) ≃ F where
  toFun x := ⟨ιFun x, ⟨x, rfl⟩⟩
  invFun y := y.2.choose
  left_inv x := ιFun_injective (⟨ιFun x, ⟨x, rfl⟩⟩ : F).2.choose_spec
  right_inv y := Subtype.ext y.2.choose_spec

private lemma eF_equiv_add (x y : A × P) : eF_equiv (x + y) = eF_equiv x + eF_equiv y :=
  Subtype.ext (ιFun_add x y)

private lemma eF_equiv_smul (r : RSub) (x : A × P) :
    eF_equiv (eR.symm r • x) = r • eF_equiv x := by
  change (⟨ιFun (eR.symm r • x), _⟩ : F) = (r : F) * ⟨ιFun x, ⟨x, rfl⟩⟩
  have hr : eR (eR.symm r) = r := eR.apply_symm_apply r
  simpa [hr] using (RSub_smul_ιFun (eR.symm r) x).symm

private lemma eF_equiv_one : eF_equiv (1, 0) = (1 : F) :=
  Subtype.ext ιFun_one

private lemma eF_equiv_symm_add (x y : F) :
    eF_equiv.symm (x + y) = eF_equiv.symm x + eF_equiv.symm y := by
  apply eF_equiv.injective
  rw [eF_equiv_add, eF_equiv.apply_symm_apply, eF_equiv.apply_symm_apply, eF_equiv.apply_symm_apply]

private lemma eF_equiv_symm_smul (r : RSub) (x : F) :
    eF_equiv.symm (r • x) = eR.symm r • eF_equiv.symm x := by
  apply eF_equiv.injective
  rw [eF_equiv_smul, eF_equiv.apply_symm_apply, eF_equiv.apply_symm_apply]

private noncomputable def eF_fin3 : (Fin 3 → RSub) ≃ₗ[RSub] F where
  toFun w := eF_equiv (eAP_fin3.symm (fun i => eR.symm (w i)))
  map_add' w₁ w₂ := by
    have h : (fun i => eR.symm ((w₁ + w₂) i)) =
        (fun i => eR.symm (w₁ i)) + (fun i => eR.symm (w₂ i)) := by
      funext i; exact map_add eR.symm (w₁ i) (w₂ i)
    rw [h, map_add, eF_equiv_add]
  map_smul' r w := by
    have h : (fun i => eR.symm ((r • w) i)) =
        eR.symm r • (fun i => eR.symm (w i)) := by
      funext i; exact map_mul eR.symm r (w i)
    rw [h, map_smul, eF_equiv_smul]
    rfl
  invFun y i := eR (eAP_fin3 (eF_equiv.symm y) i)
  left_inv w := by
    funext i
    dsimp only
    rw [eF_equiv.symm_apply_apply, eAP_fin3.apply_symm_apply, eR.apply_symm_apply]
  right_inv y := by
    dsimp only
    have h : (fun i => eR.symm (eR (eAP_fin3 (eF_equiv.symm y) i))) = eAP_fin3 (eF_equiv.symm y) := by
      funext i; exact eR.symm_apply_apply _
    rw [h, eAP_fin3.symm_apply_apply, eF_equiv.apply_symm_apply]

private instance : Module.Free RSub F :=
  Module.Free.of_equiv eF_fin3

private instance : Module.Finite RSub F :=
  Module.Finite.equiv eF_fin3

private lemma basis_P_of_unit_basis {ιIdx : Type} [Fintype ιIdx]
    (b : Module.Basis ιIdx RSub F) {i₀ : ιIdx} (hu : IsUnit (b i₀)) :
    Nonempty (Module.Basis (Fin 2) A P) := by
  classical
  -- Step 1: Multiply basis by u⁻¹ so that the i₀-th basis element is 1
  let u : Fˣ := hu.unit
  let mulInv : F ≃ₗ[RSub] F :=
    { toFun := fun x => (↑(u⁻¹) : F) * x
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun r x => by
        change (↑(u⁻¹) : F) * ((r : F) * x) = (r : F) * ((↑(u⁻¹) : F) * x)
        ring
      invFun := fun x => (↑u : F) * x
      left_inv := fun x => by
        change (↑u : F) * ((↑(u⁻¹) : F) * x) = x
        rw [← mul_assoc, Units.mul_inv, one_mul]
      right_inv := fun x => by
        change (↑(u⁻¹) : F) * ((↑u : F) * x) = x
        rw [← mul_assoc, Units.inv_mul, one_mul] }
  let b' : Module.Basis ιIdx RSub F := b.map mulInv
  have hb'0 : b' i₀ = 1 := by
    change (↑(u⁻¹) : F) * b i₀ = 1
    have hbi : b i₀ = (↑u : F) := hu.unit_spec.symm
    rw [hbi]
    exact u.inv_mul
  -- Step 2: Cardinality of ιIdx is 3
  have hcard : Fintype.card ιIdx = 3 := by
    have h1 := Module.Basis.mk_eq_rank'' b'
    let b3 : Module.Basis (Fin 3) RSub F := (Pi.basisFun RSub (Fin 3)).map eF_fin3
    have h2 := Module.Basis.mk_eq_rank'' b3
    have h3 : Cardinal.mk ιIdx = Cardinal.mk (Fin 3) := h1.trans h2.symm
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_fin] at h3
    exact Nat.cast_injective h3
  -- Step 3: Project {i // i ≠ i₀} onto P along eF_equiv
  let πP : F →+ P :=
    { toFun := fun x => (eF_equiv.symm x).2
      map_zero' := by
        have h0 : eF_equiv (0 : A × P) = 0 := Subtype.ext ιFun_zero
        rw [← h0, eF_equiv.symm_apply_apply]; rfl
      map_add' := fun x y => by rw [eF_equiv_symm_add]; rfl }
  have hπP_smul : ∀ (r : RSub) (x : F), πP (r • x) = eR.symm r • πP x := by
    intro r x
    change (eF_equiv.symm (r • x)).2 = eR.symm r • (eF_equiv.symm x).2
    rw [eF_equiv_symm_smul]
    rfl
  have hπ1 : πP 1 = 0 := by
    change (eF_equiv.symm 1).2 = 0
    rw [← eF_equiv_one, eF_equiv.symm_apply_apply]
  let J := {i : ιIdx // i ≠ i₀}
  have hcardJ : Fintype.card J = 2 := by
    have h1 : Fintype.card {i : ιIdx // i = i₀} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, h1, hcard]
  let fJ : J → P := fun j => πP (b' j.1)
  have hli : LinearIndependent A fJ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let x : F := ∑ j : J, eR (c j) • b' j.1
    set a₀ : A := (eF_equiv.symm x).1
    let cFull : ιIdx → RSub := fun i =>
      if h : i = i₀ then -eR a₀
      else eR (c ⟨i, h⟩)
    have hπx : πP x = 0 := by
      dsimp [x]
      rw [map_sum]
      have hterm : ∀ j : J, πP (eR (c j) • b' j.1) = c j • fJ j := by
        intro j
        rw [hπP_smul, eR.symm_apply_apply]
      simp_rw [hterm]
      exact hc
    have hx_eq : x = eR a₀ • (1 : F) := by
      have h1 : eF_equiv.symm x = (a₀, 0) := Prod.ext rfl hπx
      have h2 : (a₀, (0 : P)) = eR.symm (eR a₀) • ((1 : A), (0 : P)) := by
        apply Prod.ext
        · change a₀ = eR.symm (eR a₀) * 1
          simp
        · change (0 : P) = eR.symm (eR a₀) • (0 : P)
          simp
      calc
        x = eF_equiv (eF_equiv.symm x) := (eF_equiv.apply_symm_apply x).symm
        _ = eF_equiv (a₀, 0) := by rw [h1]
        _ = eF_equiv (eR.symm (eR a₀) • ((1 : A), (0 : P))) := by rw [h2]
        _ = eR a₀ • (1 : F) := by rw [eF_equiv_smul, eF_equiv_one]
    have hsum0 : ∑ i : ιIdx, cFull i • b' i = 0 := by
      have hsplit : ∑ i : ιIdx, cFull i • b' i =
          cFull i₀ • b' i₀ + ∑ i ∈ Finset.univ.erase i₀, cFull i • b' i :=
        (Finset.add_sum_erase Finset.univ (fun i => cFull i • b' i) (Finset.mem_univ i₀)).symm
      rw [hsplit]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, cFull i • b' i = x := by
        dsimp [x]
        refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
          (fun i hi => ?_)
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        simp [cFull, hne]
      rw [hrest, hb'0]
      simp only [cFull, ↓reduceDIte]
      rw [hx_eq, neg_smul, neg_add_cancel]
    have hzero := Fintype.linearIndependent_iff.mp b'.linearIndependent cFull hsum0
    intro j
    have hj := hzero j.1
    simp only [cFull, j.2, ↓reduceDIte] at hj
    exact eR.injective (by simpa using hj)
  have hspan : ⊤ ≤ Submodule.span A (Set.range fJ) := by
    intro p _
    let x : F := eF_equiv (0, p)
    have hx_repr : x = ∑ i : ιIdx, b'.repr x i • b' i := (b'.sum_repr x).symm
    have hp_eq : p = πP x := by
      change p = (eF_equiv.symm (eF_equiv (0, p))).2
      rw [eF_equiv.symm_apply_apply]
    rw [hp_eq, hx_repr, map_sum]
    have hsplit : ∑ i : ιIdx, πP (b'.repr x i • b' i) =
        πP (b'.repr x i₀ • b' i₀) + ∑ i ∈ Finset.univ.erase i₀, πP (b'.repr x i • b' i) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
    rw [hsplit, hb'0, hπP_smul, hπ1, smul_zero, zero_add]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    rw [hπP_smul]
    exact Submodule.smul_mem _ (eR.symm (b'.repr x i))
      (Submodule.subset_span ⟨⟨i, hne⟩, rfl⟩)
  let bJ : Module.Basis J A P := Module.Basis.mk hli hspan
  exact ⟨bJ.reindex (Fintype.equivFinOfCardEq hcardJ)⟩

private lemma exists_poly_tangent_field_of_basis_P (bP : Module.Basis (Fin 2) A P) :
    ∃ q₀ q₁ q₂ : MvPolynomial (Fin 3) ℝ,
      ∀ p : Fin 3 → ℝ, p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 →
        (MvPolynomial.eval p q₀ * p 0 + MvPolynomial.eval p q₁ * p 1 +
          MvPolynomial.eval p q₂ * p 2 = 0) ∧
        ¬ (MvPolynomial.eval p q₀ = 0 ∧ MvPolynomial.eval p q₁ = 0 ∧
          MvPolynomial.eval p q₂ = 0) := by
  let e₀ : P := bP 0
  let e₁ : P := bP 1
  refine ⟨(e₀.1 0).2.choose, (e₀.1 1).2.choose, (e₀.1 2).2.choose, fun p hp => ?_⟩
  let ev := evalPt p hp
  have hev0 : MvPolynomial.eval p (e₀.1 0).2.choose = ev (e₀.1 0) :=
    (evalPt_spec p hp (e₀.1 0) _ (e₀.1 0).2.choose_spec).symm
  have hev1 : MvPolynomial.eval p (e₀.1 1).2.choose = ev (e₀.1 1) :=
    (evalPt_spec p hp (e₀.1 1) _ (e₀.1 1).2.choose_spec).symm
  have hev2 : MvPolynomial.eval p (e₀.1 2).2.choose = ev (e₀.1 2) :=
    (evalPt_spec p hp (e₀.1 2) _ (e₀.1 2).2.choose_spec).symm
  constructor
  · rw [hev0, hev1, hev2, ← evalPt_x p hp, ← evalPt_y p hp, ← evalPt_z p hp]
    have hdot : e₀.1 0 * xA + e₀.1 1 * yA + e₀.1 2 * zA = 0 := e₀.2
    have h := congrArg ev hdot
    simpa [ev, map_add, map_mul, map_zero] using h
  · rintro ⟨hz0, hz1, hz2⟩
    rw [hev0] at hz0
    rw [hev1] at hz1
    rw [hev2] at hz2
    have hcol : ∀ v : P, ∃ c : ℝ, ∀ k : Fin 3, ev (v.1 k) = c * ev (e₁.1 k) := by
      intro v
      have hv : v = bP.repr v 0 • e₀ + bP.repr v 1 • e₁ := by
        have h := (bP.sum_repr v).symm
        rw [Fin.sum_univ_two] at h
        exact h
      refine ⟨ev (bP.repr v 1), fun k => ?_⟩
      have hvk : v.1 k = bP.repr v 0 * e₀.1 k + bP.repr v 1 * e₁.1 k := by
        have := congrArg (fun w : P => w.1 k) hv
        simpa [smul_eq_mul] using this
      rw [hvk, map_add, map_mul, map_mul]
      fin_cases k
      · simp [hz0]
      · simp [hz1]
      · simp [hz2]
    let v01 : P := ⟨![-yA, xA, 0], by rw [mem_P_iff]; simp; ring⟩
    let v02 : P := ⟨![-zA, 0, xA], by rw [mem_P_iff]; simp; ring⟩
    let v12 : P := ⟨![0, -zA, yA], by rw [mem_P_iff]; simp; ring⟩
    obtain ⟨c01, h01⟩ := hcol v01
    obtain ⟨c02, h02⟩ := hcol v02
    obtain ⟨c12, h12⟩ := hcol v12
    have h01_0 : -p 1 = c01 * ev (e₁.1 0) := by
      simpa [v01, ev, evalPt_y] using h01 0
    have h01_1 : p 0 = c01 * ev (e₁.1 1) := by
      simpa [v01, ev, evalPt_x] using h01 1
    have h01_2 : (0 : ℝ) = c01 * ev (e₁.1 2) := by
      simpa [v01] using h01 2
    have h02_0 : -p 2 = c02 * ev (e₁.1 0) := by
      simpa [v02, ev, evalPt_z] using h02 0
    have h02_1 : (0 : ℝ) = c02 * ev (e₁.1 1) := by
      simpa [v02] using h02 1
    have h02_2 : p 0 = c02 * ev (e₁.1 2) := by
      simpa [v02, ev, evalPt_x] using h02 2
    have h12_0 : (0 : ℝ) = c12 * ev (e₁.1 0) := by
      simpa [v12] using h12 0
    have h12_1 : -p 2 = c12 * ev (e₁.1 1) := by
      simpa [v12, ev, evalPt_z] using h12 1
    have h12_2 : p 1 = c12 * ev (e₁.1 2) := by
      simpa [v12, ev, evalPt_y] using h12 2
    have hp0sq : p 0 ^ 2 = 0 := by
      calc p 0 ^ 2 = (c01 * ev (e₁.1 1)) * (c02 * ev (e₁.1 2)) := by rw [← h01_1, ← h02_2]; ring
        _ = (c01 * ev (e₁.1 2)) * (c02 * ev (e₁.1 1)) := by ring
        _ = 0 := by rw [← h01_2, ← h02_1]; ring
    have hp1sq : p 1 ^ 2 = 0 := by
      calc p 1 ^ 2 = -((-p 1) * p 1) := by ring
        _ = -((c01 * ev (e₁.1 0)) * (c12 * ev (e₁.1 2))) := by rw [← h01_0, ← h12_2]
        _ = -((c01 * ev (e₁.1 2)) * (c12 * ev (e₁.1 0))) := by ring
        _ = 0 := by rw [← h01_2, ← h12_0]; ring
    have hp2sq : p 2 ^ 2 = 0 := by
      calc p 2 ^ 2 = (-p 2) * (-p 2) := by ring
        _ = (c02 * ev (e₁.1 0)) * (c12 * ev (e₁.1 1)) := by rw [← h02_0, ← h12_1]
        _ = (c02 * ev (e₁.1 1)) * (c12 * ev (e₁.1 0)) := by ring
        _ = 0 := by rw [← h02_1, ← h12_0]; ring
    linarith

/-! ### Part 4: Hairy Ball Theorem for polynomial vector fields (Milnor 1978) -/

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma E3_norm_sq (x : E3) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma E3_inner (x y : E3) :
    inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [mul_comm]

private lemma contDiff_mvPoly_eval (q : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ 1 (fun x : E3 => MvPolynomial.eval x.ofLp q) := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    simpa using (contDiff_const (c := r) : ContDiff ℝ 1 (fun _ : E3 => r))
  | add p₁ p₂ hp₁ hp₂ =>
    simpa only [map_add] using hp₁.add hp₂
  | mul_X p i hp =>
    have hproj : ContDiff ℝ 1 (fun x : E3 => x.ofLp i) :=
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hproj

private lemma det_id_add_smul_expand (M : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    (1 + t • M).det =
      1 + (M 0 0 + M 1 1 + M 2 2) * t +
      (M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 -
        M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 1 2 * M 2 1) * t ^ 2 +
      M.det * t ^ 3 := by
  simp [Matrix.det_fin_three]
  ring

private lemma poly_sqrt_contradiction {ε d c b a : ℝ} (hε : 0 < ε)
    (h : ∀ t ∈ Set.Ioo (-ε) ε,
      Real.sqrt (1 + t ^ 2) ^ 3 = d + c * t + b * t ^ 2 + a * t ^ 3) : False := by
  let Q : Polynomial ℝ :=
    (1 + Polynomial.X ^ 2) ^ 3 -
      (Polynomial.C d + Polynomial.C c * Polynomial.X +
        Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X ^ 3) ^ 2
  have hQ_eval : ∀ t ∈ Set.Ioo (-ε) ε, Polynomial.eval t Q = 0 := by
    intro t ht
    have hsq : (Real.sqrt (1 + t ^ 2) ^ 3) ^ 2 = (1 + t ^ 2) ^ 3 := by
      have hpos : 0 ≤ 1 + t ^ 2 := by positivity
      calc
        (Real.sqrt (1 + t ^ 2) ^ 3) ^ 2 = (Real.sqrt (1 + t ^ 2) ^ 2) ^ 3 := by ring
        _ = (1 + t ^ 2) ^ 3 := by rw [Real.sq_sqrt hpos]
    have hval := h t ht
    have heq : (1 + t ^ 2) ^ 3 = (d + c * t + b * t ^ 2 + a * t ^ 3) ^ 2 := by
      rw [← hsq, hval]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
    linarith
  have hQ0 : Q = 0 := by
    by_contra hne
    have hsub : Set.Ioo (-ε) ε ⊆ (Q.roots.toFinset : Set ℝ) := by
      intro t ht
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hQ_eval t ht
    have hinf : (Set.Ioo (-ε) ε).Infinite := Set.Ioo_infinite (by linarith)
    exact hinf ((Q.roots.toFinset.finite_toSet).subset hsub)
  have hQexp :
      Q = Polynomial.C (1 - d ^ 2) + Polynomial.C (-2 * c * d) * Polynomial.X +
          Polynomial.C (3 - c ^ 2 - 2 * b * d) * Polynomial.X ^ 2 +
          Polynomial.C (-2 * a * d - 2 * b * c) * Polynomial.X ^ 3 +
          Polynomial.C (3 - b ^ 2 - 2 * a * c) * Polynomial.X ^ 4 +
          Polynomial.C (-2 * a * b) * Polynomial.X ^ 5 +
          Polynomial.C (1 - a ^ 2) * Polynomial.X ^ 6 := by
    dsimp only [Q]
    simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one]
    ring
  rw [hQexp] at hQ0
  have hcoeff : ∀ k : ℕ,
      (Polynomial.C (1 - d ^ 2) + Polynomial.C (-2 * c * d) * Polynomial.X +
        Polynomial.C (3 - c ^ 2 - 2 * b * d) * Polynomial.X ^ 2 +
        Polynomial.C (-2 * a * d - 2 * b * c) * Polynomial.X ^ 3 +
        Polynomial.C (3 - b ^ 2 - 2 * a * c) * Polynomial.X ^ 4 +
        Polynomial.C (-2 * a * b) * Polynomial.X ^ 5 +
        Polynomial.C (1 - a ^ 2) * Polynomial.X ^ 6).coeff k = 0 := fun k => by
    rw [hQ0, Polynomial.coeff_zero]
  have hc0 : 1 - d ^ 2 = 0 := by
    have := hcoeff 0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X_pow, Polynomial.coeff_X] at this
    norm_num at this
    linarith
  have hc1 : c = 0 ∨ d = 0 := by
    have := hcoeff 1
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X_pow, Polynomial.coeff_X] at this
    norm_num at this
    exact this
  have hc2 : 3 - c ^ 2 - 2 * b * d = 0 := by
    have := hcoeff 2
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X_pow, Polynomial.coeff_X] at this
    norm_num at this
    linarith
  have hc5 : a = 0 ∨ b = 0 := by
    have := hcoeff 5
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X_pow, Polynomial.coeff_X] at this
    norm_num at this
    exact this
  have hc6 : 1 - a ^ 2 = 0 := by
    have := hcoeff 6
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X_pow, Polynomial.coeff_X] at this
    norm_num at this
    linarith
  have hc : c = 0 := hc1.resolve_right (by intro hd; rw [hd] at hc0; norm_num at hc0)
  have hb : b = 0 := hc5.resolve_left (by intro ha; rw [ha] at hc6; norm_num at hc6)
  rw [hb, hc] at hc2
  linarith

private lemma no_poly_tangent_field (q₀ q₁ q₂ : MvPolynomial (Fin 3) ℝ)
    (h : ∀ p : Fin 3 → ℝ, p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 →
      (MvPolynomial.eval p q₀ * p 0 + MvPolynomial.eval p q₁ * p 1 +
        MvPolynomial.eval p q₂ * p 2 = 0) ∧
      ¬ (MvPolynomial.eval p q₀ = 0 ∧ MvPolynomial.eval p q₁ = 0 ∧
        MvPolynomial.eval p q₂ = 0)) : False := by
  let V₀ : E3 → E3 := fun x =>
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![MvPolynomial.eval x.ofLp q₀, MvPolynomial.eval x.ofLp q₁, MvPolynomial.eval x.ofLp q₂]
  have hV₀_contDiff : ContDiff ℝ 1 V₀ := by
    have hpi : ContDiff ℝ 1 (fun x : E3 =>
        ![MvPolynomial.eval x.ofLp q₀, MvPolynomial.eval x.ofLp q₁, MvPolynomial.eval x.ofLp q₂]) := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      · simpa using contDiff_mvPoly_eval q₀
      · simpa using contDiff_mvPoly_eval q₁
      · simpa using contDiff_mvPoly_eval q₂
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.contDiff.comp hpi
  have hV₀_sphere : ∀ u : E3, ‖u‖ = 1 → inner ℝ (V₀ u) u = 0 ∧ V₀ u ≠ 0 := by
    intro u hu
    have hu2 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2 = 1 := by
      rw [← E3_norm_sq u, hu, one_pow]
    obtain ⟨horth, hnz⟩ := h u.ofLp hu2
    refine ⟨?_, ?_⟩
    · rw [E3_inner]
      simpa [V₀] using horth
    · intro h0
      apply hnz
      have h0' : (V₀ u).ofLp 0 = 0 ∧ (V₀ u).ofLp 1 = 0 ∧ (V₀ u).ofLp 2 = 0 := by
        rw [h0]; simp
      simpa [V₀] using h0'
  -- Normalized 1-homogeneous tangent vector field W on E3
  let W : E3 → E3 := fun x => (‖x‖ / ‖V₀ (‖x‖⁻¹ • x)‖) • V₀ (‖x‖⁻¹ • x)
  have hW_zero : W 0 = 0 := by simp [W]
  have hunit_of_ne : ∀ {x : E3}, x ≠ 0 → ‖‖x‖⁻¹ • x‖ = 1 := by
    intro x hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hV₀_unit_ne : ∀ {x : E3}, x ≠ 0 → V₀ (‖x‖⁻¹ • x) ≠ 0 := fun hx =>
    (hV₀_sphere _ (hunit_of_ne hx)).2
  have hW_norm : ∀ x : E3, ‖W x‖ = ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hx, hW_zero]
    · have hvn : ‖V₀ (‖x‖⁻¹ • x)‖ ≠ 0 := norm_ne_zero_iff.mpr (hV₀_unit_ne hx)
      have hvpos : 0 < ‖V₀ (‖x‖⁻¹ • x)‖ := norm_pos_iff.mpr (hV₀_unit_ne hx)
      dsimp only [W]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg x) hvpos.le),
        div_mul_cancel₀ _ hvn]
  have hW_inner : ∀ x : E3, inner ℝ (W x) x = 0 := by
    intro x
    by_cases hx : x = 0
    · simp [hx, hW_zero]
    · have horth := (hV₀_sphere _ (hunit_of_ne hx)).1
      have hx_eq : x = ‖x‖ • (‖x‖⁻¹ • x) := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
      have h2 : inner ℝ (W x) x = inner ℝ (W x) (‖x‖ • (‖x‖⁻¹ • x)) :=
        congrArg (inner ℝ (W x)) hx_eq
      rw [h2]
      dsimp only [W]
      rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
  have hW_smul_pos : ∀ {r : ℝ}, 0 < r → ∀ x : E3, W (r • x) = r • W x := by
    intro r hr x
    by_cases hx : x = 0
    · simp [hx, hW_zero]
    · have hnr : ‖r • x‖ = r * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have hunit : ‖r • x‖⁻¹ • (r • x) = ‖x‖⁻¹ • x := by
        rw [hnr, mul_inv, smul_smul]
        have hr0 : r ≠ 0 := hr.ne'
        have : r⁻¹ * ‖x‖⁻¹ * r = ‖x‖⁻¹ := by field_simp [hr0]
        rw [this]
      dsimp only [W]
      rw [hunit, hnr, mul_div_assoc, mul_smul]
  have hnorm_ft : ∀ (t : ℝ) (x : E3), ‖x + t • W x‖ = Real.sqrt (1 + t ^ 2) * ‖x‖ := by
    intro t x
    have hsq : ‖x + t • W x‖ ^ 2 = (Real.sqrt (1 + t ^ 2) * ‖x‖) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hW_norm, inner_smul_right,
        real_inner_comm, hW_inner, mul_zero, mul_zero, add_zero, mul_pow, sq_abs,
        mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]
      ring
    have h1 : 0 ≤ ‖x + t • W x‖ := norm_nonneg _
    have h2 : 0 ≤ Real.sqrt (1 + t ^ 2) * ‖x‖ := by positivity
    nlinarith
  -- Smoothness of W away from 0
  have hW_contDiffAt : ∀ {x : E3}, x ≠ 0 → ContDiffAt ℝ 1 W x := by
    intro x hx
    have hnorm_cd : ContDiffAt ℝ 1 (fun y : E3 => ‖y‖) x :=
      contDiffAt_id.norm ℝ hx
    have hinv_cd : ContDiffAt ℝ 1 (fun y : E3 => ‖y‖⁻¹) x :=
      hnorm_cd.inv (norm_ne_zero_iff.mpr hx)
    have hunit_cd : ContDiffAt ℝ 1 (fun y : E3 => ‖y‖⁻¹ • y) x :=
      hinv_cd.smul contDiffAt_id
    have hV_cd : ContDiffAt ℝ 1 (fun y : E3 => V₀ (‖y‖⁻¹ • y)) x :=
      hV₀_contDiff.contDiffAt.comp x hunit_cd
    have hVnorm_cd : ContDiffAt ℝ 1 (fun y : E3 => ‖V₀ (‖y‖⁻¹ • y)‖) x :=
      hV_cd.norm ℝ (hV₀_unit_ne hx)
    have hVnorm_ne : ‖V₀ (‖x‖⁻¹ • x)‖ ≠ 0 := norm_ne_zero_iff.mpr (hV₀_unit_ne hx)
    have hquot_cd : ContDiffAt ℝ 1 (fun y : E3 => ‖y‖ / ‖V₀ (‖y‖⁻¹ • y)‖) x :=
      hnorm_cd.div hVnorm_cd hVnorm_ne
    exact hquot_cd.smul hV_cd
  have hW_diffAt : ∀ {x : E3}, x ≠ 0 → DifferentiableAt ℝ W x := fun hx =>
    (hW_contDiffAt hx).differentiableAt (by simp)
  have hfderiv_W_contAt : ∀ {x : E3}, x ≠ 0 → ContinuousAt (fderiv ℝ W) x := fun hx =>
    (hW_contDiffAt hx).continuousAt_fderiv (by simp)
  -- Homogeneity of fderiv ℝ W
  have hfderiv_W_smul_pos : ∀ {r : ℝ}, 0 < r → ∀ {x : E3}, x ≠ 0 →
      fderiv ℝ W (r • x) = fderiv ℝ W x := by
    intro r hr x hx
    have hrx : r • x ≠ 0 := smul_ne_zero hr.ne' hx
    have h1 : HasFDerivAt (fun y : E3 => W (r • y))
        ((fderiv ℝ W (r • x)).comp (r • ContinuousLinearMap.id ℝ E3)) x := by
      have hd1 : HasFDerivAt W (fderiv ℝ W (r • x)) (r • x) := (hW_diffAt hrx).hasFDerivAt
      have hd2 : HasFDerivAt (fun y : E3 => r • y) (r • ContinuousLinearMap.id ℝ E3) x :=
        (hasFDerivAt_id x).const_smul r
      exact hd1.comp x hd2
    have h2 : HasFDerivAt (fun y : E3 => r • W y) (r • fderiv ℝ W x) x :=
      (hW_diffAt hx).hasFDerivAt.const_smul r
    have heq_fun : (fun y : E3 => W (r • y)) = (fun y : E3 => r • W y) :=
      funext (hW_smul_pos hr)
    rw [heq_fun] at h1
    have huniq := h1.unique h2
    have hcomp : (fderiv ℝ W (r • x)).comp (r • ContinuousLinearMap.id ℝ E3) =
        r • fderiv ℝ W (r • x) := by
      ext v
      simp
    rw [hcomp] at huniq
    exact smul_right_injective (E3 →L[ℝ] E3) hr.ne' huniq
  -- Uniform bound on ‖fderiv ℝ W x‖ for all x ≠ 0
  have hsphere_compact : IsCompact (Metric.sphere (0 : E3) 1) := isCompact_sphere 0 1
  have hcont_sphere : ContinuousOn (fderiv ℝ W) (Metric.sphere (0 : E3) 1) := by
    intro x hx
    have hxne : x ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, h0, dist_zero_right, norm_zero] at hx
      norm_num at hx
    exact (hfderiv_W_contAt hxne).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hsphere_compact.exists_bound_of_continuousOn hcont_sphere
  let L : ℝ := max (max M₀ 0) 1
  have hL_ge1 : 1 ≤ L := le_max_right _ _
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hfderiv_bound : ∀ {x : E3}, x ≠ 0 → ‖fderiv ℝ W x‖ ≤ L := by
    intro x hx
    have hr : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)
    have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E3) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact hunit_of_ne hx
    rw [← hfderiv_W_smul_pos hr hx]
    exact (hM₀ _ hmem).trans ((le_max_left M₀ 0).trans (le_max_left _ 1))
  -- W is globally L-Lipschitz on all of E3
  have hW_lip : ∀ x y : E3, ‖W y - W x‖ ≤ L * ‖y - x‖ := by
    intro x y
    by_cases hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • x + s • y ≠ 0
    · let γ : ℝ → E3 := fun s => W ((1 - s) • x + s • y)
      have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt γ ((fderiv ℝ W ((1 - s) • x + s • y)) (y - x)) (Set.Icc 0 1) s := by
        intro s hs
        have hlin : HasDerivAt (fun t : ℝ => (1 - t) • x + t • y) (y - x) s := by
          have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) s :=
            (hasDerivAt_id s).const_sub (1 : ℝ)
          have h1 : HasDerivAt (fun t : ℝ => (1 - t) • x) ((-1 : ℝ) • x) s :=
            hsub.smul_const x
          have h2 : HasDerivAt (fun t : ℝ => t • y) ((1 : ℝ) • y) s :=
            (hasDerivAt_id s).smul_const y
          have h3 : HasDerivAt (fun t : ℝ => (1 - t) • x + t • y) ((-1 : ℝ) • x + (1 : ℝ) • y) s :=
            h1.add h2
          have hv : (-1 : ℝ) • x + (1 : ℝ) • y = y - x := by
            rw [neg_smul, one_smul, one_smul, sub_eq_add_neg, add_comm]
          rwa [hv] at h3
        have hdW : HasFDerivAt W (fderiv ℝ W ((1 - s) • x + s • y)) ((1 - s) • x + s • y) :=
          (hW_diffAt (hseg s hs)).hasFDerivAt
        exact (hdW.comp_hasDerivAt s hlin).hasDerivWithinAt
      have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖(fderiv ℝ W ((1 - s) • x + s • y)) (y - x)‖ ≤ L * ‖y - x‖ := by
        intro s hs
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hfderiv_bound (hseg s hs)) (norm_nonneg _))
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
        (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one)
        (Set.right_mem_Icc.mpr zero_le_one)
      have hγ0 : γ 0 = W x := by simp [γ]
      have hγ1 : γ 1 = W y := by simp [γ]
      rw [hγ1, hγ0] at hmvt
      simpa using hmvt
    · push Not at hseg
      obtain ⟨s, hs, h0⟩ := hseg
      have hnorm_sum : ‖x‖ + ‖y‖ = ‖y - x‖ := by
        by_cases hs0 : s = 0
        · rw [hs0] at h0
          simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
          simp [h0]
        · by_cases hs1 : s = 1
          · rw [hs1] at h0
            simp only [sub_self, zero_smul, one_smul, zero_add] at h0
            simp [h0]
          · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
            have h1s_pos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
            have hy_eq : y = (-((1 - s) / s)) • x := by
              have hsy : s • y = -((1 - s) • x) := eq_neg_of_add_eq_zero_right h0
              calc
                y = s⁻¹ • (s • y) := by rw [smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
                _ = s⁻¹ • (-((1 - s) • x)) := by rw [hsy]
                _ = (-((1 - s) / s)) • x := by
                      rw [smul_neg, smul_smul, neg_smul]
                      congr 1
                      field_simp [hs_pos.ne']
            have hyx : y - x = (-(1 / s)) • x := by
              calc
                y - x = (-((1 - s) / s)) • x - (1 : ℝ) • x := by rw [hy_eq, one_smul]
                _ = (-((1 - s) / s) - 1) • x := (sub_smul _ _ _).symm
                _ = (-(1 / s)) • x := by
                      congr 1
                      field_simp [hs_pos.ne']
                      ring
            rw [hyx, hy_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_neg, abs_neg, abs_of_pos (div_pos h1s_pos hs_pos),
              abs_of_pos (div_pos one_pos hs_pos)]
            have : (1 : ℝ) + (1 - s) / s = 1 / s := by field_simp [hs_pos.ne']; ring
            calc
              ‖x‖ + (1 - s) / s * ‖x‖ = (1 + (1 - s) / s) * ‖x‖ := by ring
              _ = 1 / s * ‖x‖ := by rw [this]
      calc
        ‖W y - W x‖ ≤ ‖W y‖ + ‖W x‖ := norm_sub_le _ _
        _ = ‖y‖ + ‖x‖ := by rw [hW_norm, hW_norm]
        _ = ‖x‖ + ‖y‖ := add_comm _ _
        _ = ‖y - x‖ := hnorm_sum
        _ = 1 * ‖y - x‖ := (one_mul _).symm
        _ ≤ L * ‖y - x‖ := mul_le_mul_of_nonneg_right hL_ge1 (norm_nonneg _)
  -- Define the annulus S = {x | 1 ≤ ‖x‖ ≤ 2} and the family f t x = x + t • W x
  let S : Set E3 := {x : E3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  let f : ℝ → E3 → E3 := fun t x => x + t • W x
  have hS_closed : IsClosed S :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hS_sub_ball : S ⊆ Metric.closedBall (0 : E3) 2 := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2
  have hS_compact : IsCompact S := (isCompact_closedBall (0 : E3) 2).of_isClosed_subset hS_closed hS_sub_ball
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hS_lt_top : MeasureTheory.volume S < ⊤ := hS_compact.measure_lt_top
  have hS_pos : 0 < MeasureTheory.volume S := by
    let U : Set E3 := {x : E3 | 1 < ‖x‖ ∧ ‖x‖ < 2}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hU_nonempty : U.Nonempty := by
      let e0 : E3 := EuclideanSpace.basisFun (Fin 3) ℝ 0
      refine ⟨(3 / 2 : ℝ) • e0, ?_⟩
      have he0 : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
      have hnorm : ‖(3 / 2 : ℝ) • e0‖ = 3 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), he0, mul_one]
      simp only [U, Set.mem_ofPred_eq, hnorm]
      constructor <;> norm_num
    have hU_sub : U ⊆ S := fun x hx => ⟨hx.1.le, hx.2.le⟩
    exact lt_of_lt_of_le (hU_open.measure_pos MeasureTheory.volume hU_nonempty)
      (MeasureTheory.measure_mono hU_sub)
  have hvolS_pos : 0 < (MeasureTheory.volume S).toReal :=
    ENNReal.toReal_pos hS_pos.ne' hS_lt_top.ne
  -- Bijectivity of f t on E3 for |t| < 1 / (2 * L)
  have hf_bij : ∀ {t : ℝ}, |t| < 1 / (2 * L) → Function.Bijective (f t) := by
    intro t ht
    have htL_lt : |t| * L < 1 / 2 := by
      have := mul_lt_mul_of_pos_right ht hL_pos
      have hLne : L ≠ 0 := hL_pos.ne'
      have hsimp : 1 / (2 * L) * L = 1 / 2 := by field_simp [hLne]
      linarith
    constructor
    · intro x y hxy
      have hsub0 : (x + t • W x) - (y + t • W y) = 0 := sub_eq_zero.mpr hxy
      have hdiff : x - y = -(t • (W x - W y)) := by
        rw [smul_sub]
        apply eq_neg_of_add_eq_zero_left
        calc
          x - y + (t • W x - t • W y) = (x + t • W x) - (y + t • W y) := by abel
          _ = 0 := hsub0
      have hle : ‖x - y‖ ≤ (1 / 2) * ‖x - y‖ := by
        calc
          ‖x - y‖ = ‖-(t • (W x - W y))‖ := by rw [hdiff]
          _ = |t| * ‖W x - W y‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
          _ ≤ |t| * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hW_lip y x) (abs_nonneg t)
          _ = (|t| * L) * ‖x - y‖ := by ring
          _ ≤ (1 / 2) * ‖x - y‖ := mul_le_mul_of_nonneg_right htL_lt.le (norm_nonneg _)
      have h0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    · intro y
      let K_nn : NNReal := ⟨1 / 2, by norm_num⟩
      have hK_lt : K_nn < 1 := by
        change (1 / 2 : ℝ) < 1
        norm_num
      let T : E3 → E3 := fun x => y - t • W x
      have hT_lip : LipschitzWith K_nn T := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro x₁ x₂
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : T x₁ - T x₂ = (-t) • (W x₁ - W x₂) := by
          dsimp only [T]
          rw [sub_sub_sub_cancel_left, neg_smul, smul_sub, sub_eq_add_neg, neg_sub]
          abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg]
        calc
          |t| * ‖W x₁ - W x₂‖ ≤ |t| * (L * ‖x₁ - x₂‖) :=
            mul_le_mul_of_nonneg_left (hW_lip x₂ x₁) (abs_nonneg t)
          _ = (|t| * L) * ‖x₁ - x₂‖ := by ring
          _ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right htL_lt.le (norm_nonneg _)
      have hcontr : ContractingWith K_nn T := ⟨hK_lt, hT_lip⟩
      obtain ⟨x, hxfix, _, _⟩ := hcontr.exists_fixedPoint (0 : E3) (edist_ne_top 0 (T 0))
      refine ⟨x, ?_⟩
      change y - t • W x = x at hxfix
      calc
        f t x = x + t • W x := rfl
        _ = (y - t • W x) + t • W x := by rw [hxfix]
        _ = y := sub_add_cancel y _
  -- Image of S under f t is √(1+t²) • S
  have hf_image_S : ∀ {t : ℝ}, |t| < 1 / (2 * L) → f t '' S = Real.sqrt (1 + t ^ 2) • S := by
    intro t ht
    have hbij := hf_bij ht
    set c := Real.sqrt (1 + t ^ 2)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨c⁻¹ • f t x, ?_, ?_⟩
      · have hnorm : ‖c⁻¹ • f t x‖ = ‖x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos), hnorm_ft,
            inv_mul_cancel_left₀ hc_pos.ne']
        exact ⟨by rw [hnorm]; exact hx.1, by rw [hnorm]; exact hx.2⟩
      · simp [smul_smul, mul_inv_cancel₀ hc_pos.ne']
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx⟩ := hbij.2 (c • z)
      refine ⟨x, ?_, hx⟩
      have hnorm : c * ‖x‖ = c * ‖z‖ := by
        calc
          c * ‖x‖ = ‖f t x‖ := (hnorm_ft t x).symm
          _ = ‖c • z‖ := by rw [hx]
          _ = c * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      have hnx : ‖x‖ = ‖z‖ := mul_left_cancel₀ hc_pos.ne' hnorm
      exact ⟨by rw [hnx]; exact hz.1, by rw [hnx]; exact hz.2⟩
  -- Matrix representation of fderiv ℝ W and determinant coefficients on S
  let b3 : Module.Basis (Fin 3) ℝ E3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M : E3 → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    LinearMap.toMatrix b3 b3 (fderiv ℝ W x).toLinearMap
  have hM_entry : ∀ x i j, M x i j = EuclideanSpace.proj i ((fderiv ℝ W x) (b3 j)) := by
    intro x i j
    simp [M, LinearMap.toMatrix_apply, b3, EuclideanSpace.basisFun_repr]
  have hM_cont : ∀ i j, ContinuousOn (fun x => M x i j) S := by
    intro i j x hx
    have hxne : x ≠ 0 := by
      intro h0
      have := hx.1
      rw [h0, norm_zero] at this
      norm_num at this
    have h1 : ContinuousAt (fun y => (fderiv ℝ W y) (b3 j)) x :=
      ((ContinuousLinearMap.apply ℝ E3 (b3 j)).continuous.continuousAt).comp (hfderiv_W_contAt hxne)
    have h2 : ContinuousAt (fun y => EuclideanSpace.proj i ((fderiv ℝ W y) (b3 j))) x :=
      (EuclideanSpace.proj i).continuous.continuousAt.comp h1
    have hfun : (fun y => M y i j) = (fun y => EuclideanSpace.proj i ((fderiv ℝ W y) (b3 j))) :=
      funext fun y => hM_entry y i j
    rw [hfun]
    exact h2.continuousWithinAt
  let c₁ : E3 → ℝ := fun x => M x 0 0 + M x 1 1 + M x 2 2
  let c₂ : E3 → ℝ := fun x =>
    M x 0 0 * M x 1 1 + M x 0 0 * M x 2 2 + M x 1 1 * M x 2 2 -
      M x 0 1 * M x 1 0 - M x 0 2 * M x 2 0 - M x 1 2 * M x 2 1
  let c₃ : E3 → ℝ := fun x => (M x).det
  have hc₁_cont : ContinuousOn c₁ S :=
    ((hM_cont 0 0).add (hM_cont 1 1)).add (hM_cont 2 2)
  have hc₂_cont : ContinuousOn c₂ S :=
    ((((((hM_cont 0 0).mul (hM_cont 1 1)).add ((hM_cont 0 0).mul (hM_cont 2 2))).add
      ((hM_cont 1 1).mul (hM_cont 2 2))).sub ((hM_cont 0 1).mul (hM_cont 1 0))).sub
      ((hM_cont 0 2).mul (hM_cont 2 0))).sub ((hM_cont 1 2).mul (hM_cont 2 1))
  have hc₃_cont : ContinuousOn c₃ S := by
    have h3 : c₃ = fun x =>
        M x 0 0 * M x 1 1 * M x 2 2 - M x 0 0 * M x 1 2 * M x 2 1 -
          M x 0 1 * M x 1 0 * M x 2 2 + M x 0 1 * M x 1 2 * M x 2 0 +
          M x 0 2 * M x 1 0 * M x 2 1 - M x 0 2 * M x 1 1 * M x 2 0 :=
      funext fun x => Matrix.det_fin_three (M x)
    rw [h3]
    exact (((((((hM_cont 0 0).mul (hM_cont 1 1)).mul (hM_cont 2 2)).sub
      (((hM_cont 0 0).mul (hM_cont 1 2)).mul (hM_cont 2 1))).sub
      (((hM_cont 0 1).mul (hM_cont 1 0)).mul (hM_cont 2 2))).add
      (((hM_cont 0 1).mul (hM_cont 1 2)).mul (hM_cont 2 0))).add
      (((hM_cont 0 2).mul (hM_cont 1 0)).mul (hM_cont 2 1))).sub
      (((hM_cont 0 2).mul (hM_cont 1 1)).mul (hM_cont 2 0))
  obtain ⟨B₁, hB₁⟩ := hS_compact.exists_bound_of_continuousOn hc₁_cont
  obtain ⟨B₂, hB₂⟩ := hS_compact.exists_bound_of_continuousOn hc₂_cont
  obtain ⟨B₃, hB₃⟩ := hS_compact.exists_bound_of_continuousOn hc₃_cont
  let B : ℝ := max (max B₁ B₂) (max B₃ 0)
  have hB_nonneg : 0 ≤ B := (le_max_right B₃ 0).trans (le_max_right _ _)
  let ε : ℝ := min (1 / (2 * L)) (min 1 (1 / (6 * (B + 1))))
  have hε_pos : 0 < ε := by
    have h1 : 0 < 1 / (2 * L) := by positivity
    have h2 : 0 < 1 / (6 * (B + 1)) := by positivity
    exact lt_min h1 (lt_min one_pos h2)
  have hint1 : MeasureTheory.IntegrableOn (fun _ : E3 => (1 : ℝ)) S MeasureTheory.volume :=
    continuousOn_const.integrableOn_compact hS_compact
  have hint_c₁ : MeasureTheory.IntegrableOn c₁ S MeasureTheory.volume :=
    hc₁_cont.integrableOn_compact hS_compact
  have hint_c₂ : MeasureTheory.IntegrableOn c₂ S MeasureTheory.volume :=
    hc₂_cont.integrableOn_compact hS_compact
  have hint_c₃ : MeasureTheory.IntegrableOn c₃ S MeasureTheory.volume :=
    hc₃_cont.integrableOn_compact hS_compact
  -- Compute det (fderiv ℝ (f t) x) and equate the two volume expressions on (-ε, ε)
  have hvol_eq : ∀ t ∈ Set.Ioo (-ε) ε,
      Real.sqrt (1 + t ^ 2) ^ 3 =
        1 + ((∫ x in S, c₁ x) / (MeasureTheory.volume S).toReal) * t +
        ((∫ x in S, c₂ x) / (MeasureTheory.volume S).toReal) * t ^ 2 +
        ((∫ x in S, c₃ x) / (MeasureTheory.volume S).toReal) * t ^ 3 := by
    intro t ht
    have htabs : |t| < ε := abs_lt.mpr ht
    have htL : |t| < 1 / (2 * L) := lt_of_lt_of_le htabs (min_le_left _ _)
    have ht1 : |t| < 1 := lt_of_lt_of_le htabs ((min_le_right _ _).trans (min_le_left _ _))
    have htB : |t| < 1 / (6 * (B + 1)) :=
      lt_of_lt_of_le htabs ((min_le_right _ _).trans (min_le_right _ _))
    let f' : E3 → E3 →L[ℝ] E3 := fun x => ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ W x
    have hf_deriv : ∀ x ∈ S, HasFDerivWithinAt (f t) (f' x) S x := by
      intro x hx
      have hxne : x ≠ 0 := by
        intro h0; have := hx.1; rw [h0, norm_zero] at this; norm_num at this
      have hd : HasFDerivAt (f t) (f' x) x :=
        (hasFDerivAt_id x).add ((hW_diffAt hxne).hasFDerivAt.const_smul t)
      exact hd.hasFDerivWithinAt
    have hdet_eq : ∀ x : E3, (f' x).det = 1 + c₁ x * t + c₂ x * t ^ 2 + c₃ x * t ^ 3 := by
      intro x
      change LinearMap.det (ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ W x).toLinearMap = _
      rw [← LinearMap.det_toMatrix b3]
      have hmat : LinearMap.toMatrix b3 b3 (ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ W x).toLinearMap =
          1 + t • M x := by
        simp [M, map_add, map_smul]
      rw [hmat]
      exact det_id_add_smul_expand (M x) t
    have hdet_nonneg : ∀ x ∈ S, 0 ≤ 1 + c₁ x * t + c₂ x * t ^ 2 + c₃ x * t ^ 3 := by
      intro x hx
      have h1 : |c₁ x| ≤ B := (by simpa [Real.norm_eq_abs] using hB₁ x hx : |c₁ x| ≤ B₁).trans
        ((le_max_left B₁ B₂).trans (le_max_left _ _))
      have h2 : |c₂ x| ≤ B := (by simpa [Real.norm_eq_abs] using hB₂ x hx : |c₂ x| ≤ B₂).trans
        ((le_max_right B₁ B₂).trans (le_max_left _ _))
      have h3 : |c₃ x| ≤ B := (by simpa [Real.norm_eq_abs] using hB₃ x hx : |c₃ x| ≤ B₃).trans
        ((le_max_left B₃ 0).trans (le_max_right _ _))
      have hB1pos : 0 < B + 1 := by linarith
      have htB' : |t| * (6 * (B + 1)) < 1 := by
        have := mul_lt_mul_of_pos_right htB (by positivity : (0 : ℝ) < 6 * (B + 1))
        have hne : (6 * (B + 1) : ℝ) ≠ 0 := by positivity
        field_simp [hne] at this
        linarith
      have ha1 : |c₁ x * t| ≤ B * |t| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg t)
      have ha2 : |c₂ x * t ^ 2| ≤ B * |t| := by
        rw [abs_mul, abs_pow]
        have htsq : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
        calc |c₂ x| * |t| ^ 2 ≤ B * |t| ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
          _ ≤ B * |t| := mul_le_mul_of_nonneg_left htsq hB_nonneg
      have ha3 : |c₃ x * t ^ 3| ≤ B * |t| := by
        rw [abs_mul, abs_pow]
        have htcu : |t| ^ 3 ≤ |t| := by nlinarith [abs_nonneg t, sq_nonneg |t|]
        calc |c₃ x| * |t| ^ 3 ≤ B * |t| ^ 3 := mul_le_mul_of_nonneg_right h3 (pow_nonneg (abs_nonneg t) 3)
          _ ≤ B * |t| := mul_le_mul_of_nonneg_left htcu hB_nonneg
      have hl1 := neg_abs_le (c₁ x * t)
      have hl2 := neg_abs_le (c₂ x * t ^ 2)
      have hl3 := neg_abs_le (c₃ x * t ^ 3)
      nlinarith
    -- Change of variables
    have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      MeasureTheory.volume hS_meas hf_deriv (hf_bij htL).1.injOn (fun _ => 1)
    simp only [mul_one, MeasureTheory.setLIntegral_one] at hcov
    -- Scaling of Lebesgue measure
    have hscale : MeasureTheory.volume (f t '' S) =
        ENNReal.ofReal (Real.sqrt (1 + t ^ 2) ^ 3) * MeasureTheory.volume S := by
      rw [hf_image_S htL, MeasureTheory.Measure.addHaar_smul, finrank_euclideanSpace_fin,
        abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3)]
    -- Convert RHS lintegral to Bochner integral
    let g : E3 → ℝ := fun x => 1 + c₁ x * t + c₂ x * t ^ 2 + c₃ x * t ^ 3
    have hg_int : MeasureTheory.IntegrableOn g S MeasureTheory.volume :=
      ((hint1.add (hint_c₁.mul_const t)).add (hint_c₂.mul_const (t ^ 2))).add
        (hint_c₃.mul_const (t ^ 3))
    have hlint_eq : ∫⁻ x in S, ENNReal.ofReal |(f' x).det| = ENNReal.ofReal (∫ x in S, g x) := by
      have hcongr : (∫⁻ x in S, ENNReal.ofReal |(f' x).det|) = ∫⁻ x in S, ENNReal.ofReal (g x) := by
        refine MeasureTheory.setLIntegral_congr_fun hS_meas (fun x hx => ?_)
        rw [hdet_eq x, abs_of_nonneg (hdet_nonneg x hx)]
      rw [hcongr]
      have hae : 0 ≤ᵐ[MeasureTheory.volume.restrict S] g := by
        change ∀ᵐ x ∂(MeasureTheory.volume.restrict S), 0 ≤ g x
        rw [MeasureTheory.ae_restrict_iff' hS_meas]
        exact Filter.Eventually.of_forall hdet_nonneg
      exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int.integrable hae).symm
    have henn : ENNReal.ofReal (Real.sqrt (1 + t ^ 2) ^ 3) * MeasureTheory.volume S =
        ENNReal.ofReal (∫ x in S, g x) := by
      rw [← hscale, hcov, hlint_eq]
    have hg_int_nonneg : 0 ≤ ∫ x in S, g x :=
      MeasureTheory.setIntegral_nonneg hS_meas hdet_nonneg
    have hreal : Real.sqrt (1 + t ^ 2) ^ 3 * (MeasureTheory.volume S).toReal = ∫ x in S, g x := by
      have hto := congrArg ENNReal.toReal henn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (Real.sqrt_nonneg _) 3),
        ENNReal.toReal_ofReal hg_int_nonneg] at hto
      exact hto
    have hint_expand : ∫ x in S, g x =
        (MeasureTheory.volume S).toReal + (∫ x in S, c₁ x) * t +
        (∫ x in S, c₂ x) * t ^ 2 + (∫ x in S, c₃ x) * t ^ 3 := by
      have h12 : MeasureTheory.IntegrableOn (fun x => (1 : ℝ) + c₁ x * t) S MeasureTheory.volume :=
        hint1.add (hint_c₁.mul_const t)
      have h123 : MeasureTheory.IntegrableOn (fun x => (1 : ℝ) + c₁ x * t + c₂ x * t ^ 2)
          S MeasureTheory.volume :=
        h12.add (hint_c₂.mul_const (t ^ 2))
      dsimp only [g]
      rw [MeasureTheory.integral_add h123 (hint_c₃.mul_const (t ^ 3)),
        MeasureTheory.integral_add h12 (hint_c₂.mul_const (t ^ 2)),
        MeasureTheory.integral_add hint1 (hint_c₁.mul_const t),
        MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const,
        MeasureTheory.integral_mul_const, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
      rfl
    rw [hint_expand] at hreal
    have hvol_ne : (MeasureTheory.volume S).toReal ≠ 0 := hvolS_pos.ne'
    field_simp [hvol_ne]
    linarith
  exact poly_sqrt_contradiction hε_pos hvol_eq

private lemma refute_main : ¬ (type_of% @OMA.S_mo_114619.main) := by
  intro hmain
  obtain ⟨ιIdx, _, b, i₀, hu⟩ := hmain F RSub
  obtain ⟨bP⟩ := basis_P_of_unit_basis b hu
  obtain ⟨q₀, q₁, q₂, hq⟩ := exists_poly_tangent_field_of_basis_P bP
  exact no_poly_tangent_field q₀ q₁ q₂ hq

end Mo114619Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_114619.main) :=
  Mo114619Disproof.refute_main
