import OMAStatements.S_mo_140537

/-!
# Proof of mo-140537

We construct a skew dual-number ring `A = SkewDual K σ` over `K = RatFunc ℚ`, where
`σ : K ≃+* K` is the field automorphism sending `X ↦ 2 * X` (`σ⁻¹ : X ↦ (1 / 2) * X`), with
multiplication `(a, b) * (c, d) = (a * c, a * d + b * σ c)`.

1. Both `A` and `Aᵐᵒᵖ` have exactly three left ideals `⊥ < J < ⊤` where `J = {0} × K`, so both
   are Artinian and have finite length `2`.
2. By Baer's criterion checked on the three ideals `{⊥, J, ⊤}`, both `A` and `Aᵐᵒᵖ` are
   self-injective (`Module.Injective A A` and `Module.Injective Aᵐᵒᵖ Aᵐᵒᵖ`).
3. Every simple left `A`-module (resp. `Aᵐᵒᵖ`-module) is isomorphic to `A ⧸ J ≃ₗ J` (resp.
   `Aᵐᵒᵖ ⧸ Jop ≃ₗ Jop`), which embeds essentially into `A` (resp. `Aᵐᵒᵖ`). Thus all simple
   left and right `A`-modules have finite-length injective hulls.
4. Any element of `Subring.center A` must commute with `(X, 0)` and `(0, 1)`, forcing it to lie
   in `{ (algebraMap ℚ K q, 0) | q : ℚ }`, whereas `K = RatFunc ℚ` is infinite-dimensional
   over `ℚ`. Hence `¬ Module.Finite (Subring.center A) A`.
-/

namespace OMA.Mo140537

section RatFuncAut

open scoped Polynomial

private noncomputable def scalePoly (c : ℚ) : ℚ[X] →+* ℚ[X] :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C c * Polynomial.X)

private lemma scalePoly_apply (c : ℚ) (p : ℚ[X]) :
    scalePoly c p = p.comp (Polynomial.C c * Polynomial.X) :=
  rfl

private lemma scalePoly_comp_inv (c : ℚ) (hc : c ≠ 0) :
    (scalePoly c).comp (scalePoly c⁻¹) = RingHom.id ℚ[X] := by
  apply Polynomial.ringHom_ext'
  · ext q; simp [scalePoly]
  · simp [scalePoly, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc]

private lemma scalePoly_injective (c : ℚ) (hc : c ≠ 0) :
    Function.Injective (scalePoly c) := by
  intro p q hpq
  have h := congr_arg (scalePoly c⁻¹) hpq
  have hinv : (scalePoly c⁻¹).comp (scalePoly c) = RingHom.id ℚ[X] := by
    simpa [inv_inv] using scalePoly_comp_inv c⁻¹ (inv_ne_zero hc)
  exact (DFunLike.congr_fun hinv p).symm.trans (h.trans (DFunLike.congr_fun hinv q))

private noncomputable def scaleRat (c : ℚ) (hc : c ≠ 0) : RatFunc ℚ →+* RatFunc ℚ :=
  RatFunc.liftRingHom ((algebraMap ℚ[X] (RatFunc ℚ)).comp (scalePoly c))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      ((@RatFunc.algebraMap_injective ℚ _).comp (scalePoly_injective c hc)))

private lemma scaleRat_apply_div (c : ℚ) (hc : c ≠ 0) (p q : ℚ[X]) :
    scaleRat c hc (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) =
      algebraMap ℚ[X] (RatFunc ℚ) (scalePoly c p) /
        algebraMap ℚ[X] (RatFunc ℚ) (scalePoly c q) := by
  rw [scaleRat, RatFunc.liftRingHom_apply_div]
  rfl

private noncomputable def scaleRatEquiv (c : ℚ) (hc : c ≠ 0) : RatFunc ℚ ≃+* RatFunc ℚ where
  toFun := scaleRat c hc
  invFun := scaleRat c⁻¹ (inv_ne_zero hc)
  left_inv x := by
    rw [← RatFunc.num_div_denom x, scaleRat_apply_div, scaleRat_apply_div]
    have hl : (scalePoly c⁻¹).comp (scalePoly c) = RingHom.id ℚ[X] := by
      simpa [inv_inv] using scalePoly_comp_inv c⁻¹ (inv_ne_zero hc)
    rw [← RingHom.comp_apply (scalePoly c⁻¹), hl, RingHom.id_apply]
    rw [← RingHom.comp_apply (scalePoly c⁻¹), hl, RingHom.id_apply]
  right_inv x := by
    rw [← RatFunc.num_div_denom x, scaleRat_apply_div, scaleRat_apply_div]
    have hr : (scalePoly c).comp (scalePoly c⁻¹) = RingHom.id ℚ[X] := scalePoly_comp_inv c hc
    rw [← RingHom.comp_apply (scalePoly c), hr, RingHom.id_apply]
    rw [← RingHom.comp_apply (scalePoly c), hr, RingHom.id_apply]
  map_mul' := (scaleRat c hc).map_mul
  map_add' := (scaleRat c hc).map_add

private lemma scaleRatEquiv_X (c : ℚ) (hc : c ≠ 0) :
    scaleRatEquiv c hc RatFunc.X = RatFunc.C c * RatFunc.X := by
  change scaleRat c hc RatFunc.X = RatFunc.C c * RatFunc.X
  rw [← RatFunc.algebraMap_X, scaleRat, RatFunc.liftRingHom_algebraMap]
  simp [scalePoly, RatFunc.algebraMap_C, RatFunc.algebraMap_X]

private lemma poly_eq_monomial_of_dvd_scalePoly2 {p : ℚ[X]} (hp0 : p ≠ 0)
    (hdvd : p ∣ scalePoly 2 p) :
    p = Polynomial.C (p.coeff p.natDegree) * Polynomial.X ^ p.natDegree := by
  obtain ⟨r, hr⟩ := hdvd
  have hsp0 : scalePoly 2 p ≠ 0 := fun h => hp0 (scalePoly_injective 2 two_ne_zero (by simpa using h))
  have hr0 : r ≠ 0 := fun h => hsp0 (by simp [hr, h])
  have hnat : (scalePoly 2 p).natDegree = p.natDegree := by
    rw [scalePoly_apply, Polynomial.natDegree_comp_eq_of_mul_ne_zero]
    · simp
    · simp [hp0]
  have hdeg_sum : (scalePoly 2 p).natDegree = p.natDegree + r.natDegree := by
    rw [hr, Polynomial.natDegree_mul hp0 hr0]
  have hrdeg : r.natDegree = 0 := by omega
  obtain ⟨k, hk⟩ := Polynomial.natDegree_eq_zero.mp hrdeg
  rw [← hk] at hr
  have hk_val : k = 2 ^ p.natDegree := by
    have hcoeff := congr_arg (fun f : ℚ[X] => f.coeff p.natDegree) hr
    rw [scalePoly_apply, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_mul_C] at hcoeff
    have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    exact (mul_left_cancel₀ hlc hcoeff).symm
  rw [hk_val] at hr
  ext i
  by_cases hi : i = p.natDegree
  · subst hi; simp
  · have hci := congr_arg (fun f : ℚ[X] => f.coeff i) hr
    rw [scalePoly_apply, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_mul_C] at hci
    have hpow : (2 : ℚ) ^ i ≠ (2 : ℚ) ^ p.natDegree := fun heq => by
      have hlt : ∀ a b : ℕ, a < b → (2 : ℚ) ^ a < (2 : ℚ) ^ b := fun a b hab =>
        pow_lt_pow_right₀ (by norm_num) hab
      rcases lt_trichotomy i p.natDegree with h1 | h1 | h1
      · exact (hlt i p.natDegree h1).ne heq
      · exact hi h1
      · exact (hlt p.natDegree i h1).ne' heq
    have hpci : p.coeff i = 0 := by
      by_contra hne
      exact hpow (mul_left_cancel₀ hne (by linarith [hci]))
    simp [hpci, hi]

private lemma fixed_by_scaleRat2 {a : RatFunc ℚ} (ha : scaleRatEquiv 2 two_ne_zero a = a) :
    ∃ q : ℚ, a = algebraMap ℚ (RatFunc ℚ) q := by
  by_cases ha0 : a = 0
  · exact ⟨0, by simp [ha0]⟩
  set p := a.num
  set q := a.denom
  have hp0 : p ≠ 0 := RatFunc.num_ne_zero ha0
  have hq0 : q ≠ 0 := RatFunc.denom_ne_zero a
  have hcop : IsCoprime p q := RatFunc.isCoprime_num_denom a
  have hdiv : algebraMap ℚ[X] (RatFunc ℚ) (scalePoly 2 p) /
      algebraMap ℚ[X] (RatFunc ℚ) (scalePoly 2 q) =
      algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q := by
    calc
      algebraMap ℚ[X] (RatFunc ℚ) (scalePoly 2 p) /
          algebraMap ℚ[X] (RatFunc ℚ) (scalePoly 2 q)
        = scaleRat 2 two_ne_zero
            (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) :=
          (scaleRat_apply_div 2 two_ne_zero p q).symm
      _ = scaleRatEquiv 2 two_ne_zero a := by rw [RatFunc.num_div_denom]; rfl
      _ = a := ha
      _ = algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q :=
        (RatFunc.num_div_denom a).symm
  have hsq0 : scalePoly 2 q ≠ 0 := fun h => hq0 (scalePoly_injective 2 two_ne_zero (by simpa using h))
  have hmul : scalePoly 2 p * q = p * scalePoly 2 q := by
    apply RatFunc.algebraMap_injective
    simp only [map_mul]
    rw [div_eq_div_iff] at hdiv
    · exact hdiv
    · exact RatFunc.algebraMap_ne_zero hsq0
    · exact RatFunc.algebraMap_ne_zero hq0
  have hp_dvd : p ∣ scalePoly 2 p :=
    hcop.dvd_of_dvd_mul_right ⟨scalePoly 2 q, hmul⟩
  have hq_dvd : q ∣ scalePoly 2 q :=
    hcop.symm.dvd_of_dvd_mul_right ⟨scalePoly 2 p, by rw [mul_comm, ← hmul, mul_comm]⟩
  have hp_eq := poly_eq_monomial_of_dvd_scalePoly2 hp0 hp_dvd
  have hq_eq := poly_eq_monomial_of_dvd_scalePoly2 hq0 hq_dvd
  set n := p.natDegree
  set m := q.natDegree
  set cp := p.coeff n
  set cq := q.coeff m
  have hcp0 : cp ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hcq0 : cq ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  have hdeg_eq : n = m := by
    have hcoeff := congr_arg (fun f : ℚ[X] => f.coeff (n + m)) hmul
    have hscale_mon : ∀ (c : ℚ) (k : ℕ),
        scalePoly 2 (Polynomial.C c * Polynomial.X ^ k) =
          Polynomial.C (c * 2 ^ k) * Polynomial.X ^ k := fun c k => by
      rw [map_mul, map_pow]
      have hC : scalePoly 2 (Polynomial.C c) = Polynomial.C c := by simp [scalePoly]
      have hX : scalePoly 2 Polynomial.X = Polynomial.C 2 * Polynomial.X := by simp [scalePoly]
      rw [hC, hX, mul_pow, ← Polynomial.C_pow]
      simp only [map_mul]
      ring
    have hsp : scalePoly 2 p = Polynomial.C (cp * 2 ^ n) * Polynomial.X ^ n := by
      rw [hp_eq]; exact hscale_mon cp n
    have hsq : scalePoly 2 q = Polynomial.C (cq * 2 ^ m) * Polynomial.X ^ m := by
      rw [hq_eq]; exact hscale_mon cq m
    conv_lhs at hcoeff => rw [hsp, hq_eq]
    conv_rhs at hcoeff => rw [hp_eq, hsq]
    have hmul_mon : ∀ (a b : ℚ) (i j : ℕ),
        (Polynomial.C a * Polynomial.X ^ i) * (Polynomial.C b * Polynomial.X ^ j) =
          Polynomial.C (a * b) * Polynomial.X ^ (i + j) := fun a b i j => by
      rw [Polynomial.C_mul, pow_add]; ring
    have h1 : (Polynomial.C (cp * 2 ^ n) * Polynomial.X ^ n *
        (Polynomial.C cq * Polynomial.X ^ m)).coeff (n + m) = cp * 2 ^ n * cq := by
      rw [hmul_mon, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    have h2 : (Polynomial.C cp * Polynomial.X ^ n *
        (Polynomial.C (cq * 2 ^ m) * Polynomial.X ^ m)).coeff (n + m) = cp * (cq * 2 ^ m) := by
      rw [hmul_mon, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    rw [h1, h2] at hcoeff
    have hpow : (2 : ℚ) ^ n = (2 : ℚ) ^ m := by
      have hcpq : cp * cq ≠ 0 := mul_ne_zero hcp0 hcq0
      exact mul_left_cancel₀ hcpq (by linear_combination hcoeff)
    by_contra hne
    have hlt : ∀ a b : ℕ, a < b → (2 : ℚ) ^ a < (2 : ℚ) ^ b := fun a b hab =>
      pow_lt_pow_right₀ (by norm_num) hab
    rcases lt_trichotomy n m with h | h | h
    · exact (hlt n m h).ne hpow
    · exact hne h
    · exact (hlt m n h).ne' hpow
  refine ⟨cp / cq, ?_⟩
  rw [← RatFunc.num_div_denom a]
  change algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q =
    algebraMap ℚ (RatFunc ℚ) (cp / cq)
  rw [hp_eq, hq_eq, hdeg_eq]
  simp only [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hXm : (RatFunc.X : RatFunc ℚ) ^ m ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  rw [mul_div_mul_right _ _ hXm, ← map_div₀]
  exact RingHom.congr_fun (Subsingleton.elim (RatFunc.C : ℚ →+* RatFunc ℚ) (algebraMap ℚ (RatFunc ℚ))) _

end RatFuncAut

section SkewDualRing

/-- Skew dual numbers `K × K` with multiplication `(a, b) * (c, d) = (a * c, a * d + b * σ c)`. -/
structure SkewDual (K : Type) [Field K] (σ : K ≃+* K) where
  fst : K
  snd : K

namespace SkewDual

variable {K : Type} [Field K] {σ : K ≃+* K}

private lemma ext {x y : SkewDual K σ} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; subst h1; subst h2; rfl

instance : Ring (SkewDual K σ) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  mul x y := ⟨x.fst * y.fst, x.fst * y.snd + x.snd * σ y.fst⟩
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  npow := @npowRec _ ⟨⟨1, 0⟩⟩ ⟨fun x y => ⟨x.fst * y.fst, x.fst * y.snd + x.snd * σ y.fst⟩⟩
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  add_assoc a b c := by apply SkewDual.ext <;> exact add_assoc _ _ _
  zero_add a := by apply SkewDual.ext <;> exact zero_add _
  add_zero a := by apply SkewDual.ext <;> exact add_zero _
  nsmul_zero a := by apply SkewDual.ext <;> exact zero_nsmul _
  nsmul_succ n a := by apply SkewDual.ext <;> exact succ_nsmul _ _
  zsmul_zero' a := by apply SkewDual.ext <;> exact zero_zsmul _
  zsmul_succ' n a := by
    apply SkewDual.ext
    · exact show Int.ofNat n.succ • a.fst = Int.ofNat n • a.fst + a.fst by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul]
    · exact show Int.ofNat n.succ • a.snd = Int.ofNat n • a.snd + a.snd by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n a := by
    apply SkewDual.ext
    · exact show Int.negSucc n • a.fst = -((↑n.succ : ℤ) • a.fst) by
        rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ, add_zsmul, one_zsmul]
    · exact show Int.negSucc n • a.snd = -((↑n.succ : ℤ) • a.snd) by
        rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ, add_zsmul, one_zsmul]
  neg_add_cancel a := by apply SkewDual.ext <;> exact neg_add_cancel _
  add_comm a b := by apply SkewDual.ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by apply SkewDual.ext <;> exact sub_eq_add_neg _ _
  mul_assoc a b c := by
    apply SkewDual.ext
    · exact mul_assoc _ _ _
    · change (a.fst * b.fst) * c.snd + (a.fst * b.snd + a.snd * σ b.fst) * σ c.fst =
        a.fst * (b.fst * c.snd + b.snd * σ c.fst) + a.snd * σ (b.fst * c.fst)
      rw [map_mul]; ring
  one_mul a := by
    apply SkewDual.ext
    · exact one_mul _
    · change 1 * a.snd + 0 * σ a.fst = a.snd; ring
  mul_one a := by
    apply SkewDual.ext
    · exact mul_one _
    · change a.fst * 0 + a.snd * σ 1 = a.snd; rw [map_one]; ring
  zero_mul a := by
    apply SkewDual.ext
    · exact zero_mul _
    · change 0 * a.snd + 0 * σ a.fst = 0; ring
  mul_zero a := by
    apply SkewDual.ext
    · exact mul_zero _
    · change a.fst * 0 + a.snd * σ 0 = 0; rw [map_zero]; ring
  left_distrib a b c := by
    apply SkewDual.ext
    · exact left_distrib _ _ _
    · change a.fst * (b.snd + c.snd) + a.snd * σ (b.fst + c.fst) =
        (a.fst * b.snd + a.snd * σ b.fst) + (a.fst * c.snd + a.snd * σ c.fst)
      rw [map_add]; ring
  right_distrib a b c := by
    apply SkewDual.ext
    · exact right_distrib _ _ _
    · change (a.fst + b.fst) * c.snd + (a.snd + b.snd) * σ c.fst =
        (a.fst * c.snd + a.snd * σ c.fst) + (b.fst * c.snd + b.snd * σ c.fst)
      ring
  natCast_zero := by
    apply SkewDual.ext
    · exact Nat.cast_zero
    · rfl
  natCast_succ n := by
    apply SkewDual.ext
    · exact Nat.cast_succ n
    · exact (add_zero (0 : K)).symm
  intCast_ofNat n := by
    apply SkewDual.ext
    · exact Int.cast_natCast n
    · rfl
  intCast_negSucc n := by
    apply SkewDual.ext
    · exact Int.cast_negSucc n
    · exact neg_zero.symm

@[simp] lemma zero_fst : (0 : SkewDual K σ).fst = 0 := rfl
@[simp] lemma zero_snd : (0 : SkewDual K σ).snd = 0 := rfl
@[simp] lemma one_fst : (1 : SkewDual K σ).fst = 1 := rfl
@[simp] lemma one_snd : (1 : SkewDual K σ).snd = 0 := rfl
@[simp] lemma add_fst (x y : SkewDual K σ) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma add_snd (x y : SkewDual K σ) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma neg_fst (x : SkewDual K σ) : (-x).fst = -x.fst := rfl
@[simp] lemma neg_snd (x : SkewDual K σ) : (-x).snd = -x.snd := rfl
@[simp] lemma sub_fst (x y : SkewDual K σ) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma sub_snd (x y : SkewDual K σ) : (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma mul_fst (x y : SkewDual K σ) : (x * y).fst = x.fst * y.fst := rfl
@[simp] lemma mul_snd (x y : SkewDual K σ) :
    (x * y).snd = x.fst * y.snd + x.snd * σ y.fst := rfl

/-- The unique nonzero proper two-sided ideal `{x | x.fst = 0}` of `SkewDual K σ`. -/
def radIdeal (K : Type) [Field K] (σ : K ≃+* K) : Ideal (SkewDual K σ) where
  carrier := {x | x.fst = 0}
  add_mem' ha hb := by simp_all
  zero_mem' := rfl
  smul_mem' r x hx := by simp_all [smul_eq_mul]

/-- The same underlying ideal viewed as a left ideal of `(SkewDual K σ)ᵐᵒᵖ`. -/
def radIdealOp (K : Type) [Field K] (σ : K ≃+* K) : Ideal (SkewDual K σ)ᵐᵒᵖ where
  carrier := {x | x.unop.fst = 0}
  add_mem' ha hb := by simp_all
  zero_mem' := rfl
  smul_mem' r x hx := by simp_all [smul_eq_mul]

private lemma radIdeal_ne_bot : radIdeal K σ ≠ ⊥ := by
  intro h
  have hmem : (⟨0, 1⟩ : SkewDual K σ) ∈ radIdeal K σ := rfl
  rw [h, Submodule.mem_bot] at hmem
  exact one_ne_zero (congr_arg snd hmem)

private lemma radIdeal_ne_top : radIdeal K σ ≠ ⊤ := by
  intro h
  have hmem : (1 : SkewDual K σ) ∈ radIdeal K σ := by rw [h]; trivial
  exact one_ne_zero hmem

private lemma radIdealOp_ne_bot : radIdealOp K σ ≠ ⊥ := by
  intro h
  have hmem : MulOpposite.op (⟨0, 1⟩ : SkewDual K σ) ∈ radIdealOp K σ := rfl
  rw [h, Submodule.mem_bot] at hmem
  exact one_ne_zero (congr_arg (fun x : (SkewDual K σ)ᵐᵒᵖ => x.unop.snd) hmem)

private lemma radIdealOp_ne_top : radIdealOp K σ ≠ ⊤ := by
  intro h
  have hmem : (1 : (SkewDual K σ)ᵐᵒᵖ) ∈ radIdealOp K σ := by rw [h]; trivial
  exact one_ne_zero hmem

private lemma isUnit_of_fst_ne_zero {x : SkewDual K σ} (hx : x.fst ≠ 0) : IsUnit x := by
  refine ⟨⟨x, ⟨x.fst⁻¹, -(x.fst⁻¹ * x.snd * σ x.fst⁻¹)⟩, ?_, ?_⟩, rfl⟩
  · apply SkewDual.ext <;> simp [hx, mul_assoc]
  · apply SkewDual.ext <;> simp [hx, mul_assoc]

private lemma ideal_trichotomy (I : Ideal (SkewDual K σ)) :
    I = ⊥ ∨ I = radIdeal K σ ∨ I = ⊤ := by
  by_cases h1 : ∃ x ∈ I, x.fst ≠ 0
  · right; right
    obtain ⟨x, hxI, hxf⟩ := h1
    exact Ideal.eq_top_of_isUnit_mem I hxI (isUnit_of_fst_ne_zero hxf)
  · push Not at h1
    by_cases h2 : ∃ x ∈ I, x.snd ≠ 0
    · right; left
      obtain ⟨x, hxI, hxs⟩ := h2
      have hxf : x.fst = 0 := h1 x hxI
      apply le_antisymm
      · exact h1
      · intro y hy
        have hyf : y.fst = 0 := hy
        have hsmul : (⟨y.snd * x.snd⁻¹, 0⟩ : SkewDual K σ) • x = y := by
          rw [smul_eq_mul]
          apply SkewDual.ext
          · simp only [mul_fst, hxf, hyf, mul_zero]
          · simp only [mul_snd, hxf, map_zero, mul_zero, add_zero, inv_mul_cancel_right₀ hxs]
        rw [← hsmul]
        exact I.smul_mem _ hxI
    · left
      push Not at h2
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      apply SkewDual.ext
      · exact h1 x hx
      · exact h2 x hx

private lemma idealOp_trichotomy (I : Ideal (SkewDual K σ)ᵐᵒᵖ) :
    I = ⊥ ∨ I = radIdealOp K σ ∨ I = ⊤ := by
  by_cases h1 : ∃ x ∈ I, x.unop.fst ≠ 0
  · right; right
    obtain ⟨x, hxI, hxf⟩ := h1
    exact Ideal.eq_top_of_isUnit_mem I hxI (isUnit_of_fst_ne_zero hxf).op
  · push Not at h1
    by_cases h2 : ∃ x ∈ I, x.unop.snd ≠ 0
    · right; left
      obtain ⟨x, hxI, hxs⟩ := h2
      have hxf : x.unop.fst = 0 := h1 x hxI
      apply le_antisymm
      · exact h1
      · intro y hy
        have hyf : y.unop.fst = 0 := hy
        have hsmul : MulOpposite.op (⟨σ.symm (x.unop.snd⁻¹ * y.unop.snd), 0⟩ : SkewDual K σ) •
            x = y := by
          rw [smul_eq_mul]
          apply MulOpposite.unop_injective
          apply SkewDual.ext
          · simp only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_fst, hxf, hyf, zero_mul]
          · simp only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_snd, hxf, zero_mul, zero_add,
              RingEquiv.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀ hxs, one_mul]
        rw [← hsmul]
        exact I.smul_mem _ hxI
    · left
      push Not at h2
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      apply MulOpposite.unop_injective
      apply SkewDual.ext
      · exact h1 x hx
      · exact h2 x hx

private lemma finite_ideal_of_trichotomy {R : Type} [Ring R] (J : Ideal R)
    (hI : ∀ I : Ideal R, I = ⊥ ∨ I = J ∨ I = ⊤) : Finite (Ideal R) := by
  have hfin : (Set.univ : Set (Ideal R)).Finite :=
    ((Set.finite_singleton (⊤ : Ideal R)).insert J |>.insert ⊥).subset
      fun I _ => by simpa [or_assoc] using hI I
  have : Finite (Set.univ : Set (Ideal R)) := hfin.to_subtype
  exact Finite.of_equiv (Set.univ : Set (Ideal R)) (Equiv.Set.univ (Ideal R))

private lemma isArtinianRing_of_finite_ideal {R : Type} [Ring R] (hf : Finite (Ideal R)) :
    IsArtinianRing R := by
  rw [IsArtinianRing, isArtinian_iff]
  exact @Finite.wellFounded_of_trans_of_irrefl (Ideal R) hf (· < ·) _ _

private lemma isFiniteLength_of_finite_ideal {R : Type} [Ring R] (hf : Finite (Ideal R)) :
    IsFiniteLength R R := by
  rw [isFiniteLength_iff_isNoetherian_isArtinian, isNoetherian_iff, isArtinian_iff]
  exact ⟨@Finite.wellFounded_of_trans_of_irrefl (Ideal R) hf (· > ·) _ _,
    @Finite.wellFounded_of_trans_of_irrefl (Ideal R) hf (· < ·) _ _⟩

private lemma injective_self : Module.Injective (SkewDual K σ) (SkewDual K σ) := by
  apply Module.Baer.injective
  intro I f
  rcases ideal_trichotomy I with rfl | rfl | rfl
  · refine ⟨0, fun x hx => ?_⟩
    rw [Submodule.mem_bot] at hx
    subst hx
    exact (map_zero f).symm
  · set w : SkewDual K σ := f ⟨⟨0, 1⟩, rfl⟩
    have hw0 : (⟨0, 1⟩ : SkewDual K σ) • w = 0 := by
      have hmul : (⟨0, 1⟩ : SkewDual K σ) • (⟨⟨0, 1⟩, rfl⟩ : radIdeal K σ) = 0 := by
        apply Subtype.ext; apply SkewDual.ext <;> simp [smul_eq_mul]
      rw [← LinearMap.map_smul, hmul, map_zero]
    have hwf : w.fst = 0 := by
      have h := congr_arg snd hw0
      simp [smul_eq_mul] at h
      exact h
    refine ⟨{
      toFun := fun x => x * ⟨σ.symm w.snd, 0⟩
      map_add' := fun x y => add_mul _ _ _
      map_smul' := fun r x => by simp [smul_eq_mul, mul_assoc] }, fun x hx => ?_⟩
    have hxf : x.fst = 0 := hx
    have hx_eq : (⟨x, hx⟩ : radIdeal K σ) =
        (⟨x.snd, 0⟩ : SkewDual K σ) • (⟨⟨0, 1⟩, rfl⟩ : radIdeal K σ) := by
      apply Subtype.ext; apply SkewDual.ext <;> simp [smul_eq_mul, hxf]
    have hw_def : f ⟨⟨0, 1⟩, rfl⟩ = w := rfl
    rw [hx_eq, LinearMap.map_smul, hw_def, smul_eq_mul]
    apply SkewDual.ext
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_fst, hxf, zero_mul, hwf, mul_zero]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_snd, hxf, zero_mul,
        RingEquiv.apply_symm_apply, zero_add, add_zero, mul_zero]
  · refine ⟨{
      toFun := fun x => f ⟨x, trivial⟩
      map_add' := fun x y => map_add f ⟨x, trivial⟩ ⟨y, trivial⟩
      map_smul' := fun r x => map_smul f r ⟨x, trivial⟩ }, fun _ _ => rfl⟩

private lemma injective_self_op :
    Module.Injective (SkewDual K σ)ᵐᵒᵖ (SkewDual K σ)ᵐᵒᵖ := by
  apply Module.Baer.injective
  intro I f
  rcases idealOp_trichotomy I with rfl | rfl | rfl
  · refine ⟨0, fun x hx => ?_⟩
    rw [Submodule.mem_bot] at hx
    subst hx
    exact (map_zero f).symm
  · set w : (SkewDual K σ)ᵐᵒᵖ := f ⟨MulOpposite.op ⟨0, 1⟩, rfl⟩
    have hw0 : MulOpposite.op (⟨0, 1⟩ : SkewDual K σ) • w = 0 := by
      have hmul : MulOpposite.op (⟨0, 1⟩ : SkewDual K σ) •
          (⟨MulOpposite.op ⟨0, 1⟩, rfl⟩ : radIdealOp K σ) = 0 := by
        apply Subtype.ext; apply MulOpposite.unop_injective; apply SkewDual.ext <;> simp [smul_eq_mul]
      rw [← LinearMap.map_smul, hmul, map_zero]
    have hwf : w.unop.fst = 0 := by
      have h := congr_arg (fun z : (SkewDual K σ)ᵐᵒᵖ => z.unop.snd) hw0
      simp [smul_eq_mul] at h
      exact h
    refine ⟨{
      toFun := fun x => MulOpposite.op (⟨w.unop.snd, 0⟩ * x.unop)
      map_add' := fun x y => by apply MulOpposite.unop_injective; apply SkewDual.ext <;> simp [mul_add]
      map_smul' := fun r x => by
        apply MulOpposite.unop_injective; apply SkewDual.ext <;> simp [smul_eq_mul, mul_assoc] },
      fun x hx => ?_⟩
    have hxf : x.unop.fst = 0 := hx
    have hx_eq : (⟨x, hx⟩ : radIdealOp K σ) =
        MulOpposite.op (⟨σ.symm x.unop.snd, 0⟩ : SkewDual K σ) •
          (⟨MulOpposite.op ⟨0, 1⟩, rfl⟩ : radIdealOp K σ) := by
      apply Subtype.ext; apply MulOpposite.unop_injective; apply SkewDual.ext <;>
        simp [smul_eq_mul, hxf]
    have hw_def : f ⟨MulOpposite.op ⟨0, 1⟩, rfl⟩ = w := rfl
    rw [hx_eq, LinearMap.map_smul, hw_def, smul_eq_mul]
    apply MulOpposite.unop_injective
    apply SkewDual.ext
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, MulOpposite.unop_op, MulOpposite.unop_mul,
        mul_fst, hxf, hwf, zero_mul, mul_zero]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, MulOpposite.unop_op, MulOpposite.unop_mul,
        mul_snd, hxf, hwf, mul_zero, map_zero, zero_add, add_zero,
        RingEquiv.apply_symm_apply]
  · refine ⟨{
      toFun := fun x => f ⟨x, trivial⟩
      map_add' := fun x y => map_add f ⟨x, trivial⟩ ⟨y, trivial⟩
      map_smul' := fun r x => map_smul f r ⟨x, trivial⟩ }, fun _ _ => rfl⟩

private noncomputable def quotRadEquiv :
    (SkewDual K σ ⧸ radIdeal K σ) ≃ₗ[SkewDual K σ] radIdeal K σ := by
  let ψ : SkewDual K σ →ₗ[SkewDual K σ] radIdeal K σ :=
    { toFun := fun x => ⟨x * ⟨0, 1⟩, by simp [radIdeal]⟩
      map_add' := fun x y => by apply Subtype.ext; apply SkewDual.ext <;> simp [add_mul]
      map_smul' := fun r x => by
        apply Subtype.ext; apply SkewDual.ext <;> simp [smul_eq_mul, mul_assoc] }
  have hsurj : Function.Surjective ψ := fun ⟨y, hy⟩ => by
    have hyf : y.fst = 0 := hy
    refine ⟨⟨y.snd, 0⟩, ?_⟩
    apply Subtype.ext; apply SkewDual.ext <;> simp [ψ, hyf]
  have hker : LinearMap.ker ψ = radIdeal K σ := by
    ext x
    simp only [LinearMap.mem_ker, Subtype.ext_iff]
    constructor
    · intro h
      have h0 := congr_arg snd h
      change x.fst = 0
      simpa [ψ] using h0
    · intro hx
      have hxf : x.fst = 0 := hx
      apply SkewDual.ext <;> simp [ψ, hxf]
  exact (Submodule.quotEquivOfEq (LinearMap.ker ψ) (radIdeal K σ) hker).symm.trans
    (ψ.quotKerEquivOfSurjective hsurj)

private noncomputable def quotRadOpEquiv :
    ((SkewDual K σ)ᵐᵒᵖ ⧸ radIdealOp K σ) ≃ₗ[(SkewDual K σ)ᵐᵒᵖ] radIdealOp K σ := by
  let ψ : (SkewDual K σ)ᵐᵒᵖ →ₗ[(SkewDual K σ)ᵐᵒᵖ] radIdealOp K σ :=
    { toFun := fun x => ⟨MulOpposite.op (⟨0, 1⟩ * x.unop), by simp [radIdealOp]⟩
      map_add' := fun x y => by
        apply Subtype.ext; apply MulOpposite.unop_injective; apply SkewDual.ext <;> simp [mul_add]
      map_smul' := fun r x => by
        apply Subtype.ext; apply MulOpposite.unop_injective; apply SkewDual.ext <;>
          simp [smul_eq_mul, mul_assoc] }
  have hsurj : Function.Surjective ψ := fun ⟨y, hy⟩ => by
    have hyf : y.unop.fst = 0 := hy
    refine ⟨MulOpposite.op ⟨σ.symm y.unop.snd, 0⟩, ?_⟩
    apply Subtype.ext; apply MulOpposite.unop_injective; apply SkewDual.ext <;> simp [ψ, hyf]
  have hker : LinearMap.ker ψ = radIdealOp K σ := by
    ext x
    simp only [LinearMap.mem_ker, Subtype.ext_iff]
    constructor
    · intro h
      have h0 := congr_arg (fun z : (SkewDual K σ)ᵐᵒᵖ => z.unop.snd) h
      simp [ψ] at h0
      exact h0
    · intro hx
      have hxf : x.unop.fst = 0 := hx
      apply MulOpposite.unop_injective
      apply SkewDual.ext <;> simp [ψ, hxf]
  exact (Submodule.quotEquivOfEq (LinearMap.ker ψ) (radIdealOp K σ) hker).symm.trans
    (ψ.quotKerEquivOfSurjective hsurj)

private lemma allSimpleInjectiveHullsFiniteLength_of_three_ideals {R : Type} [Ring R]
    (J : Ideal R) (hJbot : J ≠ ⊥) (hJtop : J ≠ ⊤)
    (hIdeals : ∀ I : Ideal R, I = ⊥ ∨ I = J ∨ I = ⊤)
    (eRJ : (R ⧸ J) ≃ₗ[R] J) (hInj : Module.Injective R R) (hFin : IsFiniteLength R R) :
    OMA.S_mo_140537.AllSimpleInjectiveHullsFiniteLength R := by
  intro S _ _ hS
  have : Nontrivial S := IsSimpleModule.nontrivial R S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  let φ : R →ₗ[R] S := LinearMap.toSpanSingleton R S s
  have hrange_ne : LinearMap.range φ ≠ ⊥ := by
    intro h
    have hs_mem : s ∈ LinearMap.range φ := ⟨1, by simp [φ]⟩
    rw [h, Submodule.mem_bot] at hs_mem
    exact hs hs_mem
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    exact (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range φ)).resolve_left hrange_ne
  have hker_ne_top : LinearMap.ker φ ≠ ⊤ := by
    intro h
    have h1 : (1 : R) ∈ LinearMap.ker φ := by rw [h]; trivial
    exact hs (by simpa [φ] using h1)
  have hker_ne_bot : LinearMap.ker φ ≠ ⊥ := by
    intro h
    have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp h
    let e : R ≃ₗ[R] S := LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
    have hsimple : IsSimpleModule R R :=
      (e.toLinearMap.isSimpleModule_iff_of_bijective e.bijective).mpr hS
    rcases IsSimpleOrder.eq_bot_or_eq_top J with hJ | hJ
    · exact hJbot hJ
    · exact hJtop hJ
  have hker : LinearMap.ker φ = J := by
    rcases hIdeals (LinearMap.ker φ) with h | h | h
    · exact (hker_ne_bot h).elim
    · exact h
    · exact (hker_ne_top h).elim
  let e : S ≃ₗ[R] J :=
    (φ.quotKerEquivOfSurjective hsurj).symm.trans
      ((Submodule.quotEquivOfEq (LinearMap.ker φ) J hker).trans eRJ)
  let ι : S →ₗ[R] R := J.subtype.comp e.toLinearMap
  refine ⟨R, inferInstance, inferInstance, ι, Subtype.val_injective.comp e.injective,
    ?_, hInj, hFin⟩
  intro N hNbot
  have hrange : LinearMap.range ι = J := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  rw [hrange]
  rcases hIdeals N with rfl | rfl | rfl
  · exact (hNbot rfl).elim
  · simpa using hJbot
  · simpa using hJbot

private lemma center_subset_rat {σ : RatFunc ℚ ≃+* RatFunc ℚ}
    (hσX : σ RatFunc.X = RatFunc.C 2 * RatFunc.X)
    (hfix : ∀ a : RatFunc ℚ, σ a = a → ∃ q : ℚ, a = algebraMap ℚ (RatFunc ℚ) q)
    (z : Subring.center (SkewDual (RatFunc ℚ) σ)) :
    ∃ q : ℚ, (z : SkewDual (RatFunc ℚ) σ) = ⟨algebraMap ℚ (RatFunc ℚ) q, 0⟩ := by
  have hzX : (z : SkewDual (RatFunc ℚ) σ) * ⟨RatFunc.X, 0⟩ =
      ⟨RatFunc.X, 0⟩ * (z : SkewDual (RatFunc ℚ) σ) :=
    (Subring.mem_center_iff.mp z.2 ⟨RatFunc.X, 0⟩).symm
  have hsnd_mul : (z : SkewDual (RatFunc ℚ) σ).snd * (RatFunc.C 2 * RatFunc.X) =
      RatFunc.X * (z : SkewDual (RatFunc ℚ) σ).snd := by
    have h := congr_arg snd hzX
    simpa [hσX] using h
  have hsnd_zero : (z : SkewDual (RatFunc ℚ) σ).snd = 0 := by
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have h2 : (RatFunc.C 2 : RatFunc ℚ) - 1 = 1 := by
      have : (2 : ℚ) - 1 = 1 := by norm_num
      rw [← map_one RatFunc.C, ← map_sub, this, map_one]
    have hsub : (z : SkewDual (RatFunc ℚ) σ).snd * RatFunc.X * (RatFunc.C 2 - 1) = 0 := by
      linear_combination hsnd_mul
    rw [h2, mul_one, mul_eq_zero] at hsub
    exact hsub.resolve_right hX
  have hzJ : (z : SkewDual (RatFunc ℚ) σ) * ⟨0, 1⟩ =
      ⟨0, 1⟩ * (z : SkewDual (RatFunc ℚ) σ) :=
    (Subring.mem_center_iff.mp z.2 ⟨0, 1⟩).symm
  have hfst_fix : σ (z : SkewDual (RatFunc ℚ) σ).fst = (z : SkewDual (RatFunc ℚ) σ).fst := by
    have h := congr_arg snd hzJ
    simpa using h.symm
  obtain ⟨q, hq⟩ := hfix (z : SkewDual (RatFunc ℚ) σ).fst hfst_fix
  refine ⟨q, ?_⟩
  apply SkewDual.ext
  · exact hq
  · exact hsnd_zero

open scoped Polynomial in
private lemma not_finite_rat_ratFunc : ¬ Module.Finite ℚ (RatFunc ℚ) := by
  intro hfin
  have : Module.Finite ℚ (RatFunc ℚ) := hfin
  have : IsNoetherian ℚ (RatFunc ℚ) := isNoetherian_of_isNoetherianRing_of_finite ℚ (RatFunc ℚ)
  let f : ℚ[X] →ₗ[ℚ] RatFunc ℚ := Algebra.linearMap ℚ[X] (RatFunc ℚ)
  have hfg : (LinearMap.range f).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs⟩ := hfg
  classical
  have hlift : ∀ x : RatFunc ℚ, ∃ p : ℚ[X], x ∈ LinearMap.range f → f p = x := fun x =>
    by_cases (fun hx : x ∈ LinearMap.range f => let ⟨p, hp⟩ := hx; ⟨p, fun _ => hp⟩)
      (fun hx => ⟨0, fun h => (hx h).elim⟩)
  let t : Finset ℚ[X] := s.image fun x => (hlift x).choose
  set N := t.sup Polynomial.natDegree + 1
  have hspan : ∀ y ∈ Submodule.span ℚ (s : Set (RatFunc ℚ)),
      ∃ p : ℚ[X], p.natDegree < N ∧ f p = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      have hx_mem : x ∈ LinearMap.range f := by rw [← hs]; exact Submodule.subset_span hx
      refine ⟨(hlift x).choose, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_image_of_mem _ hx)),
        (hlift x).choose_spec hx_mem⟩
    | zero => exact ⟨0, by simp [N], map_zero f⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨p₁, hp₁, hfp₁⟩ := hx
      obtain ⟨p₂, hp₂, hfp₂⟩ := hy
      exact ⟨p₁ + p₂, (Polynomial.natDegree_add_le p₁ p₂).trans_lt (max_lt hp₁ hp₂),
        by simp [hfp₁, hfp₂]⟩
    | smul c _ _ hx =>
      obtain ⟨p, hp, hfp⟩ := hx
      exact ⟨c • p, (Polynomial.natDegree_smul_le c p).trans_lt hp, by simp [hfp]⟩
  have hfx : f (Polynomial.X ^ N) ∈ Submodule.span ℚ (s : Set (RatFunc ℚ)) := by
    rw [hs]; exact ⟨Polynomial.X ^ N, rfl⟩
  obtain ⟨p, hp_deg, hfp⟩ := hspan _ hfx
  have heq : p = Polynomial.X ^ N := (@RatFunc.algebraMap_injective ℚ _) hfp
  rw [heq, Polynomial.natDegree_X_pow] at hp_deg
  exact (lt_irrefl N) hp_deg

end SkewDual

end SkewDualRing

end OMA.Mo140537

open OMA.Mo140537 in
theorem OMA.solution : type_of% @OMA.S_mo_140537.main := by
  let σ : RatFunc ℚ ≃+* RatFunc ℚ := scaleRatEquiv 2 two_ne_zero
  let A := SkewDual (RatFunc ℚ) σ
  refine ⟨A, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · exact SkewDual.isArtinianRing_of_finite_ideal
      (SkewDual.finite_ideal_of_trichotomy
        (SkewDual.radIdeal (RatFunc ℚ) σ)
        SkewDual.ideal_trichotomy)
  · exact SkewDual.isArtinianRing_of_finite_ideal
      (SkewDual.finite_ideal_of_trichotomy
        (SkewDual.radIdealOp (RatFunc ℚ) σ)
        SkewDual.idealOp_trichotomy)
  · exact SkewDual.allSimpleInjectiveHullsFiniteLength_of_three_ideals
      (SkewDual.radIdeal (RatFunc ℚ) σ)
      SkewDual.radIdeal_ne_bot
      SkewDual.radIdeal_ne_top
      SkewDual.ideal_trichotomy
      SkewDual.quotRadEquiv
      SkewDual.injective_self
      (SkewDual.isFiniteLength_of_finite_ideal
        (SkewDual.finite_ideal_of_trichotomy
          (SkewDual.radIdeal (RatFunc ℚ) σ)
          SkewDual.ideal_trichotomy))
  · exact SkewDual.allSimpleInjectiveHullsFiniteLength_of_three_ideals
      (SkewDual.radIdealOp (RatFunc ℚ) σ)
      SkewDual.radIdealOp_ne_bot
      SkewDual.radIdealOp_ne_top
      SkewDual.idealOp_trichotomy
      SkewDual.quotRadOpEquiv
      SkewDual.injective_self_op
      (SkewDual.isFiniteLength_of_finite_ideal
        (SkewDual.finite_ideal_of_trichotomy
          (SkewDual.radIdealOp (RatFunc ℚ) σ)
          SkewDual.idealOp_trichotomy))
  · intro hfin
    obtain ⟨s, hs⟩ := hfin.fg_top
    let ιQ : ℚ →+* A :=
      { toFun := fun q => ⟨algebraMap ℚ (RatFunc ℚ) q, 0⟩
        map_one' := by
          apply SkewDual.ext
          · exact map_one (algebraMap ℚ (RatFunc ℚ))
          · rfl
        map_mul' := fun x y => by
          apply SkewDual.ext
          · exact map_mul (algebraMap ℚ (RatFunc ℚ)) x y
          · change 0 = algebraMap ℚ (RatFunc ℚ) x * 0 + 0 * σ (algebraMap ℚ (RatFunc ℚ) y)
            simp
        map_zero' := by
          apply SkewDual.ext
          · exact map_zero (algebraMap ℚ (RatFunc ℚ))
          · rfl
        map_add' := fun x y => by
          apply SkewDual.ext
          · exact map_add (algebraMap ℚ (RatFunc ℚ)) x y
          · change 0 = 0 + 0
            ring }
    let : Module ℚ A :=
      { smul := fun q a => ιQ q * a
        one_smul := fun a => by show ιQ 1 * a = a; simp
        mul_smul := fun x y a => by
          show ιQ (x * y) * a = ιQ x * (ιQ y * a)
          rw [map_mul, mul_assoc]
        smul_zero := fun _ => mul_zero _
        smul_add := fun _ a b => mul_add _ a b
        add_smul := fun x y a => by
          show ιQ (x + y) * a = ιQ x * a + ιQ y * a
          rw [map_add, add_mul]
        zero_smul := fun a => by show ιQ 0 * a = 0; simp }
    have : Module.Finite ℚ A := by
      refine ⟨⟨s, ?_⟩⟩
      rw [eq_top_iff]
      rintro a -
      have ha : a ∈ Submodule.span (Subring.center A) (s : Set A) := by rw [hs]; trivial
      induction ha using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul z x _ hx =>
        obtain ⟨q, hq⟩ := SkewDual.center_subset_rat
          (scaleRatEquiv_X 2 two_ne_zero) (@fixed_by_scaleRat2) z
        change (z : A) * x ∈ Submodule.span ℚ (s : Set A)
        have hmul : (z : A) * x = q • x := by
          change (z : A) * x = ιQ q * x
          rw [hq]; rfl
        rw [hmul]
        exact Submodule.smul_mem _ q hx
    let proj : A →ₗ[ℚ] RatFunc ℚ :=
      { toFun := fun a => a.fst
        map_add' := fun _ _ => rfl
        map_smul' := fun q a => by
          dsimp
          rw [Algebra.smul_def]
          exact show (ιQ q * a).fst = algebraMap ℚ (RatFunc ℚ) q * a.fst by rfl }
    have hsurj : Function.Surjective proj := fun k => ⟨⟨k, 0⟩, rfl⟩
    exact SkewDual.not_finite_rat_ratFunc (Module.Finite.of_surjective proj hsurj)
