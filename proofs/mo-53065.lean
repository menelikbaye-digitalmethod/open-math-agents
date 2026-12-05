import OMAStatements.S_mo_53065
import Mathlib

namespace OMA.S_mo_53065.Proof

private noncomputable def sC : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

private lemma sC_mul_sC : sC * sC = 2 := by
  simp only [sC]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma sC_ne_zero : sC ≠ 0 := by
  intro h
  have := sC_mul_sC
  rw [h, zero_mul] at this
  norm_num at this

private noncomputable def iota : Zsqrtd 2 →+* ℂ :=
  Zsqrtd.lift ⟨sC, by simpa using sC_mul_sC⟩

private lemma iota_apply (z : Zsqrtd 2) : iota z = (z.re : ℂ) + (z.im : ℂ) * sC := by
  change (Zsqrtd.lift ⟨sC, _⟩) z = _
  simp [Zsqrtd.lift]

private lemma iota_sqrtd : iota Zsqrtd.sqrtd = sC := by
  simp [iota_apply, Zsqrtd.sqrtd]

private lemma iota_injective : Function.Injective iota := by
  intro x y hxy
  have hsub : iota (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [iota_apply] at hsub
  have hre : ((x - y).re : ℝ) + ((x - y).im : ℝ) * Real.sqrt 2 = 0 := by
    have := congrArg Complex.re hsub
    simpa [sC] using this
  have him : (x - y).im = 0 := by
    by_contra hne
    have hneR : ((x - y).im : ℝ) ≠ 0 := by exact_mod_cast hne
    let q : ℚ := -((x - y).re : ℚ) / ((x - y).im : ℚ)
    have hsq : (q : ℝ) = Real.sqrt 2 := by
      dsimp only [q]
      push_cast
      field_simp [hneR]
      linarith
    exact irrational_sqrt_two ⟨q, hsq⟩
  have hre0 : (x - y).re = 0 := by
    have : ((x - y).re : ℝ) = 0 := by simpa [him] using hre
    exact_mod_cast this
  have hzero : x - y = 0 := by ext <;> assumption
  exact sub_eq_zero.mp hzero

private def conjZ : Zsqrtd 2 →+* Zsqrtd 2 :=
  Zsqrtd.lift ⟨-Zsqrtd.sqrtd, by
    ext <;> simp [Zsqrtd.sqrtd]⟩

private lemma conjZ_sqrtd : conjZ Zsqrtd.sqrtd = -Zsqrtd.sqrtd := by
  simp [conjZ, Zsqrtd.lift, Zsqrtd.sqrtd]

private def powNegQuarter : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n + 1 =>
    let p := powNegQuarter n
    (-p.2 / 2, -p.1 / 4)

private lemma powNegQuarter_spec (n : ℕ) :
    ((powNegQuarter n).1 : ℂ) + ((powNegQuarter n).2 : ℂ) * sC = (-sC / 4) ^ n := by
  induction n with
  | zero => simp [powNegQuarter]
  | succ n ih =>
    simp only [powNegQuarter, pow_succ, ← ih]
    push_cast
    have hs : sC * sC = 2 := sC_mul_sC
    linear_combination ((powNegQuarter n).2 : ℂ) / 4 * hs

private lemma no_sq_eq_two_mul_sq {p q : Polynomial ℚ}
    (h : p ^ 2 = Polynomial.C 2 * q ^ 2) : p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hq0
    have hp0 : p ≠ 0 := by
      intro hp
      rw [hp] at h
      simp only [zero_pow (by norm_num : 2 ≠ 0)] at h
      have h2 : (Polynomial.C (2 : ℚ)) ≠ 0 := by simp
      rcases mul_eq_zero.mp h.symm with hC | hq2
      · exact h2 hC
      · exact hq0 (eq_zero_of_pow_eq_zero hq2)
    have hlc : (p ^ 2).leadingCoeff = (Polynomial.C 2 * q ^ 2).leadingCoeff :=
      congrArg Polynomial.leadingCoeff h
    rw [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow] at hlc
    have hqlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
    set x : ℚ := p.leadingCoeff / q.leadingCoeff
    have hx2 : (x : ℝ) ^ 2 = 2 := by
      have hxQ : x ^ 2 = 2 := by
        dsimp only [x]
        field_simp [hqlc]
        linarith
      exact_mod_cast hxQ
    have habs : |(x : ℝ)| = Real.sqrt 2 := by
      rw [← Real.sqrt_sq_eq_abs, hx2]
    rcases le_total 0 (x : ℝ) with hxpos | hxneg
    · rw [abs_of_nonneg hxpos] at habs
      exact irrational_sqrt_two ⟨x, habs⟩
    · rw [abs_of_nonpos hxneg] at habs
      exact irrational_sqrt_two ⟨-x, by simpa using habs⟩
  have hp : p = 0 := by
    rw [hq] at h
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] at h
    exact eq_zero_of_pow_eq_zero h
  exact ⟨hp, hq⟩

private lemma eval_zsqrtd_sum_eq_zero {r : ℂ} (hr : Transcendental ℚ r)
    (s : Finset ℕ) (c : ℕ → Zsqrtd 2)
    (hsum : ∑ j ∈ s, iota (c j) * (-sC / 4 * r) ^ j = 0) :
    ∀ j ∈ s, c j = 0 := by
  let a : ℕ → ℚ := fun j =>
    (c j).re * (powNegQuarter j).1 + 2 * (c j).im * (powNegQuarter j).2
  let b : ℕ → ℚ := fun j =>
    (c j).re * (powNegQuarter j).2 + (c j).im * (powNegQuarter j).1
  have hterm : ∀ j, iota (c j) * (-sC / 4) ^ j = (a j : ℂ) + (b j : ℂ) * sC := by
    intro j
    rw [iota_apply, ← powNegQuarter_spec j]
    dsimp only [a, b]
    push_cast
    linear_combination ((c j).im : ℂ) * ((powNegQuarter j).2 : ℂ) * sC_mul_sC
  let p : Polynomial ℚ := ∑ j ∈ s, Polynomial.C (a j) * Polynomial.X ^ j
  let q : Polynomial ℚ := ∑ j ∈ s, Polynomial.C (b j) * Polynomial.X ^ j
  have hlin : Polynomial.aeval r p + Polynomial.aeval r q * sC = 0 := by
    have hp : Polynomial.aeval r p = ∑ j ∈ s, (a j : ℂ) * r ^ j := by
      simp [p, map_sum, Polynomial.aeval_C]
    have hq : Polynomial.aeval r q = ∑ j ∈ s, (b j : ℂ) * r ^ j := by
      simp [q, map_sum, Polynomial.aeval_C]
    rw [hp, hq, Finset.sum_mul, ← Finset.sum_add_distrib]
    have heq : ∑ j ∈ s, ((a j : ℂ) * r ^ j + (b j : ℂ) * r ^ j * sC) =
        ∑ j ∈ s, iota (c j) * (-sC / 4 * r) ^ j := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [mul_pow, ← mul_assoc, hterm j]
      ring
    rw [heq, hsum]
  have haeval0 : Polynomial.aeval r (p ^ 2 - Polynomial.C 2 * q ^ 2) = 0 := by
    simp only [map_sub, map_pow, map_mul, Polynomial.aeval_C, eq_ratCast, Rat.cast_ofNat]
    have hfactor :
        Polynomial.aeval r p ^ 2 - 2 * Polynomial.aeval r q ^ 2 =
          (Polynomial.aeval r p + Polynomial.aeval r q * sC) *
            (Polynomial.aeval r p - Polynomial.aeval r q * sC) := by
      linear_combination (Polynomial.aeval r q ^ 2) * sC_mul_sC
    rw [hfactor, hlin, zero_mul]
  have hpoly0 : p ^ 2 - Polynomial.C 2 * q ^ 2 = 0 := by
    by_contra hne
    exact hr ⟨p ^ 2 - Polynomial.C 2 * q ^ 2, hne, haeval0⟩
  have ⟨hp0, hq0⟩ := no_sq_eq_two_mul_sq (sub_eq_zero.mp hpoly0)
  intro j hj
  have ha0 : a j = 0 := by
    have := congrArg (fun f : Polynomial ℚ => f.coeff j) hp0
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, hj, ↓reduceIte, Polynomial.coeff_zero] at this
    exact this
  have hb0 : b j = 0 := by
    have := congrArg (fun f : Polynomial ℚ => f.coeff j) hq0
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, hj, ↓reduceIte, Polynomial.coeff_zero] at this
    exact this
  have hmul0 : iota (c j) * (-sC / 4) ^ j = 0 := by
    rw [hterm j, ha0, hb0]
    simp
  have hpow_ne : (-sC / 4) ^ j ≠ 0 :=
    pow_ne_zero j (div_ne_zero (neg_ne_zero.mpr sC_ne_zero) (by norm_num))
  have hiota0 : iota (c j) = 0 := (mul_eq_zero.mp hmul0).resolve_right hpow_ne
  exact iota_injective (by simpa using hiota0)

private lemma totalDegree_le_of_mem_Mk {r : ℂ} (hr : Transcendental ℚ r) {k : ℕ}
    {h : MvPolynomial (Fin 2) ℤ} (hh : h ∈ OMA.S_mo_53065.M_k r k) :
    h.totalDegree ≤ 2 * k := by
  let P : MvPolynomial (Fin 2) (Zsqrtd 2) :=
    MvPolynomial.eval₂ (MvPolynomial.C.comp (Int.castRingHom (Zsqrtd 2)))
      ![MvPolynomial.X 0 + MvPolynomial.X 1,
        MvPolynomial.C Zsqrtd.sqrtd * (MvPolynomial.X 0 - MvPolynomial.X 1)] h
  let Q : Polynomial ℂ :=
    MvPolynomial.eval₂ (Polynomial.C.comp iota)
      ![Polynomial.X, Polynomial.C (-sC / 4 * r)] P
  have hQcomp : Q.comp (Polynomial.X + Polynomial.C (sC / 4 * r)) =
      MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℂ))
        ![Polynomial.X, Polynomial.C sC * Polynomial.X + Polynomial.C r] h := by
    let φ : Polynomial ℂ →+* Polynomial ℂ :=
      Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C (sC / 4 * r))
    have hcomp1 :
        (φ.comp (MvPolynomial.eval₂Hom (Polynomial.C.comp iota)
          ![Polynomial.X, Polynomial.C (-sC / 4 * r)])).comp
          (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom (Zsqrtd 2)))
            ![MvPolynomial.X 0 + MvPolynomial.X 1,
              MvPolynomial.C Zsqrtd.sqrtd * (MvPolynomial.X 0 - MvPolynomial.X 1)]) =
        MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℂ))
          ![Polynomial.X, Polynomial.C sC * Polynomial.X + Polynomial.C r] := by
      apply MvPolynomial.ringHom_ext
      · intro n
        simp [φ]
      · intro i
        fin_cases i
        · simp only [Fin.zero_eta, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
            Matrix.cons_val_zero, map_add, Matrix.cons_val_one,
            φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C]
          rw [add_assoc, ← map_add]
          have : sC / 4 * r + -sC / 4 * r = 0 := by ring
          rw [this, map_zero, add_zero]
        · simp only [Fin.mk_one, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
            Matrix.cons_val_one, map_mul, map_sub, MvPolynomial.eval₂Hom_C,
            Matrix.cons_val_zero, iota_sqrtd,
            φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C]
          have hsub : Polynomial.X + Polynomial.C (sC / 4 * r) - Polynomial.C (-sC / 4 * r) =
              Polynomial.X + Polynomial.C (sC / 2 * r) := by
            rw [add_sub_assoc, ← map_sub]
            congr 2
            ring
          have hCsplit : Polynomial.C (sC / 4) * Polynomial.C r = Polynomial.C (sC / 4 * r) :=
            (map_mul Polynomial.C _ _).symm
          have hCsplit2 : Polynomial.C (-sC / 4) * Polynomial.C r = Polynomial.C (-sC / 4 * r) :=
            (map_mul Polynomial.C _ _).symm
          rw [hCsplit, hCsplit2, hsub, mul_add, ← map_mul]
          have hmul : sC * (sC / 2 * r) = r := by
            linear_combination (1 / 2 * r) * sC_mul_sC
          rw [hmul]
    exact congrArg (fun f => f h) hcomp1
  have hQdeg : Q.natDegree ≤ k := by
    have hdeg_comp : (Q.comp (Polynomial.X + Polynomial.C (sC / 4 * r))).natDegree =
        Q.natDegree := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
    rw [← hdeg_comp, hQcomp]
    exact hh
  have hd0_le : ∀ d ∈ P.support, d 0 ≤ k := by
    intro d hd
    by_contra hgt
    have hgt' : k < d 0 := Nat.lt_of_not_ge hgt
    have hcoeff0 : Q.coeff (d 0) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg hgt')
    have hQexp : Q = ∑ e ∈ P.support,
        Polynomial.C (iota (MvPolynomial.coeff e P) * (-sC / 4 * r) ^ (e 1)) *
          Polynomial.X ^ (e 0) := by
      dsimp only [Q]
      rw [MvPolynomial.eval₂_eq']
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RingHom.comp_apply, ← map_pow]
      rw [map_mul]
      ring
    rw [hQexp, Polynomial.finsetSum_coeff] at hcoeff0
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hcoeff0
    rw [← Finset.sum_filter] at hcoeff0
    let S : Finset ℕ := (P.support.filter (fun e => d 0 = e 0)).image (fun e => e 1)
    let c : ℕ → Zsqrtd 2 := fun j =>
      MvPolynomial.coeff (Finsupp.single 0 (d 0) + Finsupp.single 1 j) P
    have hsum_eq : ∑ e ∈ P.support.filter (fun e => d 0 = e 0),
        iota (MvPolynomial.coeff e P) * (-sC / 4 * r) ^ (e 1) =
        ∑ j ∈ S, iota (c j) * (-sC / 4 * r) ^ j := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun e he => ?_)
        have he0 : d 0 = e 0 := (Finset.mem_filter.mp he).2
        have he_eq : Finsupp.single 0 (d 0) + Finsupp.single 1 (e 1) = e := by
          ext i; fin_cases i <;> simp [he0]
        simp [c, he_eq]
      · intro e₁ he₁ e₂ he₂ heq
        have h10 : d 0 = e₁ 0 := (Finset.mem_filter.mp he₁).2
        have h20 : d 0 = e₂ 0 := (Finset.mem_filter.mp he₂).2
        ext i; fin_cases i
        · exact h10.symm.trans h20
        · exact heq
    rw [hsum_eq] at hcoeff0
    have hd1_mem : d 1 ∈ S :=
      Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, rfl⟩, rfl⟩
    have hcd0 : c (d 1) = 0 := eval_zsqrtd_sum_eq_zero hr S c hcoeff0 (d 1) hd1_mem
    have hd_eq : Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) = d := by
      ext i; fin_cases i <;> simp
    rw [show c (d 1) = MvPolynomial.coeff d P by simp [c, hd_eq]] at hcd0
    exact MvPolynomial.mem_support_iff.mp hd hcd0
  have hPsym : MvPolynomial.eval₂ (MvPolynomial.C.comp conjZ)
      ![MvPolynomial.X 1, MvPolynomial.X 0] P = P := by
    let ψ : MvPolynomial (Fin 2) (Zsqrtd 2) →+* MvPolynomial (Fin 2) (Zsqrtd 2) :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp conjZ) ![MvPolynomial.X 1, MvPolynomial.X 0]
    let θ : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) (Zsqrtd 2) :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom (Zsqrtd 2)))
        ![MvPolynomial.X 0 + MvPolynomial.X 1,
          MvPolynomial.C Zsqrtd.sqrtd * (MvPolynomial.X 0 - MvPolynomial.X 1)]
    have hcomp : ψ.comp θ = θ := by
      apply MvPolynomial.ringHom_ext
      · intro n; simp [ψ, θ]
      · intro i; fin_cases i
        · simp [ψ, θ, add_comm]
        · simp [ψ, θ, conjZ_sqrtd]
          ring
    exact congrArg (fun f => f h) hcomp
  have hd1_le : ∀ d ∈ P.support, d 1 ≤ k := by
    intro d hd
    let d' : Fin 2 →₀ ℕ := Finsupp.single 0 (d 1) + Finsupp.single 1 (d 0)
    have hd'_mem : d' ∈ P.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      have hcoeff_sym : MvPolynomial.coeff d P = conjZ (MvPolynomial.coeff d' P) := by
        conv_lhs => rw [← hPsym]
        rw [MvPolynomial.eval₂_eq', MvPolynomial.coeff_sum]
        simp only [RingHom.comp_apply]
        have hterm : ∀ e ∈ P.support,
            MvPolynomial.coeff d (MvPolynomial.C (conjZ (MvPolynomial.coeff e P)) *
              ∏ i : Fin 2, (![MvPolynomial.X 1, MvPolynomial.X 0] i) ^ (e i)) =
            if e = d' then conjZ (MvPolynomial.coeff e P) else 0 := by
          intro e _
          rw [Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          have hmon : MvPolynomial.C (conjZ (MvPolynomial.coeff e P)) *
              ((MvPolynomial.X (1 : Fin 2)) ^ (e 0) * (MvPolynomial.X (0 : Fin 2)) ^ (e 1)) =
              MvPolynomial.monomial (Finsupp.single 0 (e 1) + Finsupp.single 1 (e 0))
                (conjZ (MvPolynomial.coeff e P)) := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index']
            · simp [Finsupp.prod_single_index, mul_comm]
            · intro; simp
            · intro _ _ _; rw [pow_add]
          rw [hmon, MvPolynomial.coeff_monomial]
          have hiff : Finsupp.single 0 (e 1) + Finsupp.single 1 (e 0) = d ↔ e = d' := by
            constructor
            · intro h1
              ext i; fin_cases i
              · have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h1
                simpa [d'] using this
              · have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h1
                simpa [d'] using this
            · rintro rfl
              ext i; fin_cases i <;> simp [d']
          simp [hiff]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs with hmem
        · rfl
        · rw [MvPolynomial.notMem_support_iff.mp hmem, map_zero]
      rw [h0, map_zero] at hcoeff_sym
      exact MvPolynomial.mem_support_iff.mp hd hcoeff_sym
    have := hd0_le d' hd'_mem
    simpa [d'] using this
  let hC : MvPolynomial (Fin 2) ℂ := MvPolynomial.map (Int.castRingHom ℂ) h
  have hhC_eq : hC = MvPolynomial.eval₂ (MvPolynomial.C.comp iota)
      ![MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 + MvPolynomial.C (sC / 4) * MvPolynomial.X 1,
        MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 - MvPolynomial.C (sC / 4) * MvPolynomial.X 1] P := by
    let ψ : MvPolynomial (Fin 2) (Zsqrtd 2) →+* MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp iota)
        ![MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 + MvPolynomial.C (sC / 4) * MvPolynomial.X 1,
          MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 - MvPolynomial.C (sC / 4) * MvPolynomial.X 1]
    let θ : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) (Zsqrtd 2) :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom (Zsqrtd 2)))
        ![MvPolynomial.X 0 + MvPolynomial.X 1,
          MvPolynomial.C Zsqrtd.sqrtd * (MvPolynomial.X 0 - MvPolynomial.X 1)]
    have hcomp : ψ.comp θ = MvPolynomial.map (Int.castRingHom ℂ) := by
      apply MvPolynomial.ringHom_ext
      · intro n; simp [ψ, θ]
      · intro i; fin_cases i
        · simp only [Fin.zero_eta, RingHom.comp_apply, ψ, θ, MvPolynomial.eval₂Hom_X',
            Matrix.cons_val_zero, map_add, Matrix.cons_val_one, MvPolynomial.map_X]
          have hhalf : (MvPolynomial.C (1 / 2 : ℂ) : MvPolynomial (Fin 2) ℂ) +
              MvPolynomial.C (1 / 2 : ℂ) = 1 := by
            rw [← map_add]; norm_num
          linear_combination MvPolynomial.X (0 : Fin 2) * hhalf
        · simp only [Fin.mk_one, RingHom.comp_apply, ψ, θ, MvPolynomial.eval₂Hom_X',
            Matrix.cons_val_one, map_mul, map_sub, MvPolynomial.eval₂Hom_C,
            Matrix.cons_val_zero, iota_sqrtd, MvPolynomial.map_X]
          have htwo : MvPolynomial.C sC *
              (MvPolynomial.C (sC / 4) + MvPolynomial.C (sC / 4)) = (1 : MvPolynomial (Fin 2) ℂ) := by
            rw [← map_add, ← map_mul]
            have : sC * (sC / 4 + sC / 4) = 1 := by
              linear_combination (1 / 2 : ℂ) * sC_mul_sC
            rw [this, map_one]
          linear_combination MvPolynomial.X (1 : Fin 2) * htwo
    exact (congrArg (fun f => f h) hcomp).symm
  have hdeg_lin : ∀ a b : ℂ,
      (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C b * MvPolynomial.X (1 : Fin 2)).totalDegree ≤ 1 := by
    intro a b
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      simp [MvPolynomial.totalDegree_X]
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      simp [MvPolynomial.totalDegree_X]
  have hhC_deg : hC.totalDegree ≤ 2 * k := by
    rw [hhC_eq, MvPolynomial.eval₂_eq']
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_le_iff]
    intro d hd
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp only [RingHom.comp_apply, MvPolynomial.totalDegree_C, zero_add, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have h0 : ((MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (sC / 4) * MvPolynomial.X (1 : Fin 2)) ^ (d 0)).totalDegree ≤ d 0 := by
      refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
      simpa using Nat.mul_le_mul_left (d 0) (hdeg_lin (1 / 2) (sC / 4))
    have h1_lin : (MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X (0 : Fin 2) -
        MvPolynomial.C (sC / 4) * MvPolynomial.X (1 : Fin 2)).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        simp [MvPolynomial.totalDegree_X]
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        simp [MvPolynomial.totalDegree_X]
    have h1 : ((MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X (0 : Fin 2) -
        MvPolynomial.C (sC / 4) * MvPolynomial.X (1 : Fin 2)) ^ (d 1)).totalDegree ≤ d 1 := by
      refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
      simpa using Nat.mul_le_mul_left (d 1) h1_lin
    have hd0 := hd0_le d hd
    have hd1 := hd1_le d hd
    exact le_trans (Nat.add_le_add h0 h1) (by omega)
  have hdeg_le : h.totalDegree ≤ hC.totalDegree := by
    rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
    refine Finset.sup_le (fun d hd => ?_)
    have hdC : d ∈ hC.support := by
      rw [MvPolynomial.mem_support_iff] at hd ⊢
      rw [MvPolynomial.coeff_map]
      simp only [Int.coe_castRingHom]
      intro hzero
      exact hd (Int.cast_eq_zero.mp hzero)
    exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hdC
  exact le_trans hdeg_le hhC_deg

private lemma fg_of_le_span_finset {M : Type*} [AddCommGroup M]
    (H : AddSubgroup M) (T : Finset M)
    (hle : H.toIntSubmodule ≤ Submodule.span ℤ (T : Set M)) : H.FG := by
  rw [← H.toIntSubmodule_toAddSubgroup, ← Submodule.fg_iff_addSubgroup_fg]
  have hnoeth : IsNoetherian ℤ (Submodule.span ℤ (T : Set M)) :=
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (s := (T : Set M)) T.finite_toSet)
  let sub : Submodule ℤ (Submodule.span ℤ (T : Set M)) :=
    H.toIntSubmodule.comap (Submodule.span ℤ (T : Set M)).subtype
  have hsub_fg : sub.FG := hnoeth.noetherian sub
  have hmap_eq : sub.map (Submodule.span ℤ (T : Set M)).subtype = H.toIntSubmodule := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hle]
  rw [← hmap_eq]
  exact hsub_fg.map _

end OMA.S_mo_53065.Proof

theorem OMA.solution : type_of% @OMA.S_mo_53065.main := by
  intro r hr k
  let S : Finset (Fin 2 →₀ ℕ) :=
    ((Finset.range (2 * k + 1)) ×ˢ (Finset.range (2 * k + 1))).image
      (fun p => Finsupp.single 0 p.1 + Finsupp.single 1 p.2)
  let T : Finset (MvPolynomial (Fin 2) ℤ) :=
    S.image (fun d => MvPolynomial.monomial d 1)
  refine OMA.S_mo_53065.Proof.fg_of_le_span_finset (OMA.S_mo_53065.M_k r k) T ?_
  intro h hh
  have hdeg : h.totalDegree ≤ 2 * k := OMA.S_mo_53065.Proof.totalDegree_le_of_mem_Mk hr hh
  rw [h.as_sum]
  refine Submodule.sum_mem _ (fun d hd => ?_)
  have hd_sum : d 0 + d 1 ≤ 2 * k := by
    have h1 : d.sum (fun _ n => n) ≤ h.totalDegree :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ n => n) hd
    have h2 : d.sum (fun _ n => n) = d 0 + d 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    omega
  have hdS : d ∈ S := by
    refine Finset.mem_image.mpr ⟨(d 0, d 1), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    · ext i; fin_cases i <;> simp
  have hmonT : MvPolynomial.monomial d (1 : ℤ) ∈ (T : Set _) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hdS, rfl⟩)
  have hsmul : MvPolynomial.monomial d (MvPolynomial.coeff d h) =
      MvPolynomial.coeff d h • MvPolynomial.monomial d (1 : ℤ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hmonT)
