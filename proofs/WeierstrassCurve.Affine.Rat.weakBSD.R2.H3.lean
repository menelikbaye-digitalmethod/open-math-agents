import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-!
# Vacuousness of the completed L-function hypothesis in `weakBSD.R2`

Because `Complex.Gamma (-n) = 0` for all `n : ℕ`, the total-function completion identity and
weight-2 functional equation force `L (n + 2) = 0` for all `n : ℕ`. On the other hand, bounding
each local Euler factor of `E.LFunction` by `n ^ 5` gives `E.LFunction 1 = 1` and absolute
convergence for `re s > 6`, whence `E.LSeries (n + 2) → 1`, contradiction.
-/

open ArithmeticFunction Complex Filter IsDedekindDomain NumberField Polynomial PowerSeries

namespace OMA_R2_Contra

private lemma card_res (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  exact (Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans
    PadicInt.residueField).toEquiv).trans (by simp)

private lemma inv_poly_bound {a b : ℤ} {M : ℝ} (hM : 1 ≤ M)
    (ha : |(a : ℝ)| ≤ M) (hb : |(b : ℝ)| ≤ M) :
    let p : Polynomial ℤ := 1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2
    ∀ k : ℕ, |((PowerSeries.coeff k (PowerSeries.invOfUnit (p : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤ (2 * M) ^ k := by
  intro p
  set g : PowerSeries ℤ := PowerSeries.invOfUnit (p : PowerSeries ℤ) 1
  have hp : (p : PowerSeries ℤ) = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 := by
    simp only [p, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C]
  have h1 : g * (p : PowerSeries ℤ) = 1 := invOfUnit_mul _ 1 (by simp [hp])
  have hg : g = 1 + PowerSeries.C a * (PowerSeries.X * g) - PowerSeries.C b * (PowerSeries.X ^ 2 * g) := by
    rw [hp] at h1; linear_combination h1
  have h0 : PowerSeries.coeff 0 g = 1 := by
    rw [coeff_zero_eq_constantCoeff]; exact constantCoeff_invOfUnit _ 1
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · simp [h0]
    · have h1' := congr_arg (PowerSeries.coeff 1) hg
      simp only [map_sub, map_add, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte, zero_add,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul',
        show ¬(2 ≤ 1) by omega, mul_zero, sub_zero, h0, mul_one] at h1'
      rw [h1', pow_one]; linarith
    · have hk := congr_arg (PowerSeries.coeff (k + 2)) hg
      simp only [map_sub, map_add, PowerSeries.coeff_one, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
        and_false, ↓reduceIte, zero_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_X_pow_mul] at hk
      have hih1 := ih (k + 1) (by omega)
      have hih0 := ih k (by omega)
      rw [hk, Int.cast_sub, Int.cast_mul, Int.cast_mul]
      calc |(a : ℝ) * ((PowerSeries.coeff (k + 1) g : ℤ) : ℝ) -
              (b : ℝ) * ((PowerSeries.coeff k g : ℤ) : ℝ)|
          ≤ |(a : ℝ)| * |((PowerSeries.coeff (k + 1) g : ℤ) : ℝ)| +
              |(b : ℝ)| * |((PowerSeries.coeff k g : ℤ) : ℝ)| := by
                simpa [abs_mul] using abs_sub ((a : ℝ) * _) ((b : ℝ) * _)
        _ ≤ M * (2 * M) ^ (k + 1) + M * (2 * M) ^ k := by gcongr
        _ ≤ (2 * M) ^ (k + 2) := by
            have e1 : M * (2 * M) ^ (k + 1) + M * (2 * M) ^ k = (2 * M ^ 2 + M) * (2 * M) ^ k := by ring
            have e2 : (2 * M) ^ (k + 2) = (4 * M ^ 2) * (2 * M) ^ k := by ring
            rw [e1, e2]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

private lemma loc_props (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    let q := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
    let f := (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
    f 1 = 1 ∧ (∀ n : ℕ, |(f n : ℝ)| ≤ (n : ℝ) ^ 5) ∧ (∀ n : ℕ, f n ≠ 0 → ∃ k : ℕ, q ^ k = n) := by
  intro q f
  have hq_eq : q = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := card_res v
  have hq_prime : q.Prime := hq_eq ▸ (Rat.HeightOneSpectrum.primesEquiv v).2
  have hq2 : 2 ≤ q := hq_prime.two_le
  have hq1 : 1 < q := hq_prime.one_lt
  set R := v.adicCompletionIntegers ℚ
  set W := E.baseChange (v.adicCompletion ℚ)
  set W' := W.minimal R
  have hfinκ : Finite (IsLocalRing.ResidueField R) :=
    Nat.finite_of_card_ne_zero (show q ≠ 0 by omega)
  have hpt : Nat.card (W'.reduction R).toAffine.Point ≤ q ^ 2 + 1 := by
    let κ := IsLocalRing.ResidueField R
    let emb : (W'.reduction R).toAffine.Point → Option (κ × κ) := fun P =>
      match P with | .zero => none | .some x y _ => some (x, y)
    have hemb : Function.Injective emb := by
      rintro (_ | ⟨_, _, _⟩) (_ | ⟨_, _, _⟩) h <;> simp [emb] at h ⊢; exact h
    let : Fintype κ := Fintype.ofFinite κ
    simpa [Nat.card_eq_fintype_card, q, κ, sq] using Nat.card_le_card_of_injective emb hemb
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hM : (1 : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by nlinarith
  have hps : ∀ k : ℕ, |((PowerSeries.coeff k (W.localPowerSeries R) : ℤ) : ℝ)| ≤ ((q : ℝ) ^ 5) ^ k := by
    intro k
    have h8 : 2 * (4 * (q : ℝ) ^ 2) ≤ (q : ℝ) ^ 5 := by
      have hq3 : (8 : ℝ) ≤ (q : ℝ) ^ 3 :=
        (show (8 : ℝ) = 2 ^ 3 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) hqR 3)
      rw [show (q : ℝ) ^ 5 = (q : ℝ) ^ 3 * (q : ℝ) ^ 2 by ring]; nlinarith [sq_nonneg (q : ℝ)]
    suffices ∃ a b : ℤ, |(a : ℝ)| ≤ 4 * (q : ℝ) ^ 2 ∧ |(b : ℝ)| ≤ 4 * (q : ℝ) ^ 2 ∧
        W.localPolynomial R = 1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 by
      obtain ⟨a, b, ha, hb, hpoly⟩ := this
      have hbnd := inv_poly_bound hM ha hb k
      rw [← hpoly] at hbnd
      exact hbnd.trans (pow_le_pow_left₀ (by positivity) h8 k)
    dsimp only [WeierstrassCurve.localPolynomial]
    have h0 : |((0 : ℤ) : ℝ)| ≤ 4 * (q : ℝ) ^ 2 := by simp only [Int.cast_zero, abs_zero]; positivity
    split_ifs
    · refine ⟨(q : ℤ) + 1 - Nat.card (W'.reduction R).toAffine.Point, (q : ℤ), ?_, ?_, rfl⟩
      · rw [abs_le]
        have hpR : (Nat.card (W'.reduction R).toAffine.Point : ℝ) ≤ (q : ℝ) ^ 2 + 1 := by exact_mod_cast hpt
        have hp0 : (0 : ℝ) ≤ Nat.card (W'.reduction R).toAffine.Point := Nat.cast_nonneg _
        push_cast; constructor <;> nlinarith
      · rw [Int.cast_natCast, abs_of_nonneg (by positivity)]; nlinarith
    · exact ⟨1, 0, by simpa using hM, h0, by simp⟩
    · exact ⟨-1, 0, by simpa using hM, h0, by simp⟩
    · exact ⟨0, 0, h0, h0, by simp⟩
  refine ⟨?_, ?_, ?_⟩
  · change ofPowerSeries q (W.localPowerSeries R) 1 = 1
    rw [ofPowerSeries_apply_one, WeierstrassCurve.localPowerSeries, constantCoeff_invOfUnit]; rfl
  · intro n
    change |(ofPowerSeries q (W.localPowerSeries R) n : ℝ)| ≤ (n : ℝ) ^ 5
    by_cases hn : ∃ k : ℕ, q ^ k = n
    · obtain ⟨k, rfl⟩ := hn
      rw [ofPowerSeries_apply_pow hq1]; simpa [← pow_mul, mul_comm 5 k] using hps k
    · rw [ofPowerSeries_apply hq1, Function.extend_apply' _ _ _ hn, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
  · intro n hfn
    by_contra hno; apply hfn
    change ofPowerSeries q (W.localPowerSeries R) n = 0
    rw [ofPowerSeries_apply hq1, Function.extend_apply' _ _ _ hno]; rfl

private lemma LFunction_props (E : WeierstrassCurve ℚ) :
    E.LFunction 1 = 1 ∧ ∀ n : ℕ, |(E.LFunction n : ℝ)| ≤ (n : ℝ) ^ 5 := by
  classical
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun v => Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let loc : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ :=
    fun v => (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
  have hq_inj : Function.Injective q := fun v₁ v₂ h =>
    Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (by simpa [q, card_res] using h))
  have : Northcott q := ⟨fun B => (Set.finite_Iic B).preimage hq_inj.injOn⟩
  have hfin : ∀ s : Finset (HeightOneSpectrum (𝓞 ℚ)),
      (∏ v ∈ s, loc v) 1 = 1 ∧ (∀ n : ℕ, |((∏ v ∈ s, loc v) n : ℝ)| ≤ (n : ℝ) ^ 5) ∧
      (∀ n : ℕ, (∏ v ∈ s, loc v) n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → ∃ v ∈ s, q v = p) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simp, fun n => ?_, fun n hn p hp hpn => ?_⟩
      · rcases eq_or_ne n 1 with rfl | h1
        · simp
        · simp [ArithmeticFunction.one_apply_ne h1]
      · rcases eq_or_ne n 1 with rfl | h1
        · exact absurd (Nat.le_of_dvd one_pos hpn) (by linarith [hp.two_le])
        · simp [ArithmeticFunction.one_apply_ne h1] at hn
    | insert v s hv ih =>
      obtain ⟨h1s, hbnds, hsups⟩ := ih
      obtain ⟨h1v, hbndv, hpowv⟩ := loc_props E v
      have hq_prime : (q v).Prime := by
        change (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))).Prime
        rw [card_res v]; exact (Rat.HeightOneSpectrum.primesEquiv v).2
      rw [Finset.prod_insert hv]
      have huniq : ∀ {n : ℕ} {x y : ℕ × ℕ},
          x ∈ n.divisorsAntidiagonal → y ∈ n.divisorsAntidiagonal →
          loc v x.1 * (∏ u ∈ s, loc u) x.2 ≠ 0 →
          loc v y.1 * (∏ u ∈ s, loc u) y.2 ≠ 0 → x = y := by
        intro n x y hx hy hxn hyn
        obtain ⟨a, ha⟩ := hpowv x.1 (left_ne_zero_of_mul hxn)
        obtain ⟨b, hb⟩ := hpowv y.1 (left_ne_zero_of_mul hyn)
        have hnd : ∀ z : ℕ, (∏ u ∈ s, loc u) z ≠ 0 → ¬ q v ∣ z := fun z hz hd => by
          obtain ⟨u, hus, huq⟩ := hsups z hz (q v) hq_prime hd; exact hv (hq_inj huq ▸ hus)
        have hnx := hnd x.2 (right_ne_zero_of_mul hxn)
        have hny := hnd y.2 (right_ne_zero_of_mul hyn)
        have heq : q v ^ a * x.2 = q v ^ b * y.2 := by
          rw [ha, hb, (Nat.mem_divisorsAntidiagonal.mp hx).1, (Nat.mem_divisorsAntidiagonal.mp hy).1]
        have hab : a = b := by
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exfalso; apply hnx
            have h1 : q v ^ a * x.2 = q v ^ a * (q v ^ (b - a) * y.2) := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le, heq]
            have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos hq_prime.pos a) h1
            exact h2 ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
          · rfl
          · exfalso; apply hny
            have h1 : q v ^ b * y.2 = q v ^ b * (q v ^ (a - b) * x.2) := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hgt.le, heq.symm]
            have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos hq_prime.pos b) h1
            exact h2 ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
        have h1 : x.1 = y.1 := by rw [← ha, ← hb, hab]
        exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left (pow_pos hq_prime.pos a) (hab ▸ heq))
      refine ⟨by simp [ArithmeticFunction.mul_apply, h1s]; exact h1v, fun n => ?_, fun n hn p hp hpn => ?_⟩
      · rw [ArithmeticFunction.mul_apply]
        by_cases hex : ∃ x ∈ n.divisorsAntidiagonal, loc v x.1 * (∏ u ∈ s, loc u) x.2 ≠ 0
        · obtain ⟨x, hx, hxn⟩ := hex
          rw [Finset.sum_eq_single x (fun y hy hne => by_contra fun hyn => hne (huniq hy hx hyn hxn))
            (fun hno => absurd hx hno), Int.cast_mul, abs_mul]
          calc |(loc v x.1 : ℝ)| * |((∏ u ∈ s, loc u) x.2 : ℝ)|
              ≤ (x.1 : ℝ) ^ 5 * (x.2 : ℝ) ^ 5 := mul_le_mul (hbndv x.1) (hbnds x.2) (abs_nonneg _) (by positivity)
            _ = (n : ℝ) ^ 5 := by rw [← mul_pow, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hx).1]
        · push Not at hex; rw [Finset.sum_eq_zero hex, Int.cast_zero, abs_zero]; positivity
      · rw [ArithmeticFunction.mul_apply] at hn
        obtain ⟨x, hx, hxn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
        rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1] at hpn
        rcases hp.dvd_mul.mp hpn with h1 | h2
        · obtain ⟨k, hk⟩ := hpowv x.1 (left_ne_zero_of_mul hxn)
          exact ⟨v, Finset.mem_insert_self v s,
            ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow (hk.symm ▸ h1))).symm⟩
        · obtain ⟨u, hus, huq⟩ := hsups x.2 (right_ne_zero_of_mul hxn) p hp h2
          exact ⟨u, Finset.mem_insert_of_mem hus, huq⟩
  have hconv : ∀ n : ℕ, ∃ s : Finset (HeightOneSpectrum (𝓞 ℚ)),
      (∏ v ∈ s, loc v) n = E.LFunction n := fun n =>
    (tendsTo_eulerProduct_ofPowerSeries q
      (fun v => (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ))
      (fun _ => constantCoeff_invOfUnit _ 1) n).exists
  exact ⟨by obtain ⟨s, hs⟩ := hconv 1; rw [← hs, (hfin s).1],
    fun n => by obtain ⟨s, hs⟩ := hconv n; rw [← hs]; exact (hfin s).2.1 n⟩

private lemma contra (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) (L : ℂ → ℂ)
    (P : WeakFEPair ℂ) (hL : HasseWeil.HasAnalyticContinuation E L)
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f)
    (hΛ : P.Λ = (fun s : ℂ => exp (log (N : ℂ) * (s / 2)) * (Gammaℂ s / 2)) * L) : False := by
  have hL0 : ∀ n : ℕ, L ((n + 2 : ℕ) : ℂ) = 0 := by
    intro n
    have hfe := P.functional_equation (-(n : ℂ))
    rw [hk, hP.symm_Λ_eq, hSelf, ← hP.Λ_eq] at hfe
    have hG0 : Gammaℂ (-(n : ℂ)) = 0 := by rw [Gammaℂ_def, Gamma_neg_nat_eq_zero, mul_zero]
    have hΛ0 : P.Λ ((n + 2 : ℕ) : ℂ) = 0 := by
      have hneg : P.Λ (-(n : ℂ)) = 0 := by rw [hΛ]; simp [Pi.mul_apply, hG0]
      simpa [show (2 : ℂ) - -(n : ℂ) = ((n + 2 : ℕ) : ℂ) by push_cast; ring, hneg] using hfe
    rw [hΛ] at hΛ0
    have hGne : Gammaℂ ((n + 2 : ℕ) : ℂ) ≠ 0 := by
      rw [Gammaℂ_def]
      exact mul_ne_zero (mul_ne_zero two_ne_zero
        (cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)))))
        (Gamma_ne_zero_of_re_pos (by norm_cast; omega))
    exact (mul_eq_zero.mp hΛ0).resolve_left (mul_ne_zero (exp_ne_zero _) (div_ne_zero hGne two_ne_zero))
  obtain ⟨h1, hbnd⟩ := LFunction_props E
  set f : ℕ → ℂ := (↑) ∘ E.LFunction
  have hsum : LSeriesSummable f 7 :=
    LSeriesSummable_of_le_const_mul_rpow (x := 6) (s := 7) (by norm_num) ⟨1, fun n _ => by
      have hnorm : ‖f n‖ = |(E.LFunction n : ℝ)| := by simp [f]
      rw [hnorm, show (6 : ℝ) - 1 = 5 by norm_num, one_mul, Real.rpow_ofNat]; exact hbnd n⟩
  have hlim : Tendsto (fun x : ℝ => E.LSeries (x : ℂ)) atTop (nhds (1 : ℂ)) := by
    have ht := LSeries.tendsto_atTop (f := f) (hsum.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top 7))
    have hf1 : f 1 = 1 := by simp [f, h1]
    rwa [hf1] at ht
  have hlim1 : Tendsto (fun n : ℕ => E.LSeries ((n + 2 : ℕ) : ℂ)) atTop (nhds (1 : ℂ)) := by
    simpa [Function.comp_def] using hlim.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hlim0 : Tendsto (fun n : ℕ => E.LSeries ((n + 2 : ℕ) : ℂ)) atTop (nhds (0 : ℂ)) := by
    rw [show (fun n : ℕ => E.LSeries ((n + 2 : ℕ) : ℂ)) = fun _ => 0 from
      funext fun n => by rw [← hL.2 ((n + 2 : ℕ) : ℂ) (by simp; linarith), hL0 n]]
    exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)

end OMA_R2_Contra

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.H3 := fun E _ N L P _ hL hP hk hSelf hΛ _ _ _ _ =>
  (OMA_R2_Contra.contra E N L P hL hP hk hSelf hΛ).elim
