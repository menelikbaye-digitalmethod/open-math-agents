import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1_H3_R1

open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Finset Real
open scoped Classical Topology

namespace W5BERHb

theorem pos_sum (g : ℕ → ℝ) (a : ℕ) (z : ℝ) (hz : 0 < z) (hza : z ≤ a) :
    ∑ n ∈ Icc 1 a, g n * ((a : ℝ) / n - a / z)⁺ =
      a * ((∑ n ∈ Icc 1 ⌊z⌋₊, g n / n * (n : ℝ) ^ 0) / z ^ 0 -
        (∑ n ∈ Icc 1 ⌊z⌋₊, g n / n * (n : ℝ) ^ 1) / z ^ 1) := by
  have hsub : Icc 1 ⌊z⌋₊ ⊆ Icc 1 a := by
    apply Icc_subset_Icc le_rfl
    exact Nat.floor_le_of_le hza
  rw [← sum_subset hsub]
  · simp only [pow_zero, div_one, mul_one, pow_one, sum_div, mul_sub, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n hn
    rw [mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hnz : (n : ℝ) ≤ z := (Nat.le_floor_iff hz.le).mp hn.2
    have hnpos : (0 : ℝ) < n := by linarith
    have h0 : 0 ≤ (a : ℝ) / n - a / z := by
      rw [sub_nonneg]; exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hnpos hnz
    rw [posPart_def, sup_eq_left.mpr h0]
    field_simp
  · intro n hn hn'
    rw [mem_Icc] at hn hn'
    have hlt : z < n := by
      have : ⌊z⌋₊ < n := by omega
      exact (Nat.floor_lt hz.le).mp this
    have h0 : (a : ℝ) / n - a / z ≤ 0 := by
      rw [sub_nonpos]; exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hz hlt.le
    rw [posPart_def, sup_eq_right.mpr h0, mul_zero]

theorem count (M Q : ℕ) [NeZero M] [NeZero Q] (hMQ : M ∣ Q) (hM2 : 2 < M)
    (hcop : ∀ n : ℕ, n.Coprime M → n.Coprime Q) (T : Finset (ZMod Q)ˣ)
    (hT : ∀ σ ∈ T, ZMod.unitsMap hMQ σ = -1) (n : ℕ) :
    Finset.card ((univ.filter fun τ : (ZMod Q)ˣ => ZMod.unitsMap hMQ τ = 1).filter
      (fun τ => (if h : IsUnit (-(n : ZMod Q)) then h.unit else 1) * τ ∈ T)) =
      if (n : ZMod M) = 1 then T.card else 0 := by
  have : Fact (2 < M) := ⟨hM2⟩
  by_cases hn : (n : ZMod M) = 1
  · rw [if_pos hn]
    have hu : IsUnit (-(n : ZMod Q)) := by
      apply IsUnit.neg
      rw [ZMod.isUnit_iff_coprime]
      apply hcop
      rw [← ZMod.isUnit_iff_coprime, hn]; exact isUnit_one
    simp only [dif_pos hu]
    set v := hu.unit
    have hfv : ZMod.unitsMap hMQ v = -1 := by
      ext
      simp [v, ZMod.unitsMap_val, ZMod.cast_neg hMQ, ZMod.cast_natCast hMQ, hn]
    have : (univ.filter fun τ : (ZMod Q)ˣ => ZMod.unitsMap hMQ τ = 1).filter
        (fun τ => v * τ ∈ T) = T.image (fun σ => v⁻¹ * σ) := by
      ext τ
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨_, h⟩
        exact ⟨v * τ, h, inv_mul_cancel_left v τ⟩
      · rintro ⟨σ, hσ, rfl⟩
        refine ⟨?_, by rw [mul_inv_cancel_left]; exact hσ⟩
        rw [map_mul, map_inv, hfv, hT σ hσ]
        simp
    rw [this, card_image_of_injective _ (mul_right_injective v⁻¹)]
  · rw [if_neg hn, card_eq_zero, filter_eq_empty_iff]
    intro τ hτ hmem
    rw [mem_filter] at hτ
    have h1 := hT _ hmem
    rw [map_mul, hτ.2, mul_one] at h1
    by_cases hu : IsUnit (-(n : ZMod Q))
    · rw [dif_pos hu] at h1
      apply hn
      have h2 := congrArg (fun z : (ZMod M)ˣ => -(z : ZMod M)) h1
      simpa [ZMod.unitsMap_val, ZMod.cast_neg hMQ, ZMod.cast_natCast hMQ] using h2
    · rw [dif_neg hu, map_one] at h1
      have h2 := congrArg Units.val h1
      simp only [Units.val_one, Units.val_neg] at h2
      exact ZMod.neg_one_ne_one h2.symm

theorem card_tops (M Q : ℕ) [NeZero M] [NeZero Q] (hMQ : M ∣ Q) :
    Finset.card (univ.filter fun τ : (ZMod Q)ˣ => ZMod.unitsMap hMQ τ = 1) * M.totient = Q.totient := by
  set f := ZMod.unitsMap hMQ
  have hk : Nat.card f.ker = Finset.card (univ.filter fun τ => f τ = 1) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => MonoidHom.mem_ker))
  have h1 := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (ZMod.unitsMap_surjective hMQ),
    Subgroup.card_top, hk, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at h1
  exact h1

theorem totient_pow (p k N : ℕ) (hp : p.Prime) (h : p ∣ N) :
    (N * p ^ k).totient = N.totient * p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : N * p ^ (k + 1) = p * (N * p ^ k) := by ring
    rw [this, Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_left h _), ih]
    ring

theorem sum_log_W (G : Type) [Fintype G] (T : Finset G) (a x u : ℝ) (ha : a ≠ 0) (hx : 0 < x) :
    ∑ σ, log (a / (if σ ∈ T then x else exp u)) =
      Fintype.card G * log a - (T.card * log x + (Fintype.card G - T.card) * u) := by
  have h : ∀ σ : G, log (a / (if σ ∈ T then x else exp u)) =
      (log a - u) - (if σ ∈ T then log x - u else 0) := by
    intro σ
    split_ifs
    · rw [log_div ha hx.ne']; ring
    · rw [log_div ha (exp_pos u).ne', log_exp]; ring
  simp only [h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_mem, univ_inter]
  ring


theorem logDeriv_triv : logDeriv (LFunctionTrivChar₁ 1) 1 = (eulerMascheroniConstant : ℂ) := by
  have hf1 : LFunctionTrivChar₁ 1 1 = 1 := by simp
  have hd : HasDerivAt (LFunctionTrivChar₁ 1) (deriv (LFunctionTrivChar₁ 1) 1) 1 :=
    ((differentiable_LFunctionTrivChar₁ 1) 1).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have h2 : Tendsto (slope (LFunctionTrivChar₁ 1) 1) (𝓝[≠] 1) (𝓝 (eulerMascheroniConstant : ℂ)) := by
    refine tendsto_riemannZeta_sub_one_div.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    rw [slope_def_field, hf1]
    simp only [LFunctionTrivChar₁, Function.update_of_ne hs, LFunctionTrivChar, LFunction_modOne_eq]
    field_simp
  rw [logDeriv_apply, hf1, div_one]
  exact tendsto_nhds_unique hd h2

theorem chi_ne_one (d : ℕ) [Fact d.Prime] (hd : d ≠ 2) :
    ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ d) ≠ 1 := by
  intro h
  have hc : ringChar (ZMod d) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hd
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one hc
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, quadraticChar_zero] at ha; norm_num at ha
  have h2 := congrArg (fun χ : DirichletCharacter ℂ d => χ a) h
  simp only [MulChar.ringHomComp_apply, ha, MulChar.one_apply (Ne.isUnit ha0)] at h2
  norm_num at h2

theorem L_changeLevel (d : ℕ) [Fact d.Prime] (ψ : DirichletCharacter ℂ d) (hψ : ψ ≠ 1) :
    LFunction (changeLevel (dvd_mul_left d 1) ψ) = LFunction ψ := by
  funext s
  rw [LFunction_changeLevel _ ψ (Or.inl hψ)]
  rw [prod_eq_one, mul_one]
  intro p hp
  have hpd : p = d := by
    have hp' := Nat.dvd_of_mem_primeFactors hp
    rw [one_mul] at hp'
    exact (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) (Fact.out)).mp hp'
  subst hpd
  simp [MulChar.map_zero]

end W5BERHb

open W5BERHb in
theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro M d _ _ hM hMd χ L₀ C w S R κ s a x u hx hxa hua A q Q tops place T hT W ask avg
  have hM18 : 18480 ≤ M := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) hM
  have hd2 : d ≠ 2 := by
    rintro rfl
    have := Nat.le_of_dvd (by norm_num) hMd.1
    omega
  have hC1 : C 1 = κ := by
    have hχ := chi_ne_one d hd2
    simp only [C, κ, L₀]
    rw [sum_eq_single (1 : DirichletCharacter ℂ 1) (fun b _ hb => absurd (level_one b) hb)
      (fun h => absurd (mem_univ _) h)]
    have htw : (changeLevel (dvd_mul_right 1 d) (1 : DirichletCharacter ℂ 1)) *
        changeLevel (dvd_mul_left d 1) ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)) =
        changeLevel (dvd_mul_left d 1) ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)) := by
      rw [map_one]; exact one_mul _
    rw [htw, if_pos rfl, if_neg (fun h => hχ ((changeLevel_eq_one_iff _).mp h)),
      L_changeLevel d _ hχ, logDeriv_triv]
    simp
    rfl
  have hM0 : M ≠ 0 := NeZero.ne M
  have h2M : 2 ∣ M := dvd_trans (by norm_num) hM
  have h3M : 3 ∣ M := dvd_trans (by norm_num) hM
  have hMQ : M ∣ Q := dvd_mul_of_dvd_left (dvd_mul_right M A) (2 ^ s)
  have : NeZero Q := ⟨by simp [Q, A, hM0]⟩
  have hcop : ∀ n : ℕ, n.Coprime M → n.Coprime Q := by
    intro n hn
    have h3 : n.Coprime 3 := Nat.Coprime.coprime_dvd_right h3M hn
    have h2 : n.Coprime 2 := Nat.Coprime.coprime_dvd_right h2M hn
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right hn (Nat.Coprime.pow_right _ h3))
      (Nat.Coprime.pow_right _ h2)
  have hT' : ∀ σ ∈ T, ZMod.unitsMap hMQ σ = -1 := by
    intro σ hσ
    have e : ZMod.unitsMap hMQ σ = ZMod.unitsMap (dvd_mul_right M A)
        (ZMod.unitsMap (dvd_mul_right (M * A) (2 ^ s)) σ) := by
      rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp]
    rw [e, hT σ hσ]
    ext
    simp [ZMod.unitsMap_val, ZMod.cast_neg (dvd_mul_right M A), ZMod.cast_one (dvd_mul_right M A)]
  have htot : Q.totient = M.totient * q := by
    show (M * A * 2 ^ s).totient = M.totient * (A * 2 ^ s)
    rw [totient_pow 2 s (M * A) Nat.prime_two (dvd_mul_of_dvd_left h2M _)]
    show (M * 3 ^ (Nat.log 3 s + 5)).totient * 2 ^ s = M.totient * (3 ^ (Nat.log 3 s + 5) * 2 ^ s)
    rw [totient_pow 3 _ M Nat.prime_three h3M]
    ring
  have htops : tops.card = q := by
    have h : tops.card * M.totient = Q.totient := card_tops M Q hMQ
    have hφ : 0 < M.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hM0)
    rw [htot, mul_comm M.totient q] at h
    exact Nat.eq_of_mul_eq_mul_right hφ h
  have hcount : ∀ n : ℕ, Finset.card (tops.filter (fun τ => place n * τ ∈ T)) =
      if (n : ZMod M) = 1 then T.card else 0 := fun n => count M Q hMQ (by omega) hcop T hT' n
  have hw : ∀ n : ℕ, w M n = if (n : ZMod M) = 1 then w 1 n else 0 := by
    intro n
    have h1 : ((n : ZMod 1) = 1) := Subsingleton.elim _ _
    simp only [w, residueClass, Set.indicator_apply, Set.mem_ofPred_eq, h1, if_true]
    split_ifs <;> simp
  have key : ∀ n ∈ Icc 1 a, ∑ τ ∈ tops, w 1 n * ((a : ℝ) / n - W (place n * τ))⁺ =
      T.card * (w M n * ((a : ℝ) / n - a / x)⁺) - T.card * (w M n * ((a : ℝ) / n - a / exp u)⁺) +
        q * (w 1 n * ((a : ℝ) / n - a / exp u)⁺) := by
    intro n _
    have hW : ∀ τ, ((a : ℝ) / n - W (place n * τ))⁺ = if place n * τ ∈ T then
        ((a : ℝ) / n - a / x)⁺ else ((a : ℝ) / n - a / exp u)⁺ := by
      intro τ; simp only [W]; split_ifs <;> rfl
    simp only [hW, mul_ite, sum_ite, sum_const, nsmul_eq_mul]
    have hc := card_filter_add_card_filter_not (s := tops) (fun τ => place n * τ ∈ T)
    rw [htops] at hc
    have hc' : (Finset.card (tops.filter fun τ => ¬ place n * τ ∈ T) : ℝ) =
        q - Finset.card (tops.filter fun τ => place n * τ ∈ T) := by
      rw [← hc]; push_cast; ring
    rw [hc', hcount n, hw n]
    split_ifs <;> push_cast <;> ring
  have hask : ∑ τ ∈ tops, ask τ = T.card * (a * (S M 0 x - S M 1 x)) -
      T.card * (a * (S M 0 (exp u) - S M 1 (exp u))) + q * (a * (S 1 0 (exp u) - S 1 1 (exp u))) := by
    simp only [ask]
    rw [sum_comm, sum_congr rfl key, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, pos_sum (w M) a x hx hxa, pos_sum (w M) a (exp u) (exp_pos u) hua,
      pos_sum (w 1) a (exp u) (exp_pos u) hua]
  have ha0 : (a : ℝ) ≠ 0 := by
    have : (0 : ℝ) < a := lt_of_lt_of_le hx hxa
    exact this.ne'
  have hlog : ∑ σ, log (W σ) = Fintype.card (ZMod Q)ˣ * log a -
      (T.card * log x + (Fintype.card (ZMod Q)ˣ - T.card) * u) := by
    convert sum_log_W (ZMod Q)ˣ T a x u ha0 hx
  rw [sum_sub_distrib, hask, sum_const, htops, nsmul_eq_mul]
  simp only [avg, R, hC1]
  rw [hlog, ZMod.card_units_eq_totient, htot, Nat.totient_one, log_exp]
  have hφ : (M.totient : ℝ) ≠ 0 := by
    have : 0 < M.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hM0)
    exact_mod_cast this.ne'
  have hq : (q : ℝ) ≠ 0 := by
    have : 0 < q := by positivity
    exact_mod_cast this.ne'
  push_cast
  field_simp
  ring
