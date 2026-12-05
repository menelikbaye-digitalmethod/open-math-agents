import OMAStatements.S_mo_281938

-- Reduction mo-281938.R1 of Is the ratio of two consecutive superior highly composite numbers a prime?
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_281938_R1

open OMA.S_mo_281938

/-- The integer equation obtained by clearing a positive rational exponent is rigid. -/
private lemma threshold_power_equation {p a r s : ℕ} (hp : p.Prime)
    (hr : 0 < r) (hs : 0 < s)
    (h : p ^ r * a ^ s = (a + 1) ^ s) :
    p = 2 ∧ a = 1 ∧ r = s := by
  have hcop : Nat.Coprime a (a + 1) := by simp
  have had : a ^ s ∣ (a + 1) ^ s :=
    ⟨p ^ r, by simpa [Nat.mul_comm] using h.symm⟩
  have ha : a = 1 := Nat.eq_one_of_dvd_coprimes (hcop.pow_right s)
    dvd_rfl ((dvd_pow_self a (Nat.ne_of_gt hs)).trans had)
  have heq : p ^ r = 2 ^ s := by simpa [ha] using h
  have hpdiv : p ∣ 2 := hp.dvd_of_dvd_pow
    (heq ▸ dvd_pow_self p (Nat.ne_of_gt hr))
  have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hpdiv).resolve_left hp.ne_one
  refine ⟨hp2, ha, ?_⟩
  exact Nat.pow_right_injective le_rfl (hp2 ▸ heq)

/-- At a positive rational exponent the only threshold is p = 2, a = 1, ε = 1. -/
private lemma rational_threshold_unique {p a r s : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hr : 0 < r) (hs : 0 < s)
    (h : (p : ℝ) ^ ((r : ℝ) / (s : ℝ)) = ((a : ℝ) + 1) / (a : ℝ)) :
    p = 2 ∧ a = 1 ∧ r = s := by
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  have hpow := congrArg (fun x : ℝ => x ^ s) h
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p), div_mul_cancel₀ _ hs0,
    Real.rpow_natCast, div_pow] at hpow
  have hreal : (p : ℝ) ^ r * (a : ℝ) ^ s = ((a : ℝ) + 1) ^ s :=
    (eq_div_iff (pow_ne_zero s ha0)).mp hpow
  have hnat : p ^ r * a ^ s = (a + 1) ^ s := by exact_mod_cast hreal
  exact threshold_power_equation hp hr hs hnat

/-- Distinct primes cannot have simultaneous threshold ties at a positive rational exponent. -/
private lemma no_rational_threshold_collision {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) (hrat : ¬ Irrational ε)
    (hpa : (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ))
    (hqb : (q : ℝ) ^ ε = ((b : ℝ) + 1) / (b : ℝ)) : False := by
  rw [Irrational, Set.mem_range, not_not] at hrat
  obtain ⟨x, hx⟩ := hrat
  have hxpos : (0 : ℚ) < x := by exact_mod_cast (hx.symm ▸ hε)
  have hnum_pos : (0 : ℤ) < x.num := Rat.num_pos.mpr hxpos
  let r : ℕ := x.num.toNat
  let s : ℕ := x.den
  have hr : 0 < r := by omega
  have hs : 0 < s := x.pos
  have hε_eq : ε = (r : ℝ) / (s : ℝ) := by
    rw [← hx, Rat.cast_def]
    congr 1
    have : (r : ℤ) = x.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
    exact_mod_cast this.symm
  rw [hε_eq] at hpa hqb
  have hp2 := (rational_threshold_unique hp ha hr hs hpa).1
  have hq2 := (rational_threshold_unique hq hb hr hs hqb).1
  exact hpq (hp2.trans hq2.symm)

/-- Monotonicity of Ramanujan's prime exponent floor formula in ε. -/
private lemma floor_exp_antitone {p : ℕ} (hp : p.Prime) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    Nat.floor (1 / ((p : ℝ) ^ ε₂ - 1)) ≤ Nat.floor (1 / ((p : ℝ) ^ ε₁ - 1)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpow1 : (1 : ℝ) < (p : ℝ) ^ ε₁ := Real.one_lt_rpow hp1 hε₁
  have hpow_le : (p : ℝ) ^ ε₁ ≤ (p : ℝ) ^ ε₂ :=
    Real.rpow_le_rpow_of_exponent_le (le_of_lt hp1) hle
  have hsub1 : 0 < (p : ℝ) ^ ε₁ - 1 := sub_pos.mpr hpow1
  have hsub_le : (p : ℝ) ^ ε₁ - 1 ≤ (p : ℝ) ^ ε₂ - 1 := sub_le_sub_right hpow_le 1
  exact Nat.floor_mono (one_div_le_one_div_of_le hsub1 hsub_le)

/-- Characterization of when a positive integer a is at most ⌊1 / (p^ε - 1)⌋. -/
private lemma le_floor_inv_sub_one_iff {p a : ℕ} (hp : p.Prime) (ha : 0 < a) {ε : ℝ}
    (hε : 0 < ε) :
    a ≤ Nat.floor (1 / ((p : ℝ) ^ ε - 1)) ↔
      ε ≤ Real.log (((a : ℝ) + 1) / (a : ℝ)) / Real.log (p : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hpow1 : (1 : ℝ) < (p : ℝ) ^ ε := Real.one_lt_rpow hp1 hε
  have hsub : 0 < (p : ℝ) ^ ε - 1 := sub_pos.mpr hpow1
  have hinv_nonneg : 0 ≤ 1 / ((p : ℝ) ^ ε - 1) := by positivity
  rw [Nat.le_floor_iff hinv_nonneg, le_div_iff₀ hsub, le_div_iff₀ hlogp]
  have h1 : (a : ℝ) * ((p : ℝ) ^ ε - 1) ≤ 1 ↔ (p : ℝ) ^ ε ≤ ((a : ℝ) + 1) / (a : ℝ) := by
    rw [le_div_iff₀ ha0]
    constructor <;> intro h <;> nlinarith
  rw [h1]
  have hpow_pos : 0 < (p : ℝ) ^ ε := by linarith
  have hfrac_pos : 0 < ((a : ℝ) + 1) / (a : ℝ) := by positivity
  rw [← Real.log_le_log_iff hpow_pos hfrac_pos, Real.log_rpow hp0]

/-- At the threshold ε = log((a+1)/a) / log p, we have p^ε = (a+1)/a. -/
private lemma rpow_threshold {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    (p : ℝ) ^ (Real.log (((a : ℝ) + 1) / (a : ℝ)) / Real.log (p : ℝ)) =
      ((a : ℝ) + 1) / (a : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp : Real.log (p : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hp1)
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hfrac_pos : 0 < ((a : ℝ) + 1) / (a : ℝ) := by positivity
  rw [Real.rpow_def_of_pos hp0, mul_comm, div_mul_cancel₀ _ hlogp, Real.exp_log hfrac_pos]

/-- At the threshold ε = log((a+1)/a) / log p, ⌊1 / (p^ε - 1)⌋ = a. -/
private lemma floor_at_threshold {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    Nat.floor (1 / ((p : ℝ) ^ (Real.log (((a : ℝ) + 1) / (a : ℝ)) / Real.log (p : ℝ)) - 1)) = a := by
  rw [rpow_threshold hp ha]
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  have hval : 1 / (((a : ℝ) + 1) / (a : ℝ) - 1) = (a : ℝ) := by
    field_simp [ha0]
    ring
  rw [hval, Nat.floor_natCast]

-- Ramanujan (1915, Highly Composite Numbers, Proc. London Math. Soc. 14, 347-407, §32, eqs. (195)-(196)):
-- For every ε > 0, there exists a superior highly composite number whose prime exponents are ⌊1 / (p^ε - 1)⌋.
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, OMA.S_mo_281938.IsSHC n ∧
    ∀ p : ℕ, p.Prime → n.factorization p = Nat.floor (1 / ((p : ℝ) ^ ε - 1))

-- Ramanujan (1915, Highly Composite Numbers, Proc. London Math. Soc. 14, 347-407, §32):
-- Every superior highly composite number has prime exponents ⌊1 / (p^ε - 1)⌋ for some ε > 0.
def H2 : Prop :=
  ∀ n : ℕ, OMA.S_mo_281938.IsSHC n → ∃ ε : ℝ, 0 < ε ∧
    ∀ p : ℕ, p.Prime → n.factorization p = Nat.floor (1 / ((p : ℝ) ^ ε - 1))

-- Consequence of the four exponentials conjecture (Alaoglu-Erdős 1944, Trans. AMS 56, 448-469; MathOverflow 281938):
-- No positive irrational ε simultaneously satisfies p^ε = (a+1)/a and q^ε = (b+1)/b for distinct primes p, q
-- and positive integers a, b. (The rational case is proved above.)
def H3 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
    0 < a → 0 < b → ∀ ε : ℝ, 0 < ε → Irrational ε →
    (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →
    (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)

lemma infinite_isSHC (h1 : H1) : {n : ℕ | IsSHC n}.Infinite := by
  refine Set.infinite_of_forall_exists_gt ?_
  intro M
  let a : ℕ := M + 1
  have ha : 0 < a := by positivity
  let ε : ℝ := Real.log (((a : ℝ) + 1) / (a : ℝ)) / Real.log (2 : ℝ)
  have hε : 0 < ε := by
    apply div_pos
    · apply Real.log_pos
      have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      rw [one_lt_div ha0]
      linarith
    · exact Real.log_pos (by norm_num)
  obtain ⟨n, hn, hfac⟩ := h1 ε hε
  have h2 : n.factorization 2 = a := by
    rw [hfac 2 Nat.prime_two]
    exact floor_at_threshold Nat.prime_two ha
  have hn0 : n ≠ 0 := by have := hn.1; omega
  have hdvd : 2 ^ a ∣ n := h2 ▸ Nat.ordProj_dvd n 2
  have hle : 2 ^ a ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
  have hlt : M < 2 ^ a := lt_trans (Nat.lt_succ_self M) Nat.lt_two_pow_self
  exact ⟨n, hn, lt_of_lt_of_le hlt hle⟩

lemma consecutive_shc_ratio (h1 : H1) (h2 : H2) (h3 : H3)
    {m n : ℕ} (hm : IsSHC m) (hn : IsSHC n) (hmn : m < n)
    (hnext : ∀ k, m < k → k < n → ¬ IsSHC k) :
    ∃ p : ℕ, p.Prime ∧ n = p * m := by
  classical
  have hm0 : m ≠ 0 := by have := hm.1; omega
  have hn0 : n ≠ 0 := by have := hn.1; omega
  obtain ⟨α, hα, hmfac⟩ := h2 m hm
  obtain ⟨β, hβ, hnfac⟩ := h2 n hn
  have hβα : β < α := by
    by_contra hle
    push Not at hle
    have hfac_le : ∀ p : ℕ, n.factorization p ≤ m.factorization p := by
      intro p
      by_cases hp : p.Prime
      · rw [hnfac p hp, hmfac p hp]
        exact floor_exp_antitone hp hα hle
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    have hdvd : n ∣ m := (Nat.factorization_le_iff_dvd hn0 hm0).mp (fun p => hfac_le p)
    have hnm : n ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
    omega
  have hfac_mono : ∀ p : ℕ, m.factorization p ≤ n.factorization p := by
    intro p
    by_cases hp : p.Prime
    · rw [hmfac p hp, hnfac p hp]
      exact floor_exp_antitone hp hβ (le_of_lt hβα)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  let S : Finset ℕ := n.primeFactors.filter (fun p => m.factorization p < n.factorization p)
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp =>
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
  have hS_nonempty : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hfeq : m.factorization = n.factorization := by
      ext p
      have hle := hfac_mono p
      by_contra hne
      have hlt : m.factorization p < n.factorization p := lt_of_le_of_ne hle hne
      have hnp : n.factorization p ≠ 0 := by omega
      have hmem_pf : p ∈ n.primeFactors := by
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr hnp
      have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hmem_pf, hlt⟩
      rw [hemp] at hpS
      exact Finset.notMem_empty p hpS
    have heq : m = n := Nat.factorization_inj hm0 hn0 hfeq
    omega
  let thresh : ℕ → ℝ := fun p =>
    Real.log (((m.factorization p + 1 : ℕ) + 1 : ℝ) / ((m.factorization p + 1 : ℕ) : ℝ)) /
      Real.log (p : ℝ)
  obtain ⟨p₀, hp₀S, hp₀max⟩ := Finset.exists_max_image S thresh hS_nonempty
  have hp₀ : p₀.Prime := hS_prime p₀ hp₀S
  have hp₀lt : m.factorization p₀ < n.factorization p₀ := (Finset.mem_filter.mp hp₀S).2
  let t : ℝ := thresh p₀
  have ht_pos : 0 < t := by
    dsimp [t, thresh]
    apply div_pos
    · apply Real.log_pos
      have ha0 : (0 : ℝ) < ((m.factorization p₀ + 1 : ℕ) : ℝ) := by positivity
      rw [one_lt_div ha0]
      linarith
    · exact Real.log_pos (by exact_mod_cast hp₀.one_lt)
  have hβt : β ≤ t := by
    have hle_n : m.factorization p₀ + 1 ≤ Nat.floor (1 / ((p₀ : ℝ) ^ β - 1)) := by
      rw [← hnfac p₀ hp₀]; omega
    exact (le_floor_inv_sub_one_iff hp₀ (Nat.succ_pos _) hβ).mp hle_n
  have htα : t < α := by
    by_contra hle
    push Not at hle
    have := (le_floor_inv_sub_one_iff hp₀ (Nat.succ_pos _) hα).mpr hle
    rw [← hmfac p₀ hp₀] at this
    omega
  obtain ⟨r, hrSHC, hrfac⟩ := h1 t ht_pos
  have hr0 : r ≠ 0 := by have := hrSHC.1; omega
  have hmr_fac : ∀ p : ℕ, m.factorization p ≤ r.factorization p := by
    intro p
    by_cases hp : p.Prime
    · rw [hmfac p hp, hrfac p hp]
      exact floor_exp_antitone hp ht_pos (le_of_lt htα)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hrn_fac : ∀ p : ℕ, r.factorization p ≤ n.factorization p := by
    intro p
    by_cases hp : p.Prime
    · rw [hrfac p hp, hnfac p hp]
      exact floor_exp_antitone hp hβ hβt
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hmr_le : m ≤ r :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) ((Nat.factorization_le_iff_dvd hm0 hr0).mp hmr_fac)
  have hrn_le : r ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ((Nat.factorization_le_iff_dvd hr0 hn0).mp hrn_fac)
  have hrp₀ : r.factorization p₀ = m.factorization p₀ + 1 := by
    rw [hrfac p₀ hp₀]
    exact floor_at_threshold hp₀ (Nat.succ_pos _)
  have hmr_lt : m < r := by
    have hne : m ≠ r := by
      intro h; rw [h] at hrp₀; omega
    omega
  have hrn_eq : r = n := by
    by_contra hne
    exact hnext r hmr_lt (lt_of_le_of_ne hrn_le hne) hrSHC
  have hS_tie : ∀ p ∈ S, thresh p = t := by
    intro p hpS
    have hp := hS_prime p hpS
    have hplt := (Finset.mem_filter.mp hpS).2
    have hle_t : t ≤ thresh p := by
      have hle_r : m.factorization p + 1 ≤ Nat.floor (1 / ((p : ℝ) ^ t - 1)) := by
        rw [← hrfac p hp, hrn_eq]; omega
      exact (le_floor_inv_sub_one_iff hp (Nat.succ_pos _) ht_pos).mp hle_r
    exact le_antisymm (hp₀max p hpS) hle_t
  have hS_sub : ∀ p ∈ S, p = p₀ := by
    intro p hpS
    by_contra hpne
    have hp := hS_prime p hpS
    have hpt : (p : ℝ) ^ t = (((m.factorization p + 1 : ℕ) : ℝ) + 1) / ((m.factorization p + 1 : ℕ) : ℝ) := by
      rw [← hS_tie p hpS]
      exact rpow_threshold hp (Nat.succ_pos _)
    have hp₀t : (p₀ : ℝ) ^ t = (((m.factorization p₀ + 1 : ℕ) : ℝ) + 1) / ((m.factorization p₀ + 1 : ℕ) : ℝ) :=
      rpow_threshold hp₀ (Nat.succ_pos _)
    by_cases hirr : Irrational t
    · exact h3 p p₀ (m.factorization p + 1) (m.factorization p₀ + 1)
        hp hp₀ hpne (Nat.succ_pos _) (Nat.succ_pos _) t ht_pos hirr hpt hp₀t
    · exact no_rational_threshold_collision hp hp₀ hpne
        (Nat.succ_pos _) (Nat.succ_pos _) ht_pos hirr hpt hp₀t
  refine ⟨p₀, hp₀, ?_⟩
  apply Nat.factorization_inj hn0 (Nat.mul_ne_zero hp₀.ne_zero hm0)
  ext q
  rw [Nat.factorization_mul hp₀.ne_zero hm0, Finsupp.add_apply, hp₀.factorization]
  by_cases hqp : q = p₀
  · subst hqp
    rw [Finsupp.single_eq_same, ← hrn_eq, hrp₀]
    omega
  · rw [Finsupp.single_eq_of_ne hqp, zero_add]
    have hle := hfac_mono q
    by_contra hne
    have hlt : m.factorization q < n.factorization q := lt_of_le_of_ne hle (Ne.symm hne)
    have hnq : n.factorization q ≠ 0 := by omega
    have hmem_pf : q ∈ n.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr hnq
    have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hmem_pf, hlt⟩
    exact hqp (hS_sub q hqS)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_281938.main := by
  classical
  intro h1 h2 h3 j
  have hinf := infinite_isSHC h1
  have hm : IsSHC (Nat.nth IsSHC j) := Nat.nth_mem_of_infinite hinf j
  have hn : IsSHC (Nat.nth IsSHC (j + 1)) := Nat.nth_mem_of_infinite hinf (j + 1)
  have hmn : Nat.nth IsSHC j < Nat.nth IsSHC (j + 1) :=
    Nat.nth_strictMono hinf (Nat.lt_succ_self j)
  have hnext : ∀ k, Nat.nth IsSHC j < k → k < Nat.nth IsSHC (j + 1) → ¬ IsSHC k := by
    intro k hmk hkn hk
    have hcount := Nat.nth_count hk
    have hlt1 : j < Nat.count IsSHC k := by
      rw [← hcount] at hmk
      exact (Nat.nth_strictMono hinf).lt_iff_lt.mp hmk
    have hlt2 : Nat.count IsSHC k < j + 1 := by
      rw [← hcount] at hkn
      exact (Nat.nth_strictMono hinf).lt_iff_lt.mp hkn
    omega
  exact consecutive_shc_ratio h1 h2 h3 hm hn hmn hnext

end OMA.R_mo_281938_R1
