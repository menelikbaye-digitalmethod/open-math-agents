import OMAStatements.S_oeis_a262144

namespace ShanksCore

/-! ### Part 1: Gauss congruences imply integrality of `exp(∑ s(i) x^i / i)` -/

private noncomputable def xDeriv (P : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (n : ℤ) * PowerSeries.coeff n P

private lemma coeff_xDeriv (P : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (xDeriv P) = (n : ℤ) * PowerSeries.coeff n P := by
  simp [xDeriv]

private lemma xDeriv_mul (P Q : PowerSeries ℤ) :
    xDeriv (P * Q) = xDeriv P * Q + P * xDeriv Q := by
  ext n
  rw [map_add, coeff_xDeriv, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i P * PowerSeries.coeff j Q) n,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (xDeriv P) * PowerSeries.coeff j Q) n,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i P * PowerSeries.coeff j (xDeriv Q)) n,
      Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [coeff_xDeriv, coeff_xDeriv]
  have hcast : (n : ℤ) = (i : ℤ) + ((n - i : ℕ) : ℤ) := by omega
  rw [hcast]
  ring

private lemma xDeriv_one : xDeriv 1 = 0 := by
  ext n
  rw [coeff_xDeriv, PowerSeries.coeff_one, map_zero]
  cases n <;> simp

private def oneSubPow (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 1 else if n = d then -1 else 0

private def invOneSubPow (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if d ∣ n then 1 else 0

private def logDerivPow (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if d ∣ n ∧ 1 ≤ n then (d : ℤ) else 0

private lemma oneSubPow_constantCoeff {d : ℕ} (_hd : 1 ≤ d) :
    PowerSeries.constantCoeff (oneSubPow d) = 1 := by
  simp [oneSubPow]

private lemma invOneSubPow_constantCoeff (d : ℕ) :
    PowerSeries.constantCoeff (invOneSubPow d) = 1 := by
  simp [invOneSubPow]

private lemma xDeriv_oneSubPow {d : ℕ} (hd : 1 ≤ d) :
    xDeriv (oneSubPow d) = (-logDerivPow d) * oneSubPow d := by
  ext n
  rw [coeff_xDeriv, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (-logDerivPow d) * PowerSeries.coeff j (oneSubPow d)) n]
  simp only [oneSubPow, logDerivPow, map_neg, PowerSeries.coeff_mk]
  have hsum : (∑ i ∈ Finset.range (n + 1),
      -(if d ∣ i ∧ 1 ≤ i then (d : ℤ) else 0) * (if n - i = 0 then 1 else if n - i = d then -1 else 0)) =
      (if d ∣ n ∧ 1 ≤ n then -(d : ℤ) else 0) +
      (if d ≤ n ∧ d ∣ (n - d) ∧ 1 ≤ n - d then (d : ℤ) else 0) := by
    have hsplit : ∀ i ∈ Finset.range (n + 1),
        -(if d ∣ i ∧ 1 ≤ i then (d : ℤ) else 0) * (if n - i = 0 then 1 else if n - i = d then -1 else 0) =
        (if i = n then -(if d ∣ i ∧ 1 ≤ i then (d : ℤ) else 0) else 0) +
        (if d ≤ n ∧ i = n - d then (if d ∣ i ∧ 1 ≤ i then (d : ℤ) else 0) else 0) := by
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      by_cases h1 : i = n
      · subst h1
        have hnd : ¬ (d ≤ i ∧ i = i - d) := by omega
        simp [hnd]
      · have hni : n - i ≠ 0 := by omega
        by_cases h2 : n - i = d
        · have hle : d ≤ n := by omega
          have heq : i = n - d := by omega
          have hcond : d ≤ n ∧ i = n - d := ⟨hle, heq⟩
          rw [if_neg hni, if_pos h2, if_neg h1]
          simp only [hcond, and_self, ↓reduceIte]
          ring
        · have hne : ¬ (d ≤ n ∧ i = n - d) := by omega
          simp [h1, hni, h2, hne]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) n]
      simp only [Finset.mem_range, Nat.lt_succ_self, ↓reduceIte]
      split_ifs <;> ring
    · by_cases hle : d ≤ n
      · have hmem : n - d ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
        simp only [hle, true_and]
        rw [Finset.sum_ite_eq' (Finset.range (n + 1)) (n - d), if_pos hmem]
      · simp [hle]
  rw [hsum]
  by_cases hn0 : n = 0
  · subst hn0; simp [show ¬ d ≤ 0 by omega]
  · by_cases hnd : n = d
    · subst hnd; simp [hd]
    · simp only [hn0, hnd, ↓reduceIte, mul_zero]
      by_cases hdiv : d ∣ n
      · have hle : d ≤ n := Nat.le_of_dvd (by omega) hdiv
        have hpos : 1 ≤ n - d := by omega
        have hdiv' : d ∣ n - d := (Nat.dvd_sub_iff_left hle dvd_rfl).2 hdiv
        simp [hdiv, show 1 ≤ n by omega, hle, hdiv', hpos]
      · have hndiv' : ¬ (d ≤ n ∧ d ∣ n - d ∧ 1 ≤ n - d) := by
          rintro ⟨hle, hsub, _⟩
          exact hdiv ((Nat.dvd_sub_iff_left hle dvd_rfl).1 hsub)
        simp only [hdiv, false_and, ↓reduceIte, hndiv', add_zero]

private lemma xDeriv_invOneSubPow {d : ℕ} (hd : 1 ≤ d) :
    xDeriv (invOneSubPow d) = logDerivPow d * invOneSubPow d := by
  ext n
  rw [coeff_xDeriv, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (logDerivPow d) * PowerSeries.coeff j (invOneSubPow d)) n]
  simp only [invOneSubPow, logDerivPow, PowerSeries.coeff_mk]
  by_cases hdiv : d ∣ n
  · rcases hdiv with ⟨q, rfl⟩
    rw [if_pos (dvd_mul_right d q), mul_one]
    have hsum : (∑ i ∈ Finset.range (d * q + 1),
        (if d ∣ i ∧ 1 ≤ i then (d : ℤ) else 0) * (if d ∣ (d * q - i) then 1 else 0)) =
        ∑ j ∈ Finset.range q, (d : ℤ) := by
      have hterm : ∀ i ∈ Finset.range (d * q + 1),
          (if d ∣ i ∧ 1 ≤ i then (d : ℤ) else 0) * (if d ∣ (d * q - i) then 1 else 0) =
          if d ∣ i ∧ 1 ≤ i then (d : ℤ) else 0 := by
        intro i hi
        by_cases h : d ∣ i ∧ 1 ≤ i
        · have hle : i ≤ d * q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have hsub : d ∣ d * q - i := (Nat.dvd_sub_iff_left hle h.1).2 (dvd_mul_right d q)
          simp [h, hsub]
        · simp [h]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => i / d - 1) ?_ ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_filter.1 hi with ⟨hr, hdi, hi1⟩
        rcases hdi with ⟨k, rfl⟩
        have hk1 : 1 ≤ k := by
          rcases k with _ | k
          · simp at hi1
          · omega
        have hk : k ≤ q := by
          have : d * k ≤ d * q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
          exact Nat.le_of_mul_le_mul_left this (by omega)
        rw [Nat.mul_div_right k (by omega)]
        exact Finset.mem_range.2 (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        rcases (Finset.mem_filter.1 hi₁).2 with ⟨⟨k₁, rfl⟩, h1⟩
        rcases (Finset.mem_filter.1 hi₂).2 with ⟨⟨k₂, rfl⟩, h2⟩
        have hk1 : 1 ≤ k₁ := by cases k₁ <;> simp_all
        have hk2 : 1 ≤ k₂ := by cases k₂ <;> simp_all
        rw [Nat.mul_div_right k₁ (by omega), Nat.mul_div_right k₂ (by omega)] at heq
        have : k₁ = k₂ := by omega
        rw [this]
      · intro j hj
        have hjq : j < q := Finset.mem_range.1 hj
        refine ⟨d * (j + 1), Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, dvd_mul_right d (j + 1), ?_⟩, ?_⟩
        · have : d * (j + 1) ≤ d * q := Nat.mul_le_mul_left d (by omega)
          omega
        · exact Nat.mul_pos (by omega) (Nat.succ_pos j)
        · rw [Nat.mul_div_right (j + 1) (by omega)]; omega
      · intro _ _; rfl
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  · rw [if_neg hdiv, mul_zero]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    by_cases h1 : d ∣ i ∧ 1 ≤ i
    · have h2 : ¬ d ∣ n - i := fun hs => hdiv ((Nat.dvd_sub_iff_left hin h1.1).1 hs)
      simp [h1, h2]
    · simp [h1]

private lemma xDeriv_pow_eq {P L : PowerSeries ℤ} (hP : xDeriv P = L * P) (k : ℕ) :
    xDeriv (P ^ k) = ((k : ℤ) • L) * P ^ k := by
  induction k with
  | zero => simp [xDeriv_one]
  | succ k ih =>
    rw [pow_succ, xDeriv_mul, ih, hP]
    push_cast
    rw [add_smul, one_smul]
    ring

private noncomputable def eulerFactor (d : ℕ) (c : ℤ) : PowerSeries ℤ :=
  if 0 ≤ c then (invOneSubPow d) ^ c.toNat else (oneSubPow d) ^ (-c).toNat

private lemma eulerFactor_constantCoeff {d : ℕ} (hd : 1 ≤ d) (c : ℤ) :
    PowerSeries.constantCoeff (eulerFactor d c) = 1 := by
  unfold eulerFactor
  split_ifs
  · rw [map_pow, invOneSubPow_constantCoeff, one_pow]
  · rw [map_pow, oneSubPow_constantCoeff hd, one_pow]

private lemma xDeriv_eulerFactor {d : ℕ} (hd : 1 ≤ d) (c : ℤ) :
    xDeriv (eulerFactor d c) = (c • logDerivPow d) * eulerFactor d c := by
  unfold eulerFactor
  split_ifs with hc
  · rw [xDeriv_pow_eq (xDeriv_invOneSubPow hd) c.toNat, Int.toNat_of_nonneg hc]
  · rw [xDeriv_pow_eq (xDeriv_oneSubPow hd) (-c).toNat, smul_neg, ← neg_smul,
        Int.toNat_of_nonneg (by omega : 0 ≤ -c), neg_neg]

private lemma xDeriv_finset_prod {ι : Type*} (s : Finset ι)
    (P L : ι → PowerSeries ℤ) (h : ∀ i ∈ s, xDeriv (P i) = L i * P i) :
    xDeriv (∏ i ∈ s, P i) = (∑ i ∈ s, L i) * ∏ i ∈ s, P i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [xDeriv_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, xDeriv_mul,
        h a (Finset.mem_insert_self a s),
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]
    ring

private lemma sum_moebius_divisors (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) = if m = 1 then 1 else 0 := by
  have h1 := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) m
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
  have h2 : ∑ x ∈ m.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) *
      ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) := by
    rw [Nat.sum_divisorsAntidiagonal (f := fun a b =>
      (ArithmeticFunction.moebius a : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) b))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hq_ne : m / d ≠ 0 := by
      intro h0
      have := Nat.div_eq_zero_iff.1 h0
      rcases this with h | h
      · omega
      · exact absurd (Nat.le_of_dvd (by omega) hd_dvd) (by omega)
    simp [ArithmeticFunction.zeta_apply, hq_ne]
  rw [← h2, h1]

private lemma moebius_inversion_divisors (s : ℕ → ℤ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, (ArithmeticFunction.moebius (d / e) : ℤ) * s e = s n := by
  have hbij :
      (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, (ArithmeticFunction.moebius (d / e) : ℤ) * s e) =
      ∑ e ∈ n.divisors, ∑ q ∈ (n / e).divisors, (ArithmeticFunction.moebius q : ℤ) * s e := by
    have hL : (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, (ArithmeticFunction.moebius (d / e) : ℤ) * s e) =
        ∑ x ∈ n.divisors.sigma (fun d => d.divisors), (ArithmeticFunction.moebius (x.1 / x.2) : ℤ) * s x.2 :=
      (Finset.sum_sigma n.divisors (fun d => d.divisors) (fun x => (ArithmeticFunction.moebius (x.1 / x.2) : ℤ) * s x.2)).symm
    have hR : (∑ e ∈ n.divisors, ∑ q ∈ (n / e).divisors, (ArithmeticFunction.moebius q : ℤ) * s e) =
        ∑ x ∈ n.divisors.sigma (fun e => (n / e).divisors), (ArithmeticFunction.moebius x.2 : ℤ) * s x.1 :=
      (Finset.sum_sigma n.divisors (fun e => (n / e).divisors) (fun x => (ArithmeticFunction.moebius x.2 : ℤ) * s x.1)).symm
    rw [hL, hR]
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨d, e⟩ hx
      rcases Finset.mem_sigma.1 hx with ⟨hd, he⟩
      have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hed : e ∣ d := Nat.dvd_of_mem_divisors he
      have hen : e ∣ n := dvd_trans hed hdn
      have he_pos : 0 < e := Nat.pos_of_mem_divisors he
      have he_le : e ≤ n := Nat.le_of_dvd (by omega) hen
      refine Finset.mem_sigma.2 ⟨Nat.mem_divisors.2 ⟨hen, by omega⟩, Nat.mem_divisors.2 ⟨?_, ?_⟩⟩
      · dsimp only
        rcases hdn with ⟨k, rfl⟩
        rcases hed with ⟨q, rfl⟩
        rw [Nat.mul_div_right q he_pos, mul_assoc, Nat.mul_div_right (q * k) he_pos]
        exact dvd_mul_right q k
      · dsimp only
        intro h0
        rcases Nat.div_eq_zero_iff.1 h0 with h | h <;> omega
    · rintro ⟨d₁, e₁⟩ hx₁ ⟨d₂, e₂⟩ hx₂ heq
      have h1 : e₁ = e₂ := congrArg Sigma.fst heq
      have h2 : d₁ / e₁ = d₂ / e₂ := by
        have := (Sigma.ext_iff.1 heq).2
        simpa [h1] using this
      have hed1 : e₁ ∣ d₁ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.1 hx₁).2
      have hed2 : e₂ ∣ d₂ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.1 hx₂).2
      have hd : d₁ = d₂ := by
        rw [← Nat.mul_div_cancel' hed1, ← Nat.mul_div_cancel' hed2, h2, h1]
      exact Sigma.ext hd (heq_of_eq h1)
    · rintro ⟨e, q⟩ hy
      rcases Finset.mem_sigma.1 hy with ⟨he, hq⟩
      have hen : e ∣ n := Nat.dvd_of_mem_divisors he
      have hqn : q ∣ n / e := Nat.dvd_of_mem_divisors hq
      have he_pos : 0 < e := Nat.pos_of_mem_divisors he
      have hq_pos : 0 < q := Nat.pos_of_mem_divisors hq
      refine ⟨⟨e * q, e⟩, Finset.mem_sigma.2 ⟨Nat.mem_divisors.2 ⟨?_, by omega⟩,
          Nat.mem_divisors.2 ⟨dvd_mul_right e q, by positivity⟩⟩, ?_⟩
      · rcases hen with ⟨r, rfl⟩
        rw [Nat.mul_div_right r he_pos] at hqn
        exact mul_dvd_mul_left e hqn
      · refine Sigma.ext rfl (heq_of_eq ?_)
        exact Nat.mul_div_right q he_pos
    · rintro ⟨d, e⟩ _; rfl
  rw [hbij]
  have hsimp : ∀ e ∈ n.divisors,
      (∑ q ∈ (n / e).divisors, (ArithmeticFunction.moebius q : ℤ) * s e) =
      if e = n then s n else 0 := by
    intro e he
    rw [← Finset.sum_mul]
    have hen : e ∣ n := Nat.dvd_of_mem_divisors he
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    have hq_pos : 1 ≤ n / e := Nat.div_pos (Nat.le_of_dvd (by omega) hen) he_pos
    rw [sum_moebius_divisors (n / e) hq_pos]
    by_cases h : e = n
    · subst h; simp [Nat.div_self he_pos]
    · have hne1 : n / e ≠ 1 := by
        intro h1
        have := Nat.mul_div_cancel' hen
        rw [h1, mul_one] at this
        exact h this
      simp [h, hne1]
  rw [Finset.sum_congr rfl hsimp, Finset.sum_ite_eq', if_pos (Nat.mem_divisors.2 ⟨dvd_rfl, by omega⟩)]

private lemma prime_pow_dvd_moebius_sum {s : ℕ → ℤ}
    (hs : ∀ p : ℕ, p.Prime → ∀ k ≥ 1, ∀ m ≥ 1,
      ((p ^ k : ℕ) : ℤ) ∣ s (p ^ k * m) - s (p ^ (k - 1) * m))
    {k p e : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (he : 1 ≤ e)
    (hdvd : p ^ e ∣ k) (hndvd : ¬ p ^ (e + 1) ∣ k) :
    ((p ^ e : ℕ) : ℤ) ∣ ∑ d ∈ k.divisors, (ArithmeticFunction.moebius (k / d) : ℤ) * s d := by
  let u := k / p ^ e
  have hku : k = p ^ e * u := (Nat.mul_div_cancel' hdvd).symm
  have hu_pos : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h0 | hpos
    · rw [h0, mul_zero] at hku; omega
    · exact hpos
  have hpu : ¬ p ∣ u := by
    intro h
    apply hndvd
    rw [hku, pow_succ]
    rcases h with ⟨t, ht⟩
    rw [ht]
    exact ⟨t, by ring⟩
  have hcop : Nat.Coprime (p ^ e) u := (hp.coprime_iff_not_dvd.2 hpu).pow_left e
  have hgcd_split : ∀ d : ℕ, d ∣ p ^ e * u → d = Nat.gcd d (p ^ e) * Nat.gcd d u := by
    intro d hd
    have hcop_g : Nat.Coprime (Nat.gcd d (p ^ e)) (Nat.gcd d u) :=
      hcop.coprime_dvd_left (Nat.gcd_dvd_right d (p ^ e)) |>.coprime_dvd_right (Nat.gcd_dvd_right d u)
    have h1 : Nat.gcd d (p ^ e) * Nat.gcd d u ∣ d :=
      hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d (p ^ e)) (Nat.gcd_dvd_left d u)
    have h2 : d ∣ Nat.gcd d (p ^ e) * Nat.gcd d u := by
      rcases Nat.dvd_mul.1 hd with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
      exact mul_dvd_mul (Nat.dvd_gcd (dvd_mul_right d₁ d₂) hd₁) (Nat.dvd_gcd (dvd_mul_left d₂ d₁) hd₂)
    exact Nat.dvd_antisymm h2 h1
  have hsum_eq :
      (∑ d ∈ k.divisors, (ArithmeticFunction.moebius (k / d) : ℤ) * s d) =
      ∑ r ∈ u.divisors, ∑ j ∈ Finset.range (e + 1),
        (ArithmeticFunction.moebius (p ^ (e - j) * (u / r)) : ℤ) * s (p ^ j * r) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun d hd => (Nat.gcd d u, d.factorization p)) ?_ ?_ ?_ ?_
    · intro d hd
      have hdk : d ∣ p ^ e * u := hku ▸ Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      refine Finset.mem_product.2 ⟨Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right d u, by omega⟩, ?_⟩
      refine Finset.mem_range.2 ?_
      have hle : d.factorization p ≤ k.factorization p :=
        Nat.factorization_le_iff_dvd (by omega) (by omega) |>.2 (Nat.dvd_of_mem_divisors hd) p
      have hkp : k.factorization p = e := by
        rw [hku, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) (by omega), Finsupp.add_apply,
            hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpu,
            add_zero]
      omega
    · intro d₁ hd₁ d₂ hd₂ heq
      have hdk1 : d₁ ∣ p ^ e * u := hku ▸ Nat.dvd_of_mem_divisors hd₁
      have hdk2 : d₂ ∣ p ^ e * u := hku ▸ Nat.dvd_of_mem_divisors hd₂
      have hg : Nat.gcd d₁ u = Nat.gcd d₂ u := congrArg Prod.fst heq
      have hf : d₁.factorization p = d₂.factorization p := congrArg Prod.snd heq
      have hdecomp : ∀ d : ℕ, d ∣ p ^ e * u → d ≠ 0 → d = p ^ (d.factorization p) * Nat.gcd d u := by
        intro d hd hdn
        have hgd : d = Nat.gcd d (p ^ e) * Nat.gcd d u := hgcd_split d hd
        have hgp : Nat.gcd d (p ^ e) = p ^ (d.factorization p) := by
          have hdvd_pe : Nat.gcd d (p ^ e) ∣ p ^ e := Nat.gcd_dvd_right d (p ^ e)
          rcases (Nat.dvd_prime_pow hp).1 hdvd_pe with ⟨a, ha, hEq⟩
          have hda : p ^ a ∣ d := hEq ▸ Nat.gcd_dvd_left d (p ^ e)
          have ha_le : a ≤ d.factorization p := by
            have := (Nat.factorization_le_iff_dvd (pow_ne_zero a hp.ne_zero) hdn).2 hda p
            simpa [hp.factorization_pow] using this
          have hdp_le : d.factorization p ≤ e := by
            have := (Nat.factorization_le_iff_dvd hdn (by omega : k ≠ 0)).2 (hku.symm ▸ hd) p
            have hkp : k.factorization p = e := by
              rw [hku, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) (by omega), Finsupp.add_apply,
                  hp.factorization_pow, Finsupp.single_eq_same,
                  Nat.factorization_eq_zero_of_not_dvd hpu, add_zero]
            omega
          have hdp_dvd : p ^ (d.factorization p) ∣ Nat.gcd d (p ^ e) :=
            Nat.dvd_gcd (Nat.ordProj_dvd d p) (Nat.pow_dvd_pow p hdp_le)
          rw [hEq] at hdp_dvd
          have hle2 : d.factorization p ≤ a := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hdp_dvd
          rw [hEq, show a = d.factorization p by omega]
        rw [← hgp]; exact hgd
      rw [hdecomp d₁ hdk1 (Nat.pos_of_mem_divisors hd₁).ne',
          hdecomp d₂ hdk2 (Nat.pos_of_mem_divisors hd₂).ne', hf, hg]
    · rintro ⟨r, j⟩ hy
      rcases Finset.mem_product.1 hy with ⟨hr, hj⟩
      have hru : r ∣ u := Nat.dvd_of_mem_divisors hr
      have hr_pos : 0 < r := Nat.pos_of_mem_divisors hr
      have hje : j ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hpr : ¬ p ∣ r := fun h => hpu (dvd_trans h hru)
      have hcop_jr : Nat.Coprime (p ^ j) u := (hp.coprime_iff_not_dvd.2 hpu).pow_left j
      refine ⟨p ^ j * r, Nat.mem_divisors.2 ⟨?_, by omega⟩, Prod.ext ?_ ?_⟩
      · rw [hku]; exact mul_dvd_mul (Nat.pow_dvd_pow p hje) hru
      · rw [Nat.Coprime.gcd_mul_left_cancel r hcop_jr, Nat.gcd_eq_left hru]
      · rw [Nat.factorization_mul (pow_ne_zero j hp.ne_zero) hr_pos.ne', Finsupp.add_apply,
            hp.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hpr, add_zero]
    · intro d hd
      have hdk : d ∣ p ^ e * u := hku ▸ Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hgp : Nat.gcd d (p ^ e) = p ^ (d.factorization p) := by
        have hdvd_pe : Nat.gcd d (p ^ e) ∣ p ^ e := Nat.gcd_dvd_right d (p ^ e)
        rcases (Nat.dvd_prime_pow hp).1 hdvd_pe with ⟨a, ha, hEq⟩
        have hda : p ^ a ∣ d := hEq ▸ Nat.gcd_dvd_left d (p ^ e)
        have ha_le : a ≤ d.factorization p := by
          have := (Nat.factorization_le_iff_dvd (pow_ne_zero a hp.ne_zero) hd_pos.ne').2 hda p
          simpa [hp.factorization_pow] using this
        have hdp_le : d.factorization p ≤ e := by
          have := (Nat.factorization_le_iff_dvd hd_pos.ne' (by omega : k ≠ 0)).2 (hku.symm ▸ hdk) p
          have hkp : k.factorization p = e := by
            rw [hku, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) (by omega), Finsupp.add_apply,
                hp.factorization_pow, Finsupp.single_eq_same,
                Nat.factorization_eq_zero_of_not_dvd hpu, add_zero]
          omega
        have hdp_dvd : p ^ (d.factorization p) ∣ Nat.gcd d (p ^ e) :=
          Nat.dvd_gcd (Nat.ordProj_dvd d p) (Nat.pow_dvd_pow p hdp_le)
        rw [hEq] at hdp_dvd
        have hle2 : d.factorization p ≤ a := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hdp_dvd
        rw [hEq, show a = d.factorization p by omega]
      have hd_eq : d = p ^ (d.factorization p) * Nat.gcd d u := by
        rw [← hgp]; exact hgcd_split d hdk
      have hdp_le : d.factorization p ≤ e := by
        have := (Nat.factorization_le_iff_dvd hd_pos.ne' (by omega : k ≠ 0)).2 (hku.symm ▸ hdk) p
        have hkp : k.factorization p = e := by
          rw [hku, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) (by omega), Finsupp.add_apply,
              hp.factorization_pow, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd hpu, add_zero]
        omega
      have hquot : k / d = p ^ (e - d.factorization p) * (u / Nat.gcd d u) := by
        have hmul : d * (p ^ (e - d.factorization p) * (u / Nat.gcd d u)) = k := by
          calc d * (p ^ (e - d.factorization p) * (u / Nat.gcd d u))
              = p ^ d.factorization p * Nat.gcd d u * (p ^ (e - d.factorization p) * (u / Nat.gcd d u)) := by
                  rw [← hd_eq]
            _ = (p ^ d.factorization p * p ^ (e - d.factorization p)) * (Nat.gcd d u * (u / Nat.gcd d u)) := by ring
            _ = p ^ e * u := by
              rw [← pow_add, Nat.add_sub_of_le hdp_le, Nat.mul_div_cancel' (Nat.gcd_dvd_right d u)]
            _ = k := hku.symm
        rw [← hmul, Nat.mul_div_right _ hd_pos]
      rw [hquot]
      dsimp only
      exact congrArg (fun x => (ArithmeticFunction.moebius (p ^ (e - d.factorization p) * (u / Nat.gcd d u)) : ℤ) * s x) hd_eq
  rw [hsum_eq]
  refine Finset.dvd_sum fun r hr => ?_
  have hru : r ∣ u := Nat.dvd_of_mem_divisors hr
  have hr_pos : 1 ≤ r := Nat.pos_of_mem_divisors hr
  have hinner :
      (∑ j ∈ Finset.range (e + 1),
        (ArithmeticFunction.moebius (p ^ (e - j) * (u / r)) : ℤ) * s (p ^ j * r)) =
      (ArithmeticFunction.moebius (u / r) : ℤ) * (s (p ^ e * r) - s (p ^ (e - 1) * r)) := by
    have hsplit : e + 1 = (e - 1) + 1 + 1 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlow : ∑ j ∈ Finset.range (e - 1),
        (ArithmeticFunction.moebius (p ^ (e - j) * (u / r)) : ℤ) * s (p ^ j * r) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjlt : j < e - 1 := Finset.mem_range.1 hj
      have hcop_j : Nat.Coprime (p ^ (e - j)) (u / r) :=
        ((hp.coprime_iff_not_dvd.2 hpu).coprime_dvd_right (Nat.div_dvd_of_dvd hru)).pow_left _
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_j,
          ArithmeticFunction.moebius_apply_prime_pow hp (by omega : e - j ≠ 0),
          if_neg (by omega : e - j ≠ 1), zero_mul, zero_mul]
    rw [hlow, zero_add]
    have hcop1 : Nat.Coprime (p ^ 1) (u / r) :=
      ((hp.coprime_iff_not_dvd.2 hpu).coprime_dvd_right (Nat.div_dvd_of_dvd hru)).pow_left 1
    have he1 : e - (e - 1) = 1 := by omega
    have he2 : e - (e - 1 + 1) = 0 := by omega
    have he3 : e - 1 + 1 = e := by omega
    rw [he1, he2, he3, pow_zero, one_mul,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop1,
        pow_one, ArithmeticFunction.moebius_apply_prime hp]
    ring
  rw [hinner]
  exact dvd_mul_of_dvd_right (hs p hp e he r hr_pos) _

private lemma dvd_moebius_sum {s : ℕ → ℤ}
    (hs : ∀ p : ℕ, p.Prime → ∀ k ≥ 1, ∀ m ≥ 1,
      ((p ^ k : ℕ) : ℤ) ∣ s (p ^ k * m) - s (p ^ (k - 1) * m))
    {k : ℕ} (hk : 1 ≤ k) :
    (k : ℤ) ∣ ∑ d ∈ k.divisors, (ArithmeticFunction.moebius (k / d) : ℤ) * s d := by
  let B : ℤ := ∑ d ∈ k.divisors, (ArithmeticFunction.moebius (k / d) : ℤ) * s d
  have hprod : (∏ p ∈ k.primeFactors, ((p ^ k.factorization p : ℕ) : ℤ)) = (k : ℤ) := by
    rw [← Nat.cast_prod]
    congr 1
    exact Nat.prod_factorization_pow_eq_self (by omega : k ≠ 0)
  rw [← hprod]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ hne
    have hp1 : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁
    have hp2 : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂
    have hcop : Nat.Coprime (p₁ ^ k.factorization p₁) (p₂ ^ k.factorization p₂) :=
      ((Nat.coprime_primes hp1 hp2).2 hne).pow _ _
    change IsCoprime _ _
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact hcop
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hp
    have he_pos : 1 ≤ k.factorization p := by
      have := (hpp.dvd_iff_one_le_factorization (by omega : k ≠ 0)).1 hpk
      exact this
    have hdvd : p ^ k.factorization p ∣ k := Nat.ordProj_dvd k p
    have hndvd : ¬ p ^ (k.factorization p + 1) ∣ k := Nat.pow_succ_factorization_not_dvd (by omega) hpp
    exact prime_pow_dvd_moebius_sum hs hk hpp he_pos hdvd hndvd

/-- If an integer sequence `s` satisfies Gauss congruences for all prime powers, then the
log-derivative recursion `e 0 = 1`, `m * e m = ∑_{i=1}^m s(i) * e(m - i)` produces integers. -/
theorem gauss_cong_imp_exp_int (s : ℕ → ℤ)
    (hs : ∀ p : ℕ, p.Prime → ∀ k ≥ 1, ∀ m ≥ 1,
      ((p ^ k : ℕ) : ℤ) ∣ s (p ^ k * m) - s (p ^ (k - 1) * m))
    (e : ℕ → ℝ) (he0 : e 0 = 1)
    (herec : ∀ m : ℕ, 1 ≤ m →
      e m = (1 / (m : ℝ)) * ∑ i : Fin m, (s (i.1 + 1) : ℝ) * e (m - 1 - i.1)) :
    ∀ m : ℕ, ∃ z : ℤ, e m = z := by
  intro M
  let b : ℕ → ℤ := fun k => ∑ d ∈ k.divisors, (ArithmeticFunction.moebius (k / d) : ℤ) * s d
  let a : ℕ → ℤ := fun k => b k / (k : ℤ)
  have ha_mul : ∀ k : ℕ, 1 ≤ k → (k : ℤ) * a k = b k := fun k hk =>
    Int.mul_ediv_cancel' (dvd_moebius_sum hs hk)
  have hs_eq : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, (d : ℤ) * a d = s n := by
    intro n hn
    have h1 : ∀ d ∈ n.divisors, (d : ℤ) * a d = b d := fun d hd =>
      ha_mul d (Nat.pos_of_mem_divisors hd)
    rw [Finset.sum_congr rfl h1]
    exact moebius_inversion_divisors s n hn
  let P : PowerSeries ℤ := ∏ d ∈ Finset.Icc 1 M, eulerFactor d (a d)
  have hP0 : PowerSeries.coeff 0 P = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
    exact Finset.prod_eq_one fun d hd => eulerFactor_constantCoeff (Finset.mem_Icc.1 hd).1 (a d)
  have hderiv : xDeriv P = (∑ d ∈ Finset.Icc 1 M, a d • logDerivPow d) * P :=
    xDeriv_finset_prod (Finset.Icc 1 M) (fun d => eulerFactor d (a d))
      (fun d => a d • logDerivPow d) (fun d hd => xDeriv_eulerFactor (Finset.mem_Icc.1 hd).1 (a d))
  have hLcoeff : ∀ n : ℕ, 1 ≤ n → n ≤ M →
      PowerSeries.coeff n (∑ d ∈ Finset.Icc 1 M, a d • logDerivPow d) = s n := by
    intro n hn1 hnM
    rw [map_sum]
    have hterm : ∀ d ∈ Finset.Icc 1 M,
        PowerSeries.coeff n (a d • logDerivPow d) = if d ∣ n then (d : ℤ) * a d else 0 := by
      intro d _
      rw [map_zsmul]
      simp only [logDerivPow, PowerSeries.coeff_mk, zsmul_eq_mul, Int.cast_id, hn1, and_true]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 M).filter (fun d => d ∣ n) = n.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, hdn⟩; exact ⟨hdn, by omega⟩
      · rintro ⟨hdn, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdn (by omega),
          le_trans (Nat.le_of_dvd (by omega) hdn) hnM⟩, hdn⟩
    rw [hfilt]
    exact hs_eq n hn1
  have hL0 : PowerSeries.coeff 0 (∑ d ∈ Finset.Icc 1 M, a d • logDerivPow d) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [map_zsmul]
    simp [logDerivPow]
  have hmatch : ∀ m : ℕ, m ≤ M → e m = ((PowerSeries.coeff m P : ℤ) : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hmM
      cases m with
      | zero => rw [he0, hP0, Int.cast_one]
      | succ m =>
        have hpos : 1 ≤ m + 1 := Nat.succ_pos m
        rw [herec (m + 1) hpos]
        have hce := congrArg (PowerSeries.coeff (m + 1)) hderiv
        rw [coeff_xDeriv, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => PowerSeries.coeff i (∑ d ∈ Finset.Icc 1 M, a d • logDerivPow d) *
                PowerSeries.coeff j P) (m + 1),
            Finset.sum_range_succ', hL0, zero_mul, add_zero] at hce
        have hce' : ((m + 1 : ℕ) : ℤ) * PowerSeries.coeff (m + 1) P =
            ∑ i : Fin (m + 1), s (i.1 + 1) * PowerSeries.coeff (m - i.1) P := by
          rw [hce, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hLcoeff (i.1 + 1) (Nat.succ_pos i.1) (by omega), Nat.succ_sub_succ_eq_sub]
        have hceR : ((m + 1 : ℕ) : ℝ) * ((PowerSeries.coeff (m + 1) P : ℤ) : ℝ) =
            ∑ i : Fin (m + 1), (s (i.1 + 1) : ℝ) * ((PowerSeries.coeff (m - i.1) P : ℤ) : ℝ) := by
          exact_mod_cast hce'
        have hsum_eq : (∑ i : Fin (m + 1), (s (i.1 + 1) : ℝ) * e (m + 1 - 1 - i.1)) =
            ∑ i : Fin (m + 1), (s (i.1 + 1) : ℝ) * ((PowerSeries.coeff (m - i.1) P : ℤ) : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsub : m + 1 - 1 - i.1 = m - i.1 := by omega
          rw [hsub, ih (m - i.1) (by omega) (by omega)]
        rw [hsum_eq, ← hceR]
        have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hm0]
  exact ⟨PowerSeries.coeff M P, hmatch M le_rfl⟩

/-! ### Part 2: Euler-polynomial integer sequence `U a t k` and Bernoulli identity -/

def U (a : ℕ) (t : ℤ) : ℕ → ℤ
  | k => t ^ k - ∑ j ∈ (Finset.range k).attach,
      (Nat.choose k j.1 : ℤ) * 2 ^ (k - j.1 - 1) * (a : ℤ) ^ (k - j.1) * U a t j.1
decreasing_by exact Finset.mem_range.1 j.2

lemma U_rec (a : ℕ) (t : ℤ) (k : ℕ) :
    U a t k + ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℤ) * (2 * (a : ℤ)) ^ (k - j) * U a t j = 2 * t ^ k := by
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, one_mul]
  have hdef : U a t k = t ^ k - ∑ j ∈ Finset.range k,
      (Nat.choose k j : ℤ) * 2 ^ (k - j - 1) * (a : ℤ) ^ (k - j) * U a t j := by
    conv_lhs => rw [U]
    congr 1
    exact Finset.sum_attach (Finset.range k) (fun j =>
      (Nat.choose k j : ℤ) * 2 ^ (k - j - 1) * (a : ℤ) ^ (k - j) * U a t j)
  have hmul : ∑ j ∈ Finset.range k, (Nat.choose k j : ℤ) * (2 * (a : ℤ)) ^ (k - j) * U a t j =
      2 * ∑ j ∈ Finset.range k,
        (Nat.choose k j : ℤ) * 2 ^ (k - j - 1) * (a : ℤ) ^ (k - j) * U a t j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k := Finset.mem_range.1 hj
    rw [mul_pow]
    have h2 : (2 : ℤ) ^ (k - j) = 2 * 2 ^ (k - j - 1) := by
      conv_lhs => rw [show k - j = (k - j - 1) + 1 by omega, pow_succ']
    rw [h2]; ring
  rw [hmul, hdef]
  ring

lemma U_unique {a : ℕ} {t : ℤ} (V : ℕ → ℚ)
    (hV : ∀ k : ℕ, V k + ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℚ) * (2 * (a : ℚ)) ^ (k - j) * V j = 2 * (t : ℚ) ^ k) :
    ∀ k : ℕ, V k = (U a t k : ℚ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have h1 := hV k
    have h2 : (U a t k : ℚ) + ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℚ) * (2 * (a : ℚ)) ^ (k - j) * (U a t j : ℚ) = 2 * (t : ℚ) ^ k := by
      exact_mod_cast U_rec a t k
    rw [Finset.sum_range_succ] at h1 h2
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul] at h1 h2
    have hsum : ∑ j ∈ Finset.range k, (Nat.choose k j : ℚ) * (2 * (a : ℚ)) ^ (k - j) * V j =
        ∑ j ∈ Finset.range k, (Nat.choose k j : ℚ) * (2 * (a : ℚ)) ^ (k - j) * (U a t j : ℚ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ih j (Finset.mem_range.1 hj)]
    linarith

lemma bernoulli_eval_add (n : ℕ) (x y : ℚ) :
    (Polynomial.bernoulli n).eval (x + y) =
      ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * (Polynomial.bernoulli j).eval x * y ^ (n - j) := by
  have heval : ∀ m : ℕ, ∀ z : ℚ,
      (Polynomial.bernoulli m).eval z =
        ∑ i ∈ Finset.range (m + 1), _root_.bernoulli i * (Nat.choose m i : ℚ) * z ^ (m - i) := by
    intro m z
    rw [Polynomial.bernoulli, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_monomial]
  rw [heval n (x + y)]
  have hexp : ∀ i ∈ Finset.range (n + 1),
      _root_.bernoulli i * (Nat.choose n i : ℚ) * (x + y) ^ (n - i) =
      ∑ r ∈ Finset.range (n - i + 1),
        _root_.bernoulli i * (Nat.choose n i : ℚ) * ((Nat.choose (n - i) r : ℚ) * x ^ r * y ^ (n - i - r)) := by
    intro i _
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [Finset.sum_congr rfl hexp]
  have hrhs :
      (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * (Polynomial.bernoulli j).eval x * y ^ (n - j)) =
      ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (j + 1),
        (Nat.choose n j : ℚ) * (_root_.bernoulli i * (Nat.choose j i : ℚ) * x ^ (j - i)) * y ^ (n - j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [heval j x, Finset.mul_sum, Finset.sum_mul]
  rw [hrhs]
  have hL : (∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - i + 1),
      _root_.bernoulli i * (Nat.choose n i : ℚ) * ((Nat.choose (n - i) r : ℚ) * x ^ r * y ^ (n - i - r))) =
      ∑ p ∈ (Finset.range (n + 1)).sigma (fun i => Finset.range (n - i + 1)),
        _root_.bernoulli p.1 * (Nat.choose n p.1 : ℚ) * ((Nat.choose (n - p.1) p.2 : ℚ) * x ^ p.2 * y ^ (n - p.1 - p.2)) :=
    (Finset.sum_sigma (Finset.range (n + 1)) (fun i => Finset.range (n - i + 1))
      (fun p => _root_.bernoulli p.1 * (Nat.choose n p.1 : ℚ) * ((Nat.choose (n - p.1) p.2 : ℚ) * x ^ p.2 * y ^ (n - p.1 - p.2)))).symm
  have hR : (∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (j + 1),
      (Nat.choose n j : ℚ) * (_root_.bernoulli i * (Nat.choose j i : ℚ) * x ^ (j - i)) * y ^ (n - j)) =
      ∑ p ∈ (Finset.range (n + 1)).sigma (fun j => Finset.range (j + 1)),
        (Nat.choose n p.1 : ℚ) * (_root_.bernoulli p.2 * (Nat.choose p.1 p.2 : ℚ) * x ^ (p.1 - p.2)) * y ^ (n - p.1) :=
    (Finset.sum_sigma (Finset.range (n + 1)) (fun j => Finset.range (j + 1))
      (fun p => (Nat.choose n p.1 : ℚ) * (_root_.bernoulli p.2 * (Nat.choose p.1 p.2 : ℚ) * x ^ (p.1 - p.2)) * y ^ (n - p.1))).symm
  rw [hL, hR]
  refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, r⟩ hp
    rcases Finset.mem_sigma.1 hp with ⟨hi, hr⟩
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hr' : r ≤ n - i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    refine Finset.mem_sigma.2 ⟨?_, ?_⟩ <;> dsimp only <;> exact Finset.mem_range.2 (by omega)
  · rintro ⟨i₁, r₁⟩ _ ⟨i₂, r₂⟩ _ heq
    have h1 : i₁ + r₁ = i₂ + r₂ := congrArg Sigma.fst heq
    have h2 : i₁ = i₂ := by
      have := (Sigma.ext_iff.1 heq).2
      simpa [h1] using this
    exact Sigma.ext h2 (heq_of_eq (show r₁ = r₂ by omega))
  · rintro ⟨j, i⟩ hq
    rcases Finset.mem_sigma.1 hq with ⟨hj, hi⟩
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    refine ⟨⟨i, j - i⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 (by dsimp only; omega),
        Finset.mem_range.2 (by dsimp only; omega)⟩, Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)⟩
  · rintro ⟨i, r⟩ hp
    rcases Finset.mem_sigma.1 hp with ⟨hi, hr⟩
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hr' : r ≤ n - i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    have hch : (Nat.choose n (i + r) : ℚ) * (Nat.choose (i + r) i : ℚ) =
        (Nat.choose n i : ℚ) * (Nat.choose (n - i) r : ℚ) := by
      have hnat : n.choose (i + r) * (i + r).choose i = n.choose i * (n - i).choose r := by
        have hmul1 := Nat.choose_mul_factorial_mul_factorial (show i + r ≤ n by omega)
        have hmul2 := Nat.choose_mul_factorial_mul_factorial (show i ≤ i + r by omega)
        have hmul3 := Nat.choose_mul_factorial_mul_factorial (show i ≤ n by omega)
        have hmul4 := Nat.choose_mul_factorial_mul_factorial (show r ≤ n - i by omega)
        have hpos : 0 < i.factorial * r.factorial * (n - (i + r)).factorial := by positivity
        apply Nat.eq_of_mul_eq_mul_right hpos
        calc n.choose (i + r) * (i + r).choose i * (i.factorial * r.factorial * (n - (i + r)).factorial)
            = n.choose (i + r) * ((i + r).choose i * i.factorial * r.factorial) * (n - (i + r)).factorial := by ring
          _ = n.choose (i + r) * (i + r).factorial * (n - (i + r)).factorial := by
              rw [show i + r - i = r by omega] at hmul2; rw [hmul2]
          _ = n.factorial := hmul1
          _ = n.choose i * i.factorial * (n - i).factorial := hmul3.symm
          _ = n.choose i * i.factorial * ((n - i).choose r * r.factorial * (n - i - r).factorial) := by rw [← hmul4]
          _ = n.choose i * (n - i).choose r * (i.factorial * r.factorial * (n - (i + r)).factorial) := by
              rw [show n - i - r = n - (i + r) by omega]; ring
      exact_mod_cast hnat
    have hsub1 : i + r - i = r := by omega
    have hsub2 : n - (i + r) = n - i - r := by omega
    rw [hsub1, hsub2]
    calc _root_.bernoulli i * (Nat.choose n i : ℚ) * ((Nat.choose (n - i) r : ℚ) * x ^ r * y ^ (n - i - r))
        = _root_.bernoulli i * ((Nat.choose n i : ℚ) * (Nat.choose (n - i) r : ℚ)) * x ^ r * y ^ (n - i - r) := by ring
      _ = _root_.bernoulli i * ((Nat.choose n (i + r) : ℚ) * (Nat.choose (i + r) i : ℚ)) * x ^ r * y ^ (n - i - r) := by
          rw [hch]
      _ = (Nat.choose n (i + r) : ℚ) * (_root_.bernoulli i * (Nat.choose (i + r) i : ℚ) * x ^ r) * y ^ (n - i - r) := by ring

lemma bernoulli_sub_add_half_eq_U {a : ℕ} (ha : 1 ≤ a) (t : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    (4 * (a : ℚ)) ^ k *
      ((Polynomial.bernoulli k).eval ((t : ℚ) / (4 * (a : ℚ))) -
       (Polynomial.bernoulli k).eval ((t : ℚ) / (4 * (a : ℚ)) + 1 / 2)) =
    -(k : ℚ) * (2 * (a : ℚ)) * (U a t (k - 1) : ℚ) := by
  let x : ℚ := (t : ℚ) / (4 * (a : ℚ))
  let V : ℕ → ℚ := fun m =>
    -((4 * (a : ℚ)) ^ (m + 1) / (((m + 1 : ℕ) : ℚ) * (2 * (a : ℚ)))) *
      ((Polynomial.bernoulli (m + 1)).eval x - (Polynomial.bernoulli (m + 1)).eval (x + 1 / 2))
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hVrec : ∀ m : ℕ, V m + ∑ j ∈ Finset.range (m + 1),
      (Nat.choose m j : ℚ) * (2 * (a : ℚ)) ^ (m - j) * V j = 2 * (t : ℚ) ^ m := by
    intro m
    have hshift :
        (Polynomial.bernoulli (m + 1)).eval (x + 1 / 2) -
        (Polynomial.bernoulli (m + 1)).eval (x + 1) =
        ∑ j ∈ Finset.range (m + 1), (Nat.choose (m + 1) (j + 1) : ℚ) * (1 / 2 : ℚ) ^ (m - j) *
          ((Polynomial.bernoulli (j + 1)).eval x - (Polynomial.bernoulli (j + 1)).eval (x + 1 / 2)) := by
      have h1 := bernoulli_eval_add (m + 1) x (1 / 2)
      have h2 := bernoulli_eval_add (m + 1) (x + 1 / 2) (1 / 2)
      rw [show x + 1 / 2 + 1 / 2 = x + 1 by ring] at h2
      rw [h1, h2, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
      simp only [Polynomial.bernoulli_zero, Polynomial.eval_one, sub_self, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.succ_sub_succ_eq_sub]
      ring
    have htel : (Polynomial.bernoulli (m + 1)).eval x - (Polynomial.bernoulli (m + 1)).eval (x + 1) =
        -((m + 1 : ℕ) : ℚ) * x ^ m := by
      have h1 := Polynomial.bernoulli_eval_one_add (m + 1) x
      rw [add_comm] at h1
      simp only [Nat.add_sub_cancel] at h1
      linarith
    have hsumV : ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℚ) * (2 * (a : ℚ)) ^ (m - j) * V j =
        -((4 * (a : ℚ)) ^ (m + 1) / (((m + 1 : ℕ) : ℚ) * (2 * (a : ℚ)))) *
          ((Polynomial.bernoulli (m + 1)).eval (x + 1 / 2) -
           (Polynomial.bernoulli (m + 1)).eval (x + 1)) := by
      rw [hshift, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      dsimp only [V]
      have hch : (Nat.choose m j : ℚ) * ((m + 1 : ℕ) : ℚ) =
          (Nat.choose (m + 1) (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
        have hnat : m.choose j * (m + 1) = (m + 1).choose (j + 1) * (j + 1) := by
          have := Nat.add_one_mul_choose_eq m j
          linarith
        exact_mod_cast hnat
      have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have h4a : (4 * (a : ℚ)) ^ (m + 1) = (4 * (a : ℚ)) ^ (m - j) * (4 * (a : ℚ)) ^ (j + 1) := by
        rw [← pow_add, show m - j + (j + 1) = m + 1 by omega]
      have h2a : (4 * (a : ℚ)) ^ (m - j) * (1 / 2 : ℚ) ^ (m - j) = (2 * (a : ℚ)) ^ (m - j) := by
        rw [← mul_pow]; congr 1; ring
      set y := (Polynomial.bernoulli (j + 1)).eval x - (Polynomial.bernoulli (j + 1)).eval (x + 1 / 2)
      field_simp [ha0, hm1, hj1]
      have hmul4 : (a : ℚ) * 4 = 4 * (a : ℚ) := mul_comm _ _
      rw [hmul4, h4a, ← h2a]
      linear_combination -(4 * (a : ℚ)) ^ (m - j) * (1 / 2 : ℚ) ^ (m - j) * (4 * (a : ℚ)) ^ (j + 1) * y * hch
    rw [hsumV]
    dsimp only [V]
    have hcomb :
        -((4 * (a : ℚ)) ^ (m + 1) / (((m + 1 : ℕ) : ℚ) * (2 * (a : ℚ)))) *
          ((Polynomial.bernoulli (m + 1)).eval x - (Polynomial.bernoulli (m + 1)).eval (x + 1 / 2)) +
        -((4 * (a : ℚ)) ^ (m + 1) / (((m + 1 : ℕ) : ℚ) * (2 * (a : ℚ)))) *
          ((Polynomial.bernoulli (m + 1)).eval (x + 1 / 2) - (Polynomial.bernoulli (m + 1)).eval (x + 1)) =
        -((4 * (a : ℚ)) ^ (m + 1) / (((m + 1 : ℕ) : ℚ) * (2 * (a : ℚ)))) *
          ((Polynomial.bernoulli (m + 1)).eval x - (Polynomial.bernoulli (m + 1)).eval (x + 1)) := by ring
    rw [hcomb, htel]
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    dsimp only [x]
    rw [div_pow, pow_succ]
    field_simp [ha0, hm1]
    ring
  have hVU := U_unique V hVrec (k - 1)
  have hk1 : k - 1 + 1 = k := by omega
  dsimp only [V] at hVU
  rw [hk1] at hVU
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hmul := congrArg (fun z : ℚ => -((k : ℚ) * (2 * (a : ℚ))) * z) hVU
  have hsimp : -((k : ℚ) * (2 * (a : ℚ))) *
      (-((4 * (a : ℚ)) ^ k / ((k : ℚ) * (2 * (a : ℚ)))) *
        ((Polynomial.bernoulli k).eval x - (Polynomial.bernoulli k).eval (x + 1 / 2))) =
      (4 * (a : ℚ)) ^ k *
        ((Polynomial.bernoulli k).eval x - (Polynomial.bernoulli k).eval (x + 1 / 2)) := by
    field_simp [ha0, hk0]
  rw [hsimp] at hmul
  linarith

lemma U_reflect {a : ℕ} (ha : 1 ≤ a) (t : ℤ) (m : ℕ) :
    U a (2 * (a : ℤ) - t) m = (-1 : ℤ) ^ m * U a t m := by
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hm0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h1 := bernoulli_sub_add_half_eq_U ha (2 * (a : ℤ) - t) (m + 1) (Nat.succ_pos m)
  have h2 := bernoulli_sub_add_half_eq_U ha t (m + 1) (Nat.succ_pos m)
  simp only [Nat.add_sub_cancel] at h1 h2
  have hx1 : ((2 * (a : ℤ) - t : ℤ) : ℚ) / (4 * (a : ℚ)) = 1 - ((t : ℚ) / (4 * (a : ℚ)) + 1 / 2) := by
    push_cast; field_simp [ha0]; ring
  have hx2 : ((2 * (a : ℤ) - t : ℤ) : ℚ) / (4 * (a : ℚ)) + 1 / 2 = 1 - (t : ℚ) / (4 * (a : ℚ)) := by
    push_cast; field_simp [ha0]; ring
  rw [hx2, hx1, Polynomial.bernoulli_eval_one_sub, Polynomial.bernoulli_eval_one_sub] at h1
  have h3 : (4 * (a : ℚ)) ^ (m + 1) *
      ((-1 : ℚ) ^ (m + 1) * (Polynomial.bernoulli (m + 1)).eval ((t : ℚ) / (4 * (a : ℚ)) + 1 / 2) -
       (-1 : ℚ) ^ (m + 1) * (Polynomial.bernoulli (m + 1)).eval ((t : ℚ) / (4 * (a : ℚ)))) =
      (-1 : ℚ) ^ m * ((4 * (a : ℚ)) ^ (m + 1) *
        ((Polynomial.bernoulli (m + 1)).eval ((t : ℚ) / (4 * (a : ℚ))) -
         (Polynomial.bernoulli (m + 1)).eval ((t : ℚ) / (4 * (a : ℚ)) + 1 / 2))) := by
    rw [pow_succ]; ring
  rw [h3, h2] at h1
  have hQ : (U a (2 * (a : ℤ) - t) m : ℚ) = ((-1 : ℤ) ^ m * U a t m : ℤ) := by
    push_cast
    have hfac : -((m + 1 : ℕ) : ℚ) * (2 * (a : ℚ)) ≠ 0 := by
      exact mul_ne_zero (neg_ne_zero.2 hm0) (mul_ne_zero two_ne_zero ha0)
    apply mul_left_cancel₀ hfac
    linarith
  exact_mod_cast hQ

/-! ### Part 3: Finite-difference formula `U_k = ∑ (-1)^j T_j(k)` and Universal Gauss Congruences -/

def stirlingFact (m j : ℕ) : ℤ :=
  ∑ l ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - l) * (Nat.choose j l : ℤ) * (l : ℤ) ^ m

lemma stirlingFact_zero_right (m : ℕ) : stirlingFact m 0 = if m = 0 then 1 else 0 := by
  unfold stirlingFact
  cases m <;> simp

lemma stirlingFact_zero_left (j : ℕ) : stirlingFact 0 (j + 1) = 0 := by
  unfold stirlingFact
  simp only [pow_zero, mul_one]
  have h := add_pow (1 : ℤ) (-1 : ℤ) (j + 1)
  rw [add_neg_cancel, zero_pow (Nat.succ_ne_zero j)] at h
  rw [h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [one_pow, one_mul]

lemma stirlingFact_succ_succ (m j : ℕ) :
    stirlingFact (m + 1) (j + 1) = ((j + 1 : ℕ) : ℤ) * (stirlingFact m (j + 1) + stirlingFact m j) := by
  unfold stirlingFact
  have hsplit : ∀ l ∈ Finset.range (j + 1 + 1),
      (-1 : ℤ) ^ (j + 1 - l) * (Nat.choose (j + 1) l : ℤ) * (l : ℤ) ^ (m + 1) =
      ((j + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ (j + 1 - l) * (Nat.choose (j + 1) l : ℤ) * (l : ℤ) ^ m) -
      ((-1 : ℤ) ^ (j + 1 - l) * (((j + 1 - l : ℕ) : ℤ) * (Nat.choose (j + 1) l : ℤ)) * (l : ℤ) ^ m) := by
    intro l hl
    have hlj : l ≤ j + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hcast : (l : ℤ) = ((j + 1 : ℕ) : ℤ) - ((j + 1 - l : ℕ) : ℤ) := by omega
    rw [pow_succ, hcast]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_range_succ (fun l =>
      (-1 : ℤ) ^ (j + 1 - l) * (((j + 1 - l : ℕ) : ℤ) * (Nat.choose (j + 1) l : ℤ)) * (l : ℤ) ^ m)]
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  have hch : ∀ l ∈ Finset.range (j + 1),
      (-1 : ℤ) ^ (j + 1 - l) * (((j + 1 - l : ℕ) : ℤ) * (Nat.choose (j + 1) l : ℤ)) * (l : ℤ) ^ m =
      -(((j + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ (j - l) * (Nat.choose j l : ℤ) * (l : ℤ) ^ m)) := by
    intro l hl
    have hlj : l ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hnat : (j + 1 - l) * (j + 1).choose l = (j + 1) * j.choose l := by
      have h1 := Nat.add_one_mul_choose_eq j (j - l)
      rw [Nat.choose_symm hlj] at h1
      rw [show j - l + 1 = j + 1 - l by omega] at h1
      rw [Nat.choose_symm (show l ≤ j + 1 by omega)] at h1
      linarith
    have hZ : (((j + 1 - l : ℕ) : ℤ) * (Nat.choose (j + 1) l : ℤ)) =
        ((j + 1 : ℕ) : ℤ) * (Nat.choose j l : ℤ) := by exact_mod_cast hnat
    rw [hZ, show j + 1 - l = (j - l) + 1 by omega, pow_succ]
    ring
  rw [Finset.sum_congr rfl hch, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

lemma stirlingFact_eq_zero_of_lt {m j : ℕ} (h : m < j) : stirlingFact m j = 0 := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => exact stirlingFact_zero_left j
  | succ m ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [stirlingFact_succ_succ, ih (by omega), ih (by omega), add_zero, mul_zero]

lemma factorial_dvd_stirlingFact (m j : ℕ) : (j.factorial : ℤ) ∣ stirlingFact m j := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => simp [stirlingFact_zero_right]
    | succ j => rw [stirlingFact_zero_left]; exact dvd_zero _
  | succ m ih =>
    cases j with
    | zero => simp [stirlingFact_zero_right]
    | succ j =>
      rw [stirlingFact_succ_succ, Nat.factorial_succ, Nat.cast_mul]
      refine mul_dvd_mul_left _ (dvd_add ?_ (ih j))
      exact dvd_trans (by
        rw [Nat.factorial_succ, Nat.cast_mul]
        exact dvd_mul_left _ _) (ih (j + 1))

def T (a : ℕ) (t : ℤ) (j k : ℕ) : ℤ :=
  ∑ m ∈ Finset.Icc j k,
    (Nat.choose k m : ℤ) * t ^ (k - m) * (2 : ℤ) ^ (m - j) * (a : ℤ) ^ m * stirlingFact m j

lemma T_eq_zero_of_lt {a : ℕ} {t : ℤ} {j k : ℕ} (h : k < j) : T a t j k = 0 := by
  unfold T
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

lemma T_zero (a : ℕ) (t : ℤ) (k : ℕ) : T a t 0 k = t ^ k := by
  unfold T
  have hsplit : Finset.Icc 0 k = Finset.range (k + 1) := by ext m; simp
  rw [hsplit, Finset.sum_range_succ']
  have hzero : ∑ m ∈ Finset.range k,
      (Nat.choose k (m + 1) : ℤ) * t ^ (k - (m + 1)) * 2 ^ (m + 1 - 0) * (a : ℤ) ^ (m + 1) *
        stirlingFact (m + 1) 0 = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    simp [stirlingFact_zero_right]
  rw [hzero, zero_add]
  simp [stirlingFact_zero_right]

private lemma two_pow_mul_T_eq (a : ℕ) (t : ℤ) (j k : ℕ) :
    (2 : ℤ) ^ j * T a t j k =
      ∑ l ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - l) * (Nat.choose j l : ℤ) * (t + 2 * (a : ℤ) * l) ^ k := by
  have hexp : ∀ l ∈ Finset.range (j + 1),
      (-1 : ℤ) ^ (j - l) * (Nat.choose j l : ℤ) * (t + 2 * (a : ℤ) * l) ^ k =
      ∑ m ∈ Finset.range (k + 1),
        (Nat.choose k m : ℤ) * t ^ (k - m) * (2 * (a : ℤ)) ^ m *
          ((-1 : ℤ) ^ (j - l) * (Nat.choose j l : ℤ) * (l : ℤ) ^ m) := by
    intro l _
    rw [add_comm t, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow]; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  have hinner : ∀ m ∈ Finset.range (k + 1),
      (∑ l ∈ Finset.range (j + 1),
        (Nat.choose k m : ℤ) * t ^ (k - m) * (2 * (a : ℤ)) ^ m *
          ((-1 : ℤ) ^ (j - l) * (Nat.choose j l : ℤ) * (l : ℤ) ^ m)) =
      (Nat.choose k m : ℤ) * t ^ (k - m) * (2 * (a : ℤ)) ^ m * stirlingFact m j := by
    intro m _
    rw [← Finset.mul_sum]; rfl
  rw [Finset.sum_congr rfl hinner]
  unfold T
  rw [Finset.mul_sum]
  have hmatch : ∀ m ∈ Finset.Icc j k,
      (2 : ℤ) ^ j * ((Nat.choose k m : ℤ) * t ^ (k - m) * 2 ^ (m - j) * (a : ℤ) ^ m * stirlingFact m j) =
      (Nat.choose k m : ℤ) * t ^ (k - m) * (2 * (a : ℤ)) ^ m * stirlingFact m j := by
    intro m hm
    have hjm : j ≤ m := (Finset.mem_Icc.1 hm).1
    rw [mul_pow]
    have h2 : (2 : ℤ) ^ j * 2 ^ (m - j) = 2 ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hjm]
    calc (2 : ℤ) ^ j * ((Nat.choose k m : ℤ) * t ^ (k - m) * 2 ^ (m - j) * (a : ℤ) ^ m * stirlingFact m j)
        = (Nat.choose k m : ℤ) * t ^ (k - m) * ((2 : ℤ) ^ j * 2 ^ (m - j)) * (a : ℤ) ^ m * stirlingFact m j := by ring
      _ = (Nat.choose k m : ℤ) * t ^ (k - m) * (2 : ℤ) ^ m * (a : ℤ) ^ m * stirlingFact m j := by rw [h2]
      _ = (Nat.choose k m : ℤ) * t ^ (k - m) * (2 ^ m * (a : ℤ) ^ m) * stirlingFact m j := by ring
  rw [Finset.sum_congr rfl hmatch]
  refine Finset.sum_subset ?_ ?_
  · intro m hm
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hm).2)
  · intro m hm hnot
    have hmk : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have hlt : m < j := by
      by_contra hge
      exact hnot (Finset.mem_Icc.2 ⟨by omega, hmk⟩)
    rw [stirlingFact_eq_zero_of_lt hlt, mul_zero]

lemma T_shift_rec (a : ℕ) (t : ℤ) (j k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℤ) * (2 * (a : ℤ)) ^ (k - r) * T a t j r =
      T a t j k + 2 * T a t (j + 1) k := by
  have h2ne : (2 : ℤ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  apply mul_left_cancel₀ h2ne
  rw [Finset.mul_sum]
  have h1 : ∀ r ∈ Finset.range (k + 1),
      (2 : ℤ) ^ j * ((Nat.choose k r : ℤ) * (2 * (a : ℤ)) ^ (k - r) * T a t j r) =
      (Nat.choose k r : ℤ) * (2 * (a : ℤ)) ^ (k - r) * ((2 : ℤ) ^ j * T a t j r) := by
    intro r _; ring
  rw [Finset.sum_congr rfl h1]
  simp_rw [two_pow_mul_T_eq]
  have h2 :
      (∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℤ) * (2 * (a : ℤ)) ^ (k - r) *
        ∑ l ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - l) * (Nat.choose j l : ℤ) * (t + 2 * (a : ℤ) * l) ^ r) =
      ∑ l ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - l) * (Nat.choose j l : ℤ) *
        (t + 2 * (a : ℤ) * (l + 1)) ^ k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hbin : (t + 2 * (a : ℤ) * (l + 1)) ^ k =
        ∑ r ∈ Finset.range (k + 1), (t + 2 * (a : ℤ) * l) ^ r * (2 * (a : ℤ)) ^ (k - r) * (Nat.choose k r : ℤ) := by
      rw [show t + 2 * (a : ℤ) * (l + 1) = (t + 2 * (a : ℤ) * l) + 2 * (a : ℤ) by ring, add_pow]
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [h2, mul_add, ← mul_assoc, mul_comm ((2 : ℤ) ^ j) 2, ← pow_succ', two_pow_mul_T_eq, two_pow_mul_T_eq]
  have hpasc :
      (∑ l ∈ Finset.range (j + 1 + 1), (-1 : ℤ) ^ (j + 1 - l) * (Nat.choose (j + 1) l : ℤ) * (t + 2 * (a : ℤ) * l) ^ k) =
      (∑ l ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - l) * (Nat.choose j l : ℤ) * (t + 2 * (a : ℤ) * (l + 1)) ^ k) -
      (∑ l ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - l) * (Nat.choose j l : ℤ) * (t + 2 * (a : ℤ) * l) ^ k) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, add_zero]
    have hsplit : ∀ l ∈ Finset.range (j + 1),
        (-1 : ℤ) ^ (j + 1 - (l + 1)) * (Nat.choose (j + 1) (l + 1) : ℤ) * (t + 2 * (a : ℤ) * ((l + 1 : ℕ) : ℤ)) ^ k =
        (-1 : ℤ) ^ (j - l) * (Nat.choose j l : ℤ) * (t + 2 * (a : ℤ) * ((l : ℤ) + 1)) ^ k +
        (-1 : ℤ) ^ (j - l) * (Nat.choose j (l + 1) : ℤ) * (t + 2 * (a : ℤ) * ((l : ℤ) + 1)) ^ k := by
      intro l _
      rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add, Nat.cast_add, Nat.cast_one]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have htail :
        (∑ l ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - l) * (Nat.choose j (l + 1) : ℤ) * (t + 2 * (a : ℤ) * ((l : ℤ) + 1)) ^ k) +
        (-1 : ℤ) ^ (j + 1) * t ^ k =
        -(∑ l ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - l) * (Nat.choose j l : ℤ) * (t + 2 * (a : ℤ) * l) ^ k) := by
      rw [Finset.sum_range_succ (fun l => (-1 : ℤ) ^ (j - l) * (Nat.choose j (l + 1) : ℤ) * (t + 2 * (a : ℤ) * ((l : ℤ) + 1)) ^ k) j]
      simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j), Nat.cast_zero, mul_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ' (fun l => (-1 : ℤ) ^ (j - l) * (Nat.choose j l : ℤ) * (t + 2 * (a : ℤ) * l) ^ k) j]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, add_zero]
      rw [neg_add, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun l hl => ?_
        have hlj : l < j := Finset.mem_range.1 hl
        rw [show j - l = (j - (l + 1)) + 1 by omega, pow_succ]
        push_cast; ring
      · rw [pow_succ]; ring
    linarith
  linarith

lemma U_eq_sum_T (a : ℕ) (t : ℤ) (k : ℕ) :
    U a t k = ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * T a t j k := by
  let V : ℕ → ℚ := fun m => ((∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * T a t j m : ℤ) : ℚ)
  have hVrec : ∀ m : ℕ, V m + ∑ r ∈ Finset.range (m + 1),
      (Nat.choose m r : ℚ) * (2 * (a : ℚ)) ^ (m - r) * V r = 2 * (t : ℚ) ^ m := by
    intro m
    suffices hZ : (∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * T a t j m) +
        ∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℤ) * (2 * (a : ℤ)) ^ (m - r) *
          (∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j * T a t j r) = 2 * t ^ m by
      dsimp only [V]
      exact_mod_cast hZ
    have hext : ∀ r ∈ Finset.range (m + 1),
        (∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j * T a t j r) =
        ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * T a t j r := by
      intro r hr
      have hrm : r ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot => ?_
      have hlt : r < j := by
        rw [Finset.mem_range] at hnot; omega
      rw [T_eq_zero_of_lt hlt, mul_zero]
    have hswap :
        (∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℤ) * (2 * (a : ℤ)) ^ (m - r) *
          (∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j * T a t j r)) =
        ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * (T a t j m + 2 * T a t (j + 1) m) := by
      have h1 : ∀ r ∈ Finset.range (m + 1),
          (Nat.choose m r : ℤ) * (2 * (a : ℤ)) ^ (m - r) *
            (∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j * T a t j r) =
          ∑ j ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ j * ((Nat.choose m r : ℤ) * (2 * (a : ℤ)) ^ (m - r) * T a t j r) := by
        intro r hr
        rw [hext r hr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, T_shift_rec]
    rw [hswap]
    have htel :
        (∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * T a t j m) +
        (∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * (T a t j m + 2 * T a t (j + 1) m)) =
        2 * T a t 0 m + 2 * (-1 : ℤ) ^ m * T a t (m + 1) m := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : ℕ, (-1 : ℤ) ^ j * T a t j m + (-1 : ℤ) ^ j * (T a t j m + 2 * T a t (j + 1) m) =
          2 * ((-1 : ℤ) ^ j * T a t j m - (-1 : ℤ) ^ (j + 1) * T a t (j + 1) m) := by
        intro j; rw [pow_succ]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hsum_tel : ∀ n : ℕ, ∀ f : ℕ → ℤ, ∑ j ∈ Finset.range n, (f j - f (j + 1)) = f 0 - f n := by
        intro n f
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; ring
      rw [hsum_tel (m + 1) (fun j => (-1 : ℤ) ^ j * T a t j m)]
      rw [pow_zero, one_mul, pow_succ]
      ring
    rw [htel, T_zero, T_eq_zero_of_lt (Nat.lt_succ_self m), mul_zero, add_zero]
  have hEq := U_unique V hVrec k
  dsimp only [V] at hEq
  exact_mod_cast hEq.symm

/-! #### Odd prime Gauss congruence for `U` -/

private lemma int_pow_sub_dvd_odd_prime {p e m k₁ : ℕ} (hp : p.Prime)
    (he : 1 ≤ e) (hk₁ : e ≤ k₁) (u : ℤ) :
    ((p ^ e : ℕ) : ℤ) ∣ u ^ (k₁ + 2 * m * p ^ (e - 1) * (p - 1)) - u ^ k₁ := by
  by_cases hdiv : (p : ℤ) ∣ u
  · refine dvd_sub ?_ ?_
    · exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : e ≤ k₁ + 2 * m * p ^ (e - 1) * (p - 1)))
        (pow_dvd_pow_of_dvd hdiv _)
    · exact dvd_trans (pow_dvd_pow (p : ℤ) hk₁) (pow_dvd_pow_of_dvd hdiv _)
  · have hcop : Nat.Coprime u.natAbs (p ^ e) := by
      refine (hp.coprime_iff_not_dvd.2 ?_).symm.pow_right e
      intro h
      exact hdiv (Int.natCast_dvd.2 h)
    have hphi : Nat.totient (p ^ e) = p ^ (e - 1) * (p - 1) := by
      rw [Nat.totient_prime_pow hp (by omega)]
    have hpow1 : (u.natAbs : ℤ) ^ (p ^ (e - 1) * (p - 1)) ≡ 1 [ZMOD (p ^ e : ℕ)] := by
      rw [← hphi]
      exact_mod_cast Nat.ModEq.pow_totient hcop
    have hpow2 : u ^ (2 * m * p ^ (e - 1) * (p - 1)) ≡ 1 [ZMOD (p ^ e : ℕ)] := by
      have hsq : u ^ 2 = (u.natAbs : ℤ) ^ 2 := (Int.natAbs_sq u).symm
      rw [show 2 * m * p ^ (e - 1) * (p - 1) = 2 * (p ^ (e - 1) * (p - 1) * m) by ring,
          pow_mul, hsq, ← pow_mul,
          show 2 * (p ^ (e - 1) * (p - 1) * m) = (p ^ (e - 1) * (p - 1)) * (2 * m) by ring,
          pow_mul]
      simpa [one_pow] using hpow1.pow (2 * m)
    have hdiff : ((p ^ e : ℕ) : ℤ) ∣ u ^ (2 * m * p ^ (e - 1) * (p - 1)) - 1 := by
      exact (Int.modEq_iff_dvd.1 hpow2.symm)
    rw [pow_add, show u ^ k₁ * u ^ (2 * m * p ^ (e - 1) * (p - 1)) - u ^ k₁ =
        u ^ k₁ * (u ^ (2 * m * p ^ (e - 1) * (p - 1)) - 1) by ring]
    exact dvd_mul_of_dvd_right hdiff _

lemma U_gauss_odd_prime (a : ℕ) (t : ℤ) {p e m k₁ : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) (hk₁ : e ≤ k₁) :
    ((p ^ e : ℕ) : ℤ) ∣ U a t (k₁ + 2 * m * p ^ (e - 1) * (p - 1)) - U a t k₁ := by
  let k₂ := k₁ + 2 * m * p ^ (e - 1) * (p - 1)
  have hle : k₁ ≤ k₂ := Nat.le_add_right _ _
  rw [U_eq_sum_T, U_eq_sum_T]
  have hext : ∑ j ∈ Finset.range (k₁ + 1), (-1 : ℤ) ^ j * T a t j k₁ =
      ∑ j ∈ Finset.range (k₂ + 1), (-1 : ℤ) ^ j * T a t j k₁ := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot => ?_
    have hlt : k₁ < j := by rw [Finset.mem_range] at hnot; omega
    rw [T_eq_zero_of_lt hlt, mul_zero]
  rw [hext, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  rw [← mul_sub]
  refine dvd_mul_of_dvd_right ?_ _
  have hmul_dvd : ((p ^ e : ℕ) : ℤ) ∣ (2 : ℤ) ^ j * (T a t j k₂ - T a t j k₁) := by
    rw [mul_sub, two_pow_mul_T_eq, two_pow_mul_T_eq, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun l _ => ?_
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (int_pow_sub_dvd_odd_prime hp he hk₁ (t + 2 * (a : ℤ) * l)) _
  have hcop : IsCoprime ((p ^ e : ℕ) : ℤ) ((2 : ℤ) ^ j) := by
    have hnat : Nat.Coprime (p ^ e) (2 ^ j) :=
      ((Nat.coprime_primes hp Nat.prime_two).2 hp2).pow e j
    rw [Int.isCoprime_iff_gcd_eq_one, show ((2 : ℤ) ^ j) = ((2 ^ j : ℕ) : ℤ) by push_cast; rfl,
        Int.gcd_natCast_natCast]
    exact hnat
  exact hcop.dvd_of_dvd_mul_left hmul_dvd

/-! #### Prime `p = 2` Gauss congruence for `U` -/

private def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcount ((n + 1) / 2)

private def v2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 1 then 0 else 1 + v2 ((n + 1) / 2)

private lemma popcount_zero : popcount 0 = 0 := by rw [popcount]

private lemma popcount_even (n : ℕ) : popcount (2 * n) = popcount n := by
  cases n with
  | zero => rw [mul_zero]
  | succ n =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, popcount]
    have hm : (2 * n + 1 + 1) % 2 = 0 := by omega
    have hd : (2 * n + 1 + 1) / 2 = n + 1 := by omega
    rw [hm, hd, zero_add]

private lemma popcount_odd (n : ℕ) : popcount (2 * n + 1) = 1 + popcount n := by
  rw [popcount]
  have hm : (2 * n + 1) % 2 = 1 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  rw [hm, hd]

private lemma popcount_le_self (n : ℕ) : popcount n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [popcount_zero]
    | succ n =>
      rw [popcount]
      have h1 := ih ((n + 1) / 2) (by omega)
      omega

private lemma two_pow_popcount_le (j : ℕ) : 2 ^ popcount j ≤ j + 1 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp [popcount_zero]
    | succ j =>
      rcases Nat.even_or_odd (j + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hkj : j + 1 = 2 * k := by omega
        rw [hkj, popcount_even]
        have h := ih k (by omega)
        omega
      · rw [hk, popcount_odd, add_comm 1, pow_succ']
        have h := ih k (by omega)
        omega

private lemma two_pow_v2_dvd (n : ℕ) : 2 ^ v2 n ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [v2]
    | succ n =>
      rw [v2]
      split_ifs with h
      · simp
      · have hdiv : 2 ∣ n + 1 := by omega
        have h1 := ih ((n + 1) / 2) (by omega)
        rw [add_comm 1, pow_succ']
        have heq : 2 * ((n + 1) / 2) = n + 1 := Nat.mul_div_cancel' hdiv
        conv_rhs => rw [← heq]
        exact mul_dvd_mul_left 2 h1

private lemma v2_quot_odd {n : ℕ} (hn : 1 ≤ n) : Odd (n / 2 ^ v2 n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [v2]
      split_ifs with h
      · simp only [pow_zero, Nat.div_one]
        exact Nat.odd_iff.2 h
      · have hdiv : 2 ∣ n + 1 := by omega
        have hpos : 1 ≤ (n + 1) / 2 := by omega
        have h1 := ih ((n + 1) / 2) (by omega) hpos
        rw [add_comm 1, pow_succ', ← Nat.div_div_eq_div_mul]
        exact h1

private lemma two_pow_v2_le {i : ℕ} (hi : 1 ≤ i) : 2 ^ v2 i ≤ i :=
  Nat.le_of_dvd hi (two_pow_v2_dvd i)

private lemma popcount_succ_add_v2 (n : ℕ) : popcount (n + 1) + v2 (n + 1) = popcount n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h2k : n = 2 * k := by omega
      rw [h2k, popcount_odd, popcount_even, v2]
      have hm : (2 * k + 1) % 2 = 1 := by omega
      rw [if_pos hm]; omega
    · have h1 : n + 1 = 2 * (k + 1) := by omega
      rw [h1, hk, popcount_even, popcount_odd]
      have hv : v2 (2 * (k + 1)) = 1 + v2 (k + 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, v2]
        have hm : (2 * k + 1 + 1) % 2 = 0 := by omega
        have hd : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        rw [if_neg (by omega), hd]
      rw [hv]
      have hih := ih k (by omega)
      omega

private lemma two_pow_sub_popcount_dvd_fact (n : ℕ) : 2 ^ (n - popcount n) ∣ n.factorial := by
  induction n with
  | zero => simp [popcount_zero]
  | succ n ih =>
    have hle1 : popcount n ≤ n := popcount_le_self n
    have hle2 : popcount (n + 1) ≤ n + 1 := popcount_le_self (n + 1)
    have hrel := popcount_succ_add_v2 n
    have hexp : n + 1 - popcount (n + 1) = v2 (n + 1) + (n - popcount n) := by omega
    rw [hexp, pow_add, Nat.factorial_succ]
    exact mul_dvd_mul (two_pow_v2_dvd (n + 1)) ih

private lemma mul_add_one_lt_two_pow {m : ℕ} (hm : 8 ≤ m) : (m + 1) * m < 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h8 : 8 ≤ m
    · have h1 := ih h8
      rw [pow_succ']
      nlinarith
    · have hm8 : m = 7 := by omega
      subst hm8; decide

private lemma popcount_small :
    popcount 1 = 1 ∧ popcount 2 = 1 ∧ popcount 3 = 2 ∧ popcount 4 = 1 ∧
    popcount 5 = 2 ∧ popcount 6 = 2 ∧ popcount 7 = 3 := by
  have p1 : popcount 1 = 1 := by rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, popcount_odd, popcount_zero]
  have p2 : popcount 2 = 1 := by rw [show (2 : ℕ) = 2 * 1 by rfl, popcount_even, p1]
  have p3 : popcount 3 = 2 := by rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, popcount_odd, p1]
  have p4 : popcount 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, popcount_even, p2]
  have p5 : popcount 5 = 2 := by rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, popcount_odd, p2]
  have p6 : popcount 6 = 2 := by rw [show (6 : ℕ) = 2 * 3 by rfl, popcount_even, p3]
  have p7 : popcount 7 = 3 := by rw [show (7 : ℕ) = 2 * 3 + 1 by rfl, popcount_odd, p3]
  exact ⟨p1, p2, p3, p4, p5, p6, p7⟩

private lemma v2_small :
    v2 1 = 0 ∧ v2 2 = 1 ∧ v2 3 = 0 ∧ v2 4 = 2 ∧ v2 5 = 0 ∧ v2 6 = 1 ∧ v2 7 = 0 := by
  have hv1 : v2 1 = 0 := by rw [v2]; simp
  have hv2 : v2 2 = 1 := by rw [v2]; simp [hv1]
  have hv3 : v2 3 = 0 := by rw [v2]; simp
  have hv4 : v2 4 = 2 := by rw [v2]; simp [hv2]
  have hv5 : v2 5 = 0 := by rw [v2]; simp
  have hv6 : v2 6 = 1 := by rw [v2]; simp [hv3]
  have hv7 : v2 7 = 0 := by rw [v2]; simp
  exact ⟨hv1, hv2, hv3, hv4, hv5, hv6, hv7⟩

private lemma popcount_add_v2_le {m j i : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) (hi1 : 1 ≤ i) (him : i ≤ m) :
    popcount j + v2 i ≤ m := by
  by_cases hm8 : 8 ≤ m
  · have h1 : 2 ^ popcount j ≤ j + 1 := two_pow_popcount_le j
    have h2 : 2 ^ v2 i ≤ i := two_pow_v2_le hi1
    have hprod : 2 ^ (popcount j + v2 i) < 2 ^ m := by
      rw [pow_add]
      have hle : 2 ^ popcount j * 2 ^ v2 i ≤ (m + 1) * m :=
        Nat.mul_le_mul (by omega) (by omega)
      exact lt_of_le_of_lt hle (mul_add_one_lt_two_pow hm8)
    have hlt : popcount j + v2 i < m := by
      by_contra hge
      exact absurd hprod (not_lt.2 (Nat.pow_le_pow_right (by omega) (by omega)))
    omega
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := popcount_small
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := v2_small
    have hjlt : j ≤ 7 := by omega
    have hilt : i ≤ 7 := by omega
    interval_cases j <;> interval_cases i <;> omega

private lemma two_pow_dvd_choose_two_pow (e i : ℕ) (hi1 : 1 ≤ i) :
    2 ^ (e - v2 i) ∣ Nat.choose (2 ^ e) i := by
  by_cases hle : i ≤ 2 ^ e
  · by_cases hve : v2 i ≤ e
    · have hmul : i * (2 ^ e).choose i = 2 ^ e * (2 ^ e - 1).choose (i - 1) := by
        have h1 : 2 ^ e = (2 ^ e - 1) + 1 := by
          have : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by omega)
          omega
        have h2 : i = (i - 1) + 1 := by omega
        have h3 := Nat.add_one_mul_choose_eq (2 ^ e - 1) (i - 1)
        rw [← h1, ← h2] at h3
        linarith
      have hi_eq : i = 2 ^ v2 i * (i / 2 ^ v2 i) := (Nat.mul_div_cancel' (two_pow_v2_dvd i)).symm
      have h2e : 2 ^ e = 2 ^ v2 i * 2 ^ (e - v2 i) := by
        rw [← pow_add, Nat.add_sub_of_le hve]
      have hcancel : (i / 2 ^ v2 i) * (2 ^ e).choose i = 2 ^ (e - v2 i) * (2 ^ e - 1).choose (i - 1) := by
        have hpos : 0 < 2 ^ v2 i := by positivity
        apply Nat.eq_of_mul_eq_mul_left hpos
        calc 2 ^ v2 i * ((i / 2 ^ v2 i) * (2 ^ e).choose i)
            = i * (2 ^ e).choose i := by rw [← mul_assoc, ← hi_eq]
          _ = 2 ^ e * (2 ^ e - 1).choose (i - 1) := hmul
          _ = 2 ^ v2 i * (2 ^ (e - v2 i) * (2 ^ e - 1).choose (i - 1)) := by rw [h2e, mul_assoc]
      have hdvd : 2 ^ (e - v2 i) ∣ (i / 2 ^ v2 i) * (2 ^ e).choose i :=
        ⟨(2 ^ e - 1).choose (i - 1), hcancel⟩
      have hcop : Nat.Coprime (2 ^ (e - v2 i)) (i / 2 ^ v2 i) := by
        refine (Nat.prime_two.coprime_iff_not_dvd.2 ?_).pow_left _
        exact (v2_quot_odd hi1).not_two_dvd_nat
      exact hcop.dvd_of_dvd_mul_left hdvd
    · have h0 : e - v2 i = 0 := by omega
      rw [h0, pow_zero]; exact one_dvd _
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact dvd_zero _

private lemma two_pow_dvd_choose_mul_pow_fact {e m j i : ℕ}
    (hj1 : 1 ≤ j) (hjm : j ≤ m) (hi1 : 1 ≤ i) (him : i ≤ m) :
    2 ^ e ∣ Nat.choose (2 ^ e) i * 2 ^ (m - j) * j.factorial := by
  have h1 : 2 ^ (e - v2 i) ∣ Nat.choose (2 ^ e) i := two_pow_dvd_choose_two_pow e i hi1
  have h2 : 2 ^ (j - popcount j) ∣ j.factorial := two_pow_sub_popcount_dvd_fact j
  have hprod : 2 ^ (e - v2 i + (m - j) + (j - popcount j)) ∣
      Nat.choose (2 ^ e) i * 2 ^ (m - j) * j.factorial := by
    rw [pow_add, pow_add]
    exact mul_dvd_mul (mul_dvd_mul h1 dvd_rfl) h2
  have hle_pop : popcount j ≤ j := popcount_le_self j
  have hsum : popcount j + v2 i ≤ m := popcount_add_v2_le hj1 hjm hi1 him
  have hexp : e ≤ e - v2 i + (m - j) + (j - popcount j) := by omega
  exact dvd_trans (Nat.pow_dvd_pow 2 hexp) hprod

private lemma two_pow_dvd_choose_sub_mul_pow_fact {e k m j : ℕ}
    (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ((2 ^ e : ℕ) : ℤ) ∣ (((Nat.choose (k + 2 ^ e) m : ℤ) - (Nat.choose k m : ℤ)) *
      (2 : ℤ) ^ (m - j) * (j.factorial : ℤ)) := by
  have hvand : Nat.choose (k + 2 ^ e) m =
      ∑ i ∈ Finset.range (m + 1), Nat.choose (2 ^ e) i * Nat.choose k (m - i) := by
    have h := Nat.add_choose_eq (2 ^ e) k m
    rw [add_comm (2 ^ e) k] at h
    rw [h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Nat.choose (2 ^ e) a * Nat.choose k b) m]
  rw [hvand, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.cast_add, add_sub_cancel_right]
  rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.dvd_sum fun i hi => ?_
  have him : i + 1 ≤ m := Finset.mem_range.1 hi
  have hdvdN : 2 ^ e ∣ Nat.choose (2 ^ e) (i + 1) * 2 ^ (m - j) * j.factorial :=
    two_pow_dvd_choose_mul_pow_fact hj1 hjm (Nat.succ_pos i) him
  have hdvdZ : ((2 ^ e : ℕ) : ℤ) ∣
      ((Nat.choose (2 ^ e) (i + 1) : ℤ) * (2 : ℤ) ^ (m - j) * (j.factorial : ℤ)) := by
    exact_mod_cast hdvdN
  have hrew : (Nat.choose (2 ^ e) (i + 1) : ℤ) * (Nat.choose k (m - (i + 1)) : ℤ) *
      (2 : ℤ) ^ (m - j) * (j.factorial : ℤ) =
      (Nat.choose k (m - (i + 1)) : ℤ) *
        ((Nat.choose (2 ^ e) (i + 1) : ℤ) * (2 : ℤ) ^ (m - j) * (j.factorial : ℤ)) := by ring
  rw [Nat.cast_mul, hrew]
  exact dvd_mul_of_dvd_right hdvdZ _

private lemma two_pow_dvd_odd_pow_sub_one {e : ℕ} (he : 1 ≤ e) {t : ℤ} (ht : Odd t) :
    ((2 ^ e : ℕ) : ℤ) ∣ t ^ (2 ^ e) - 1 := by
  have hcop : Nat.Coprime t.natAbs (2 ^ e) := by
    refine (Nat.prime_two.coprime_iff_not_dvd.2 ?_).symm.pow_right e
    intro h
    have hev : Even t := by
      rcases Int.natCast_dvd.2 h with ⟨c, hc⟩
      exact ⟨c, by omega⟩
    exact Int.not_even_iff_odd.2 ht hev
  have hphi : Nat.totient (2 ^ e) = 2 ^ (e - 1) := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; ring
  have hmod1 : (t.natAbs : ℤ) ^ (2 ^ (e - 1)) ≡ 1 [ZMOD (2 ^ e : ℕ)] := by
    rw [← hphi]
    exact_mod_cast Nat.ModEq.pow_totient hcop
  have hmod2 : t ^ (2 ^ e) ≡ 1 [ZMOD (2 ^ e : ℕ)] := by
    have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    have hsq : t ^ 2 = (t.natAbs : ℤ) ^ 2 := (Int.natAbs_sq t).symm
    have hpow : t ^ (2 ^ e) = ((t.natAbs : ℤ) ^ (2 ^ (e - 1))) ^ 2 := by
      rw [h2e, pow_mul, hsq, ← pow_mul, mul_comm 2, pow_mul]
    rw [hpow]
    simpa [one_pow] using hmod1.pow 2
  exact Int.modEq_iff_dvd.1 hmod2.symm

private lemma popcount_le_sub_of_bound {e k j : ℕ}
    (hk : (e = 1 ∧ 2 ≤ k) ∨ (2 ≤ e ∧ 2 ^ e ≤ k)) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    e ≤ k - popcount j := by
  have hpop_le : popcount j ≤ j := popcount_le_self j
  rcases hk with ⟨rfl, hk2⟩ | ⟨he2, hke⟩
  · by_cases hk4 : 4 ≤ k
    · have h1 : 2 ^ popcount j ≤ k + 1 := le_trans (two_pow_popcount_le j) (by omega)
      have h2 : ∀ k' : ℕ, 4 ≤ k' → k' + 1 < 2 ^ (k' - 1) := by
        intro k' hk'
        induction k' with
        | zero => omega
        | succ k' ih =>
          by_cases h4 : 4 ≤ k'
          · have := ih h4
            rw [show k' + 1 - 1 = (k' - 1) + 1 by omega, pow_succ']
            omega
          · have hk3 : k' = 3 := by omega
            subst hk3; decide
      have hlt : popcount j < k - 1 := by
        by_contra hge
        exact absurd (lt_of_le_of_lt h1 (h2 k hk4)) (not_lt.2 (Nat.pow_le_pow_right (by omega) (by omega)))
      omega
    · obtain ⟨p1, p2, p3, _, _, _, _⟩ := popcount_small
      have hj3 : j ≤ 3 := by omega
      interval_cases j <;> omega
  · by_cases he3 : 3 ≤ e
    · have h1 : 2 ^ popcount j ≤ k + 1 := le_trans (two_pow_popcount_le j) (by omega)
      have hbase : 2 ^ e + 1 < 2 ^ (2 ^ e - e) := by
        have hstep : ∀ e' : ℕ, 3 ≤ e' → e' + 2 ≤ 2 ^ e' - e' := by
          intro e' he'
          induction e' with
          | zero => omega
          | succ e' ih =>
            by_cases h3 : 3 ≤ e'
            · have := ih h3
              rw [pow_succ']; omega
            · have : e' = 2 := by omega
              subst this; decide
        have hge := hstep e he3
        have hpow : 2 ^ (e + 2) ≤ 2 ^ (2 ^ e - e) := Nat.pow_le_pow_right (by omega) hge
        rw [pow_add] at hpow
        have hpos : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by omega)
        omega
      have h2 : ∀ k' : ℕ, 2 ^ e ≤ k' → k' + 1 < 2 ^ (k' - e) := by
        intro k' hk'
        induction k' with
        | zero =>
          have : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by omega)
          omega
        | succ k' ih =>
          by_cases hgt : 2 ^ e ≤ k'
          · have := ih hgt
            have hke' : e ≤ k' := le_trans (by
              have := Nat.lt_two_pow_self (n := e); omega) hgt
            rw [show k' + 1 - e = (k' - e) + 1 by omega, pow_succ']
            omega
          · have hk_eq : k' + 1 = 2 ^ e := by omega
            rw [hk_eq]; exact hbase
      have hlt : popcount j < k - e := by
        by_contra hge
        exact absurd (lt_of_le_of_lt h1 (h2 k hke)) (not_lt.2 (Nat.pow_le_pow_right (by omega) (by omega)))
      omega
    · have he_eq : e = 2 := by omega
      subst he_eq
      by_cases hk5 : 5 ≤ k
      · have h1 : 2 ^ popcount j ≤ k + 1 := le_trans (two_pow_popcount_le j) (by omega)
        have h2 : ∀ k' : ℕ, 5 ≤ k' → k' + 1 < 2 ^ (k' - 2) := by
          intro k' hk'
          induction k' with
          | zero => omega
          | succ k' ih =>
            by_cases h5 : 5 ≤ k'
            · have := ih h5
              rw [show k' + 1 - 2 = (k' - 2) + 1 by omega, pow_succ']
              omega
            · have : k' = 4 := by omega
              subst this; decide
        have hlt : popcount j < k - 2 := by
          by_contra hge
          exact absurd (lt_of_le_of_lt h1 (h2 k hk5)) (not_lt.2 (Nat.pow_le_pow_right (by omega) (by omega)))
        omega
      · have hk4 : k = 4 := by omega
        subst hk4
        obtain ⟨p1, p2, p3, p4, _, _, _⟩ := popcount_small
        interval_cases j <;> omega

private lemma T_gauss_two_step (a : ℕ) (t : ℤ) {e k : ℕ}
    (hk : (e = 1 ∧ 2 ≤ k) ∨ (2 ≤ e ∧ 2 ^ e ≤ k)) (j : ℕ) :
    ((2 ^ e : ℕ) : ℤ) ∣ T a t j (k + 2 ^ e) - T a t j k := by
  have h2e_pos : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by omega)
  have he1 : 1 ≤ e := by rcases hk with ⟨rfl, _⟩ | ⟨he2, _⟩ <;> omega
  have hke : e ≤ k := by
    rcases hk with ⟨rfl, hk2⟩ | ⟨he2, hke⟩
    · omega
    · have := Nat.lt_two_pow_self (n := e); omega
  cases j with
  | zero =>
    rw [T_zero, T_zero]
    rcases Int.even_or_odd t with ⟨c, rfl⟩ | hodd
    · have h2c : c + c = 2 * c := by ring
      rw [h2c]
      refine dvd_sub ?_ ?_
      · rw [mul_pow]
        exact dvd_trans (by exact_mod_cast Nat.pow_dvd_pow 2 (by omega : e ≤ k + 2 ^ e))
          (dvd_mul_right _ _)
      · rw [mul_pow]
        exact dvd_trans (by exact_mod_cast Nat.pow_dvd_pow 2 hke) (dvd_mul_right _ _)
    · rw [pow_add, show t ^ k * t ^ (2 ^ e) - t ^ k = t ^ k * (t ^ (2 ^ e) - 1) by ring]
      exact dvd_mul_of_dvd_right (two_pow_dvd_odd_pow_sub_one he1 hodd) _
  | succ j =>
    let j' := j + 1
    have hj1 : 1 ≤ j' := Nat.succ_pos j
    unfold T
    have hsplit : Finset.Icc j' (k + 2 ^ e) =
        Finset.Icc j' k ∪ Finset.Icc (max j' (k + 1)) (k + 2 ^ e) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union, max_le_iff]
      omega
    have hdisj : Disjoint (Finset.Icc j' k) (Finset.Icc (max j' (k + 1)) (k + 2 ^ e)) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      simp only [Finset.mem_Icc, max_le_iff] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_right_comm, ← Finset.sum_sub_distrib]
    refine dvd_add ?_ ?_
    · refine Finset.dvd_sum fun m hm => ?_
      have hjm : j' ≤ m := (Finset.mem_Icc.1 hm).1
      have hmk : m ≤ k := (Finset.mem_Icc.1 hm).2
      have hrew :
          (Nat.choose (k + 2 ^ e) m : ℤ) * t ^ (k + 2 ^ e - m) * 2 ^ (m - j') * (a : ℤ) ^ m * stirlingFact m j' -
          (Nat.choose k m : ℤ) * t ^ (k - m) * 2 ^ (m - j') * (a : ℤ) ^ m * stirlingFact m j' =
          ((Nat.choose (k + 2 ^ e) m : ℤ) - (Nat.choose k m : ℤ)) *
            t ^ (k + 2 ^ e - m) * 2 ^ (m - j') * (a : ℤ) ^ m * stirlingFact m j' +
          (Nat.choose k m : ℤ) * (t ^ (k + 2 ^ e - m) - t ^ (k - m)) *
            2 ^ (m - j') * (a : ℤ) ^ m * stirlingFact m j' := by ring
      rw [hrew]
      refine dvd_add ?_ ?_
      · rcases factorial_dvd_stirlingFact m j' with ⟨q, hq⟩
        rw [hq]
        have hdvd := two_pow_dvd_choose_sub_mul_pow_fact (e := e) (k := k) hj1 hjm
        have hrew2 : ((Nat.choose (k + 2 ^ e) m : ℤ) - (Nat.choose k m : ℤ)) *
            t ^ (k + 2 ^ e - m) * 2 ^ (m - j') * (a : ℤ) ^ m * ((j'.factorial : ℤ) * q) =
            (t ^ (k + 2 ^ e - m) * (a : ℤ) ^ m * q) *
            (((Nat.choose (k + 2 ^ e) m : ℤ) - (Nat.choose k m : ℤ)) * 2 ^ (m - j') * (j'.factorial : ℤ)) := by ring
        rw [hrew2]
        exact dvd_mul_of_dvd_right hdvd _
      · rcases Int.even_or_odd t with ⟨c, rfl⟩ | hodd
        · have h2c : c + c = 2 * c := by ring
          rw [h2c]
          rcases factorial_dvd_stirlingFact m j' with ⟨q, hq⟩
          rcases two_pow_sub_popcount_dvd_fact j' with ⟨r, hr⟩
          have hst : ((2 ^ (j' - popcount j') : ℕ) : ℤ) ∣ stirlingFact m j' := by
            rw [hq, hr, Nat.cast_mul]
            exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
          rcases hst with ⟨u, hu⟩
          have hle_pop : popcount j' ≤ j' := popcount_le_self j'
          have hbound : e ≤ k - popcount j' := popcount_le_sub_of_bound hk hj1 (le_trans hjm hmk)
          have h2pow_sub : ((2 ^ (k - m) : ℕ) : ℤ) ∣ ((2 * c) ^ (k + 2 ^ e - m) - (2 * c) ^ (k - m)) := by
            have hle1 : k - m ≤ k + 2 ^ e - m := by omega
            refine dvd_sub ?_ ?_
            · rw [mul_pow]
              exact dvd_trans (by exact_mod_cast Nat.pow_dvd_pow 2 hle1) (dvd_mul_right _ _)
            · rw [mul_pow]
              exact dvd_mul_right _ _
          rcases h2pow_sub with ⟨v, hv⟩
          rw [hv, hu]
          have hpow_comb : ((2 ^ (k - m) : ℕ) : ℤ) * (2 : ℤ) ^ (m - j') * ((2 ^ (j' - popcount j') : ℕ) : ℤ) =
              ((2 ^ (k - popcount j') : ℕ) : ℤ) := by
            push_cast
            rw [← pow_add, ← pow_add]
            congr 1; omega
          have hrew3 : (Nat.choose k m : ℤ) * (((2 ^ (k - m) : ℕ) : ℤ) * v) * 2 ^ (m - j') *
              (a : ℤ) ^ m * (((2 ^ (j' - popcount j') : ℕ) : ℤ) * u) =
              ((Nat.choose k m : ℤ) * v * (a : ℤ) ^ m * u) *
              (((2 ^ (k - m) : ℕ) : ℤ) * 2 ^ (m - j') * ((2 ^ (j' - popcount j') : ℕ) : ℤ)) := by ring
          rw [hrew3, hpow_comb]
          exact dvd_mul_of_dvd_right (by exact_mod_cast Nat.pow_dvd_pow 2 hbound) _
        · have hexp : k + 2 ^ e - m = (k - m) + 2 ^ e := by omega
          rw [hexp, pow_add, show t ^ (k - m) * t ^ (2 ^ e) - t ^ (k - m) =
              t ^ (k - m) * (t ^ (2 ^ e) - 1) by ring]
          have hdvd := two_pow_dvd_odd_pow_sub_one he1 hodd
          have hrew3 : (Nat.choose k m : ℤ) * (t ^ (k - m) * (t ^ (2 ^ e) - 1)) *
              2 ^ (m - j') * (a : ℤ) ^ m * stirlingFact m j' =
              ((Nat.choose k m : ℤ) * t ^ (k - m) * 2 ^ (m - j') * (a : ℤ) ^ m * stirlingFact m j') *
              (t ^ (2 ^ e) - 1) := by ring
          rw [hrew3]
          exact dvd_mul_of_dvd_right hdvd _
    · refine Finset.dvd_sum fun m hm => ?_
      have hjm : j' ≤ m := (max_le_iff.1 (Finset.mem_Icc.1 hm).1).1
      have hmk : k < m := (max_le_iff.1 (Finset.mem_Icc.1 hm).1).2
      have hch0 : Nat.choose k m = 0 := Nat.choose_eq_zero_of_lt hmk
      rcases factorial_dvd_stirlingFact m j' with ⟨q, hq⟩
      rw [hq]
      have hdvd := two_pow_dvd_choose_sub_mul_pow_fact (e := e) (k := k) hj1 hjm
      rw [hch0, Nat.cast_zero, sub_zero] at hdvd
      have hrew : (Nat.choose (k + 2 ^ e) m : ℤ) * t ^ (k + 2 ^ e - m) * 2 ^ (m - j') *
          (a : ℤ) ^ m * ((j'.factorial : ℤ) * q) =
          (t ^ (k + 2 ^ e - m) * (a : ℤ) ^ m * q) *
          ((Nat.choose (k + 2 ^ e) m : ℤ) * 2 ^ (m - j') * (j'.factorial : ℤ)) := by ring
      rw [hrew]
      exact dvd_mul_of_dvd_right hdvd _

lemma U_gauss_two_step (a : ℕ) (t : ℤ) {e k : ℕ}
    (hk : (e = 1 ∧ 2 ≤ k) ∨ (2 ≤ e ∧ 2 ^ e ≤ k)) :
    ((2 ^ e : ℕ) : ℤ) ∣ U a t (k + 2 ^ e) - U a t k := by
  have h2e_pos : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by omega)
  rw [U_eq_sum_T, U_eq_sum_T]
  have hext : ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * T a t j k =
      ∑ j ∈ Finset.range (k + 2 ^ e + 1), (-1 : ℤ) ^ j * T a t j k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot => ?_
    have hlt : k < j := by rw [Finset.mem_range] at hnot; omega
    rw [T_eq_zero_of_lt hlt, mul_zero]
  rw [hext, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (T_gauss_two_step a t hk j) _

lemma U_gauss_two (a : ℕ) (t : ℤ) {e k m : ℕ}
    (hk : (e = 1 ∧ 2 ≤ k) ∨ (2 ≤ e ∧ 2 ^ e ≤ k)) :
    ((2 ^ e : ℕ) : ℤ) ∣ U a t (k + 2 ^ e * m) - U a t k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrew : U a t (k + 2 ^ e * (m + 1)) - U a t k =
        (U a t ((k + 2 ^ e * m) + 2 ^ e) - U a t (k + 2 ^ e * m)) +
        (U a t (k + 2 ^ e * m) - U a t k) := by
      have hidx : k + 2 ^ e * (m + 1) = (k + 2 ^ e * m) + 2 ^ e := by ring
      rw [hidx]; ring
    rw [hrew]
    refine dvd_add (U_gauss_two_step a t ?_) ih
    rcases hk with ⟨rfl, hk2⟩ | ⟨he2, hke⟩
    · left; exact ⟨rfl, by omega⟩
    · right; exact ⟨he2, by omega⟩

/-! #### Combined Gauss congruences for `(-1)^n * U a t (2*n - 1)` and `(-1)^n * U a t (2*n)` -/

lemma signed_U_odd_gauss (a : ℕ) (t : ℤ) (r : ℕ) (hr : 1 ≤ r)
    {p e m : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hm : 1 ≤ m) :
    ((p ^ e : ℕ) : ℤ) ∣
      (-1 : ℤ) ^ (p ^ e * m + r) * U a t (2 * (p ^ e * m + r) - 1) -
      (-1 : ℤ) ^ (p ^ (e - 1) * m + r) * U a t (2 * (p ^ (e - 1) * m + r) - 1) := by
  by_cases hp2 : p = 2
  · subst hp2
    have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    have hidx : 2 * (2 ^ e * m + r) - 1 = (2 * (2 ^ (e - 1) * m + r) - 1) + 2 ^ e * m := by
      have hpos : 1 ≤ 2 ^ (e - 1) * m := Nat.mul_pos (by positivity) hm
      have hmul : 2 ^ e * m = 2 * (2 ^ (e - 1) * m) := by rw [h2e]; ring
      omega
    have hk_cond : (e = 1 ∧ 2 ≤ 2 * (2 ^ (e - 1) * m + r) - 1) ∨
        (2 ≤ e ∧ 2 ^ e ≤ 2 * (2 ^ (e - 1) * m + r) - 1) := by
      by_cases he1 : e = 1
      · left; exact ⟨he1, by subst he1; simp; omega⟩
      · right
        have hle : 2 ^ (e - 1) ≤ 2 ^ (e - 1) * m := Nat.le_mul_of_pos_right _ hm
        exact ⟨by omega, by omega⟩
    have hU := U_gauss_two a t (m := m) hk_cond
    rw [← hidx] at hU
    by_cases he1 : e = 1
    · subst he1
      simp only [pow_one] at hU ⊢
      have hdvd2 : (2 : ℤ) ∣ ((-1 : ℤ) ^ (2 * m + r) - (-1 : ℤ) ^ (2 ^ 0 * m + r)) := by
        rcases neg_one_pow_eq_or ℤ (2 * m + r) with h1 | h1 <;>
        rcases neg_one_pow_eq_or ℤ (2 ^ 0 * m + r) with h2 | h2 <;>
        rw [h1, h2] <;> decide
      have hrew : (-1 : ℤ) ^ (2 * m + r) * U a t (2 * (2 * m + r) - 1) -
          (-1 : ℤ) ^ (2 ^ 0 * m + r) * U a t (2 * (2 ^ 0 * m + r) - 1) =
          (-1 : ℤ) ^ (2 * m + r) * (U a t (2 * (2 * m + r) - 1) - U a t (2 * (2 ^ 0 * m + r) - 1)) +
          ((-1 : ℤ) ^ (2 * m + r) - (-1 : ℤ) ^ (2 ^ 0 * m + r)) * U a t (2 * (2 ^ 0 * m + r) - 1) := by ring
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_left hdvd2 _)
    · have hsign : (-1 : ℤ) ^ (2 ^ e * m + r) = (-1 : ℤ) ^ (2 ^ (e - 1) * m + r) := by
        have h2e_ev : Even (2 ^ e * m) := Even.mul_right (even_iff_two_dvd.2 (dvd_pow_self 2 (by omega))) m
        have h2e1_ev : Even (2 ^ (e - 1) * m) := Even.mul_right (even_iff_two_dvd.2 (dvd_pow_self 2 (by omega))) m
        rw [pow_add, pow_add, h2e_ev.neg_one_pow, h2e1_ev.neg_one_pow]
      rw [hsign, ← mul_sub]
      exact dvd_mul_of_dvd_right hU _
  · have hodd : Odd p := hp.odd_of_ne_two hp2
    have hpe : p ^ e = p ^ (e - 1) * p := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
    have hp1 : p = (p - 1) + 1 := by have := hp.one_le; omega
    have hsign : (-1 : ℤ) ^ (p ^ e * m + r) = (-1 : ℤ) ^ (p ^ (e - 1) * m + r) := by
      have hdiff : p ^ e * m + r = (p ^ (e - 1) * m + r) + p ^ (e - 1) * (p - 1) * m := by
        calc p ^ e * m + r = p ^ (e - 1) * ((p - 1) + 1) * m + r := by rw [hpe, ← hp1]
          _ = (p ^ (e - 1) * m + r) + p ^ (e - 1) * (p - 1) * m := by ring
      rw [hdiff, pow_add]
      have hev : Even (p ^ (e - 1) * (p - 1) * m) := by
        refine Even.mul_right (Even.mul_left ?_ _) _
        rcases hodd with ⟨q, rfl⟩
        exact ⟨q, by omega⟩
      rw [hev.neg_one_pow, mul_one]
    rw [hsign, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    have hidx : 2 * (p ^ e * m + r) - 1 =
        (2 * (p ^ (e - 1) * m + r) - 1) + 2 * m * p ^ (e - 1) * (p - 1) := by
      have hpos : 1 ≤ p ^ (e - 1) * m := Nat.mul_pos (pow_pos hp.pos _) hm
      have hmul : 2 * (p ^ e * m) = 2 * (p ^ (e - 1) * m) + 2 * m * p ^ (e - 1) * (p - 1) := by
        calc 2 * (p ^ e * m) = 2 * (p ^ (e - 1) * ((p - 1) + 1) * m) := by rw [hpe, ← hp1]
          _ = 2 * (p ^ (e - 1) * m) + 2 * m * p ^ (e - 1) * (p - 1) := by ring
      omega
    have hk1 : e ≤ 2 * (p ^ (e - 1) * m + r) - 1 := by
      have h2le : 2 ^ (e - 1) ≤ p ^ (e - 1) := Nat.pow_le_pow_left hp.two_le (e - 1)
      have hlt : e - 1 < 2 ^ (e - 1) := Nat.lt_two_pow_self
      have hle : p ^ (e - 1) ≤ p ^ (e - 1) * m := Nat.le_mul_of_pos_right _ hm
      omega
    rw [hidx]
    exact U_gauss_odd_prime a t hp hp2 he hk1

lemma signed_U_even_gauss (a : ℕ) (t : ℤ) (r : ℕ)
    {p e m : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hm : 1 ≤ m) :
    ((p ^ e : ℕ) : ℤ) ∣
      (-1 : ℤ) ^ (p ^ e * m + r) * U a t (2 * (p ^ e * m + r)) -
      (-1 : ℤ) ^ (p ^ (e - 1) * m + r) * U a t (2 * (p ^ (e - 1) * m + r)) := by
  by_cases hp2 : p = 2
  · subst hp2
    have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    have hidx : 2 * (2 ^ e * m + r) = 2 * (2 ^ (e - 1) * m + r) + 2 ^ e * m := by
      rw [h2e]; ring
    have hk_cond : (e = 1 ∧ 2 ≤ 2 * (2 ^ (e - 1) * m + r)) ∨
        (2 ≤ e ∧ 2 ^ e ≤ 2 * (2 ^ (e - 1) * m + r)) := by
      by_cases he1 : e = 1
      · left; exact ⟨he1, by subst he1; simp; omega⟩
      · right
        have hle : 2 ^ (e - 1) ≤ 2 ^ (e - 1) * m := Nat.le_mul_of_pos_right _ hm
        exact ⟨by omega, by omega⟩
    have hU := U_gauss_two a t (m := m) hk_cond
    rw [← hidx] at hU
    by_cases he1 : e = 1
    · subst he1
      simp only [pow_one] at hU ⊢
      have hdvd2 : (2 : ℤ) ∣ ((-1 : ℤ) ^ (2 * m + r) - (-1 : ℤ) ^ (2 ^ 0 * m + r)) := by
        rcases neg_one_pow_eq_or ℤ (2 * m + r) with h1 | h1 <;>
        rcases neg_one_pow_eq_or ℤ (2 ^ 0 * m + r) with h2 | h2 <;>
        rw [h1, h2] <;> decide
      have hrew : (-1 : ℤ) ^ (2 * m + r) * U a t (2 * (2 * m + r)) -
          (-1 : ℤ) ^ (2 ^ 0 * m + r) * U a t (2 * (2 ^ 0 * m + r)) =
          (-1 : ℤ) ^ (2 * m + r) * (U a t (2 * (2 * m + r)) - U a t (2 * (2 ^ 0 * m + r))) +
          ((-1 : ℤ) ^ (2 * m + r) - (-1 : ℤ) ^ (2 ^ 0 * m + r)) * U a t (2 * (2 ^ 0 * m + r)) := by ring
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_left hdvd2 _)
    · have hsign : (-1 : ℤ) ^ (2 ^ e * m + r) = (-1 : ℤ) ^ (2 ^ (e - 1) * m + r) := by
        have h2e_ev : Even (2 ^ e * m) := Even.mul_right (even_iff_two_dvd.2 (dvd_pow_self 2 (by omega))) m
        have h2e1_ev : Even (2 ^ (e - 1) * m) := Even.mul_right (even_iff_two_dvd.2 (dvd_pow_self 2 (by omega))) m
        rw [pow_add, pow_add, h2e_ev.neg_one_pow, h2e1_ev.neg_one_pow]
      rw [hsign, ← mul_sub]
      exact dvd_mul_of_dvd_right hU _
  · have hodd : Odd p := hp.odd_of_ne_two hp2
    have hpe : p ^ e = p ^ (e - 1) * p := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
    have hp1 : p = (p - 1) + 1 := by have := hp.one_le; omega
    have hsign : (-1 : ℤ) ^ (p ^ e * m + r) = (-1 : ℤ) ^ (p ^ (e - 1) * m + r) := by
      have hdiff : p ^ e * m + r = (p ^ (e - 1) * m + r) + p ^ (e - 1) * (p - 1) * m := by
        calc p ^ e * m + r = p ^ (e - 1) * ((p - 1) + 1) * m + r := by rw [hpe, ← hp1]
          _ = (p ^ (e - 1) * m + r) + p ^ (e - 1) * (p - 1) * m := by ring
      rw [hdiff, pow_add]
      have hev : Even (p ^ (e - 1) * (p - 1) * m) := by
        refine Even.mul_right (Even.mul_left ?_ _) _
        rcases hodd with ⟨q, rfl⟩
        exact ⟨q, by omega⟩
      rw [hev.neg_one_pow, mul_one]
    rw [hsign, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    have hidx : 2 * (p ^ e * m + r) =
        2 * (p ^ (e - 1) * m + r) + 2 * m * p ^ (e - 1) * (p - 1) := by
      calc 2 * (p ^ e * m + r) = 2 * (p ^ (e - 1) * ((p - 1) + 1) * m + r) := by rw [hpe, ← hp1]
        _ = 2 * (p ^ (e - 1) * m + r) + 2 * m * p ^ (e - 1) * (p - 1) := by ring
    have hk1 : e ≤ 2 * (p ^ (e - 1) * m + r) := by
      have h2le : 2 ^ (e - 1) ≤ p ^ (e - 1) := Nat.pow_le_pow_left hp.two_le (e - 1)
      have hlt : e - 1 < 2 ^ (e - 1) := Nat.lt_two_pow_self
      have hle : p ^ (e - 1) ≤ p ^ (e - 1) * m := Nat.le_mul_of_pos_right _ hm
      omega
    rw [hidx]
    exact U_gauss_odd_prime a t hp hp2 he hk1

end ShanksCore

namespace ShanksFourier

/-! ### Exponential character `eMod M k = exp(2πi k / M)` and orthogonality -/

noncomputable def eMod (M : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ))

lemma eMod_zero (M : ℕ) : eMod M 0 = 1 := by
  simp [eMod]

lemma eMod_add (M : ℕ) (x y : ℤ) : eMod M (x + y) = eMod M x * eMod M y := by
  unfold eMod
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eMod_neg (M : ℕ) (x : ℤ) : eMod M (-x) = (eMod M x)⁻¹ := by
  unfold eMod
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma eMod_conj (M : ℕ) (x : ℤ) : starRingEnd ℂ (eMod M x) = eMod M (-x) := by
  unfold eMod
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    map_natCast, Int.cast_neg]
  ring

lemma eMod_pow (M : ℕ) (x : ℤ) (n : ℕ) : eMod M x ^ n = eMod M (n * x) := by
  unfold eMod
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma eMod_eq_one_iff {M : ℕ} (hM : 1 ≤ M) (k : ℤ) :
    eMod M k = 1 ↔ (M : ℤ) ∣ k := by
  unfold eMod
  rw [Complex.exp_eq_one_iff]
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    have h1 : (k : ℂ) = (n : ℂ) * (M : ℂ) := by
      have hmul := congrArg (fun z => z * (M : ℂ)) hn
      rw [div_mul_cancel₀ _ hM0] at hmul
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
      apply mul_left_cancel₀ h2piI
      linear_combination hmul
    have hZ : k = n * (M : ℤ) := by exact_mod_cast h1
    exact ⟨n, by linarith⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    field_simp [hM0]

lemma eMod_periodic {M : ℕ} (hM : 1 ≤ M) (x q : ℤ) :
    eMod M (x + q * M) = eMod M x := by
  rw [eMod_add, (eMod_eq_one_iff hM (q * M)).2 (dvd_mul_left _ _), mul_one]

lemma eMod_mod {M : ℕ} (hM : 1 ≤ M) (x : ℕ) :
    eMod M (x % M : ℕ) = eMod M (x : ℤ) := by
  have h : (x : ℤ) = ((x % M : ℕ) : ℤ) + ((x / M : ℕ) : ℤ) * (M : ℤ) := by
    have := (Nat.mod_add_div x M).symm
    have h' : x = x % M + x / M * M := by linarith
    exact_mod_cast h'
  conv_rhs => rw [h, eMod_periodic hM]

lemma eMod_mul_cancel {M d : ℕ} (hd : 1 ≤ d) (k : ℤ) :
    eMod (d * M) ((d : ℤ) * k) = eMod M k := by
  unfold eMod
  congr 1
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  push_cast
  field_simp [hd0]

lemma sum_eMod_range {M : ℕ} (hM : 1 ≤ M) (d : ℤ) :
    ∑ t ∈ Finset.range M, eMod M ((t : ℤ) * d) = if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  by_cases hdiv : (M : ℤ) ∣ d
  · rw [if_pos hdiv]
    have hterm : ∀ t ∈ Finset.range M, eMod M ((t : ℤ) * d) = 1 := fun t _ =>
      (eMod_eq_one_iff hM _).2 (dvd_mul_of_dvd_right hdiv _)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [if_neg hdiv]
    have hpow : ∀ t ∈ Finset.range M, eMod M ((t : ℤ) * d) = eMod M d ^ t := fun t _ =>
      (eMod_pow M d t).symm
    rw [Finset.sum_congr rfl hpow]
    have hne : eMod M d ≠ 1 := mt (eMod_eq_one_iff hM d).1 hdiv
    rw [geom_sum_eq hne, eMod_pow, (eMod_eq_one_iff hM _).2 (dvd_mul_right _ _), sub_self, zero_div]

lemma eMod_re (M : ℕ) (k : ℤ) :
    (eMod M k).re = Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ)) := by
  unfold eMod
  have h : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (M : ℂ) =
      (((2 * Real.pi * (k : ℝ) / (M : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]

lemma eMod_im (M : ℕ) (k : ℤ) :
    (eMod M k).im = Real.sin (2 * Real.pi * (k : ℝ) / (M : ℝ)) := by
  unfold eMod
  have h : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (M : ℂ) =
      (((2 * Real.pi * (k : ℝ) / (M : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_add, add_zero]

/-! ### Characters `chiPlus` and `chiMinus` mod `4a`, periodicity and parity -/

def chiPlus (a r : ℕ) : ℤ :=
  if Odd r then jacobiSym (a : ℤ) r else 0

def chiMinus (a r : ℕ) : ℤ :=
  if Odd r then jacobiSym (-(a : ℤ)) r else 0

lemma chiPlus_mod {a : ℕ} (_ha : 1 ≤ a) (r : ℕ) :
    chiPlus a r = chiPlus a (r % (4 * a)) := by
  unfold chiPlus
  have hev : Even (4 * a) := ⟨2 * a, by ring⟩
  by_cases hr : Odd r
  · have hr' : Odd (r % (4 * a)) := hr.mod_even hev
    rw [if_pos hr, if_pos hr']
    simpa [Int.natAbs_natCast] using jacobiSym.mod_right (a : ℤ) hr
  · have hr' : ¬ Odd (r % (4 * a)) := by
      intro h
      have h1 := Nat.odd_iff.1 h
      have h2 := Nat.mod_mod_of_dvd r (show 2 ∣ 4 * a by omega)
      exact hr (Nat.odd_iff.2 (by omega))
    rw [if_neg hr, if_neg hr']

lemma chiMinus_mod {a : ℕ} (_ha : 1 ≤ a) (r : ℕ) :
    chiMinus a r = chiMinus a (r % (4 * a)) := by
  unfold chiMinus
  have hev : Even (4 * a) := ⟨2 * a, by ring⟩
  by_cases hr : Odd r
  · have hr' : Odd (r % (4 * a)) := hr.mod_even hev
    rw [if_pos hr, if_pos hr']
    simpa [Int.natAbs_neg, Int.natAbs_natCast] using jacobiSym.mod_right (-(a : ℤ)) hr
  · have hr' : ¬ Odd (r % (4 * a)) := by
      intro h
      have h1 := Nat.odd_iff.1 h
      have h2 := Nat.mod_mod_of_dvd r (show 2 ∣ 4 * a by omega)
      exact hr (Nat.odd_iff.2 (by omega))
    rw [if_neg hr, if_neg hr']

private lemma exists_two_pow_mul_odd (a : ℕ) (ha : 1 ≤ a) :
    ∃ e b : ℕ, Odd b ∧ a = 2 ^ e * b := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rcases Nat.even_or_odd a with ⟨k, hk⟩ | hodd
    · have hk_pos : 1 ≤ k := by omega
      have hk_lt : k < a := by omega
      obtain ⟨e, b, hb, hkeq⟩ := ih k hk_lt hk_pos
      refine ⟨e + 1, b, hb, ?_⟩
      rw [pow_succ', mul_assoc, ← hkeq]; omega
    · exact ⟨0, a, hodd, by simp⟩

lemma chiPlus_even {a r : ℕ} (ha : 1 ≤ a) (_hr0 : 0 < r) (hr : r < 4 * a) :
    chiPlus a (4 * a - r) = chiPlus a r := by
  unfold chiPlus
  have hpar : Odd (4 * a - r) ↔ Odd r := by
    rw [Nat.odd_iff, Nat.odd_iff]; omega
  by_cases hodd : Odd r
  · have hodd' : Odd (4 * a - r) := hpar.2 hodd
    rw [if_pos hodd', if_pos hodd]
    obtain ⟨e, b, hb_odd, hab⟩ := exists_two_pow_mul_odd a ha
    rw [hab, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.mul_left,
        jacobiSym.pow_left, jacobiSym.pow_left]
    congr 1
    · cases e with
      | zero => simp
      | succ e =>
        congr 1
        rw [← hab]
        rw [jacobiSym.at_two hodd', jacobiSym.at_two hodd,
            ZMod.χ₈_nat_mod_eight (4 * a - r), ZMod.χ₈_nat_mod_eight r]
        have h8 : 8 ∣ 4 * a := by
          rw [hab, pow_succ']; exact ⟨2 ^ e * b, by ring⟩
        rcases h8 with ⟨q, hq⟩
        have hmod : (4 * a - r) % 8 = (8 - r % 8) % 8 := by omega
        rw [hmod]
        have hr8 : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by
          have := Nat.odd_iff.1 hodd; omega
        rcases hr8 with h | h | h | h <;> (rw [h]; decide)
    · rw [← hab]
      rw [jacobiSym.quadratic_reciprocity hb_odd hodd', jacobiSym.quadratic_reciprocity hb_odd hodd]
      have hbdvd : (b : ℤ) ∣ (4 * a : ℤ) := by
        rw [hab]; exact ⟨(4 * 2 ^ e : ℤ), by push_cast; ring⟩
      have hmodb : ((4 * a - r : ℕ) : ℤ) % (b : ℤ) = (-(r : ℤ)) % (b : ℤ) := by
        have hsub : ((4 * a - r : ℕ) : ℤ) = (4 * a : ℤ) - (r : ℤ) := by omega
        rw [hsub]
        rcases hbdvd with ⟨q, hq⟩
        rw [hq, show (b : ℤ) * q - (r : ℤ) = -(r : ℤ) + (b : ℤ) * q by ring, Int.add_mul_emod_self_left]
      rw [jacobiSym.mod_left' hmodb, jacobiSym.neg _ hb_odd]
      have hchi4 : ZMod.χ₄ b = (-1 : ℤ) ^ (b / 2) := by
        rw [ZMod.χ₄_nat_mod_four]
        rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hb_odd) with h1 | h3
        · have hev : Even (b / 2) := Nat.even_iff.2 (by omega)
          rw [h1, hev.neg_one_pow]; decide
        · have hod : Odd (b / 2) := Nat.odd_iff.2 (by omega)
          rw [h3, hod.neg_one_pow]; decide
      rw [hchi4, ← mul_assoc, ← pow_add]
      congr 1
      have hpar_exp : (b / 2 * ((4 * a - r) / 2) + b / 2) % 2 = (b / 2 * (r / 2)) % 2 := by
        have hr1 : (4 * a - r) / 2 = 2 * a - 1 - r / 2 := by
          have := Nat.odd_iff.1 hodd; omega
        rw [hr1]
        have h2a : r / 2 ≤ 2 * a - 1 := by omega
        have h1a : 1 ≤ 2 * a := by omega
        have heq : b / 2 * (2 * a - 1 - r / 2) + b / 2 + b / 2 * (r / 2) = 2 * (b / 2 * a) := by
          zify [h2a, h1a]; ring
        omega
      rcases Nat.even_or_odd (b / 2 * (r / 2)) with hev | hod
      · have hev' : Even (b / 2 * ((4 * a - r) / 2) + b / 2) := by
          rw [Nat.even_iff] at hev ⊢; omega
        rw [hev.neg_one_pow, hev'.neg_one_pow]
      · have hod' : Odd (b / 2 * ((4 * a - r) / 2) + b / 2) := by
          rw [Nat.odd_iff] at hod ⊢; omega
        rw [hod.neg_one_pow, hod'.neg_one_pow]
  · rw [if_neg (mt hpar.1 hodd), if_neg hodd]

lemma chiMinus_eq_chi4_mul_chiPlus (a r : ℕ) :
    chiMinus a r = ZMod.χ₄ r * chiPlus a r := by
  unfold chiMinus chiPlus
  by_cases hodd : Odd r
  · rw [if_pos hodd, if_pos hodd, jacobiSym.neg _ hodd]
  · rw [if_neg hodd, if_neg hodd, mul_zero]

lemma chiMinus_odd {a r : ℕ} (ha : 1 ≤ a) (hr0 : 0 < r) (hr : r < 4 * a) :
    chiMinus a (4 * a - r) = -chiMinus a r := by
  rw [chiMinus_eq_chi4_mul_chiPlus, chiMinus_eq_chi4_mul_chiPlus, chiPlus_even ha hr0 hr]
  by_cases hodd : Odd r
  · have h4 : (4 * a - r) % 4 = (4 - r % 4) % 4 := by omega
    rw [ZMod.χ₄_nat_mod_four (4 * a - r), ZMod.χ₄_nat_mod_four r, h4]
    rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hodd) with h1 | h3
    · rw [h1]; norm_num
    · rw [h3]; norm_num
  · simp [chiPlus, hodd]

/-! ### Discrete Fourier transforms `GPlus` and `GMinus` -/

noncomputable def GPlus (a t : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (4 * a), (chiPlus a r : ℂ) * eMod (4 * a) ((r : ℤ) * t)

noncomputable def GMinus (a t : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (4 * a), (chiMinus a r : ℂ) * eMod (4 * a) ((r : ℤ) * t)

lemma GPlus_conj {a : ℕ} (ha : 1 ≤ a) (t : ℕ) :
    starRingEnd ℂ (GPlus a t) = GPlus a t := by
  unfold GPlus
  rw [map_sum]
  have hterm : ∀ r ∈ Finset.range (4 * a),
      starRingEnd ℂ ((chiPlus a r : ℂ) * eMod (4 * a) ((r : ℤ) * t)) =
      (chiPlus a r : ℂ) * eMod (4 * a) (-((r : ℤ) * t)) := by
    intro r _
    rw [map_mul, map_intCast, eMod_conj]
  rw [Finset.sum_congr rfl hterm]
  have h0 : (chiPlus a 0 : ℂ) = 0 := by simp [chiPlus]
  rw [show 4 * a = (4 * a - 1) + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, neg_zero, h0, zero_mul, add_zero]
  refine Finset.sum_bij (fun r _ => 4 * a - 2 - r) ?_ ?_ ?_ ?_
  · intro r hr; exact Finset.mem_range.2 (by have := Finset.mem_range.1 hr; omega)
  · intro r₁ hr₁ r₂ hr₂ h
    have := Finset.mem_range.1 hr₁; have := Finset.mem_range.1 hr₂; omega
  · intro r hr
    have := Finset.mem_range.1 hr
    exact ⟨4 * a - 2 - r, Finset.mem_range.2 (by omega), by omega⟩
  · intro r hr
    have hr' := Finset.mem_range.1 hr
    have heq : 4 * a - 2 - r + 1 = 4 * a - (r + 1) := by omega
    rw [heq, chiPlus_even ha (Nat.succ_pos r) (by omega)]
    congr 1
    have hper : ((4 * a - (r + 1) : ℕ) : ℤ) * (t : ℤ) =
        -(((r + 1 : ℕ) : ℤ) * (t : ℤ)) + (t : ℤ) * ((4 * a : ℕ) : ℤ) := by
      have hsub : ((4 * a - (r + 1) : ℕ) : ℤ) = (4 * a : ℤ) - ((r + 1 : ℕ) : ℤ) := by omega
      rw [hsub]; push_cast; ring
    have h4a : 4 * a - 1 + 1 = 4 * a := by omega
    rw [h4a, hper, eMod_periodic (by omega : 1 ≤ 4 * a)]

lemma GPlus_im_eq_zero {a : ℕ} (ha : 1 ≤ a) (t : ℕ) : (GPlus a t).im = 0 := by
  have h := congrArg Complex.im (GPlus_conj ha t)
  simp only [Complex.conj_im] at h
  linarith

lemma GMinus_conj {a : ℕ} (ha : 1 ≤ a) (t : ℕ) :
    starRingEnd ℂ (GMinus a t) = -GMinus a t := by
  unfold GMinus
  rw [map_sum, ← Finset.sum_neg_distrib]
  have hterm : ∀ r ∈ Finset.range (4 * a),
      starRingEnd ℂ ((chiMinus a r : ℂ) * eMod (4 * a) ((r : ℤ) * t)) =
      (chiMinus a r : ℂ) * eMod (4 * a) (-((r : ℤ) * t)) := by
    intro r _
    rw [map_mul, map_intCast, eMod_conj]
  rw [Finset.sum_congr rfl hterm]
  have h0 : (chiMinus a 0 : ℂ) = 0 := by simp [chiMinus]
  rw [show 4 * a = (4 * a - 1) + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, neg_zero, h0, zero_mul, neg_zero, add_zero]
  refine Finset.sum_bij (fun r _ => 4 * a - 2 - r) ?_ ?_ ?_ ?_
  · intro r hr; exact Finset.mem_range.2 (by have := Finset.mem_range.1 hr; omega)
  · intro r₁ hr₁ r₂ hr₂ h
    have := Finset.mem_range.1 hr₁; have := Finset.mem_range.1 hr₂; omega
  · intro r hr
    have := Finset.mem_range.1 hr
    exact ⟨4 * a - 2 - r, Finset.mem_range.2 (by omega), by omega⟩
  · intro r hr
    have hr' := Finset.mem_range.1 hr
    have heq : 4 * a - 2 - r + 1 = 4 * a - (r + 1) := by omega
    rw [heq, chiMinus_odd ha (Nat.succ_pos r) (by omega), Int.cast_neg, neg_mul, neg_neg]
    congr 1
    have hper : ((4 * a - (r + 1) : ℕ) : ℤ) * (t : ℤ) =
        -(((r + 1 : ℕ) : ℤ) * (t : ℤ)) + (t : ℤ) * ((4 * a : ℕ) : ℤ) := by
      have hsub : ((4 * a - (r + 1) : ℕ) : ℤ) = (4 * a : ℤ) - ((r + 1 : ℕ) : ℤ) := by omega
      rw [hsub]; push_cast; ring
    have h4a : 4 * a - 1 + 1 = 4 * a := by omega
    rw [h4a, hper, eMod_periodic (by omega : 1 ≤ 4 * a)]

lemma GMinus_re_eq_zero {a : ℕ} (ha : 1 ≤ a) (t : ℕ) : (GMinus a t).re = 0 := by
  have h := congrArg Complex.re (GMinus_conj ha t)
  simp only [Complex.conj_re, Complex.neg_re] at h
  linarith

lemma eMod_odd_half {a r : ℕ} (ha : 1 ≤ a) (hr : Odd r) :
    eMod (4 * a) ((r : ℤ) * (2 * a : ℕ)) = -1 := by
  unfold eMod
  rcases hr with ⟨k, rfl⟩
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((((2 * k + 1 : ℕ) : ℤ) * ((2 * a : ℕ) : ℤ) : ℤ) : ℂ) /
      ((4 * a : ℕ) : ℂ) = Real.pi * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [ha0]; ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma GPlus_shift_half {a : ℕ} (ha : 1 ≤ a) (t : ℕ) :
    GPlus a (t + 2 * a) = -GPlus a t := by
  unfold GPlus
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hodd : Odd r
  · have hadd : (r : ℤ) * ((t + 2 * a : ℕ) : ℤ) = (r : ℤ) * t + (r : ℤ) * (2 * a : ℕ) := by
      push_cast; ring
    rw [hadd, eMod_add, eMod_odd_half ha hodd]; ring
  · simp [chiPlus, hodd]

lemma GMinus_shift_half {a : ℕ} (ha : 1 ≤ a) (t : ℕ) :
    GMinus a (t + 2 * a) = -GMinus a t := by
  unfold GMinus
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hodd : Odd r
  · have hadd : (r : ℤ) * ((t + 2 * a : ℕ) : ℤ) = (r : ℤ) * t + (r : ℤ) * (2 * a : ℕ) := by
      push_cast; ring
    rw [hadd, eMod_add, eMod_odd_half ha hodd]; ring
  · simp [chiMinus, hodd]

lemma GPlus_reflect {a t : ℕ} (ha : 1 ≤ a) (ht : t ≤ 2 * a) :
    GPlus a (2 * a - t) = -GPlus a t := by
  have h1 := GPlus_shift_half ha (2 * a - t)
  rw [show 2 * a - t + 2 * a = 4 * a - t by omega] at h1
  have h2 : GPlus a (4 * a - t) = starRingEnd ℂ (GPlus a t) := by
    unfold GPlus
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_intCast, eMod_conj]
    congr 1
    have hper : (r : ℤ) * ((4 * a - t : ℕ) : ℤ) = -((r : ℤ) * t) + (r : ℤ) * ((4 * a : ℕ) : ℤ) := by
      have hsub : ((4 * a - t : ℕ) : ℤ) = (4 * a : ℤ) - (t : ℤ) := by omega
      rw [hsub]; push_cast; ring
    rw [hper, eMod_periodic (by omega : 1 ≤ 4 * a)]
  rw [GPlus_conj ha t] at h2
  rw [h2] at h1
  linear_combination h1

lemma GMinus_reflect {a t : ℕ} (ha : 1 ≤ a) (ht : t ≤ 2 * a) :
    GMinus a (2 * a - t) = GMinus a t := by
  have h1 := GMinus_shift_half ha (2 * a - t)
  rw [show 2 * a - t + 2 * a = 4 * a - t by omega] at h1
  have h2 : GMinus a (4 * a - t) = starRingEnd ℂ (GMinus a t) := by
    unfold GMinus
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_intCast, eMod_conj]
    congr 1
    have hper : (r : ℤ) * ((4 * a - t : ℕ) : ℤ) = -((r : ℤ) * t) + (r : ℤ) * ((4 * a : ℕ) : ℤ) := by
      have hsub : ((4 * a - t : ℕ) : ℤ) = (4 * a : ℤ) - (t : ℤ) := by omega
      rw [hsub]; push_cast; ring
    rw [hper, eMod_periodic (by omega : 1 ≤ 4 * a)]
  rw [GMinus_conj ha t] at h2
  rw [h2] at h1
  exact neg_inj.1 h1.symm

lemma GMinus_zero {a : ℕ} (ha : 1 ≤ a) : GMinus a 0 = 0 := by
  have h := GMinus_conj ha 0
  have hreal : starRingEnd ℂ (GMinus a 0) = GMinus a 0 := by
    unfold GMinus; simp [eMod_zero]
  rw [hreal] at h
  have : (2 : ℂ) * GMinus a 0 = 0 := by linear_combination h
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

lemma GMinus_half {a : ℕ} (ha : 1 ≤ a) : GMinus a a = Complex.I * GPlus a 0 := by
  unfold GMinus GPlus
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [chiMinus_eq_chi4_mul_chiPlus, Nat.cast_zero, mul_zero, eMod_zero, mul_one]
  by_cases hodd : Odd r
  · have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    have hchi : (ZMod.χ₄ r : ℂ) * eMod (4 * a) ((r : ℤ) * a) = Complex.I := by
      unfold eMod
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((r : ℤ) * (a : ℤ) : ℤ) : ℂ) / ((4 * a : ℕ) : ℂ) =
          (r : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) := by
        push_cast; field_simp [ha0]; ring
      rw [harg, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I, ZMod.χ₄_nat_mod_four]
      rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hodd) with h1 | h3
      · rw [h1]
        have hr4 : r = 4 * (r / 4) + 1 := by omega
        conv_lhs => rw [hr4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul, pow_one]
        simp
      · rw [h3]
        have hr4 : r = 4 * (r / 4) + 3 := by omega
        conv_lhs => rw [hr4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul,
          show (Complex.I : ℂ) ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
        simp
    push_cast
    calc (ZMod.χ₄ r : ℂ) * (chiPlus a r : ℂ) * eMod (4 * a) ((r : ℤ) * a)
        = (chiPlus a r : ℂ) * ((ZMod.χ₄ r : ℂ) * eMod (4 * a) ((r : ℤ) * a)) := by ring
      _ = Complex.I * (chiPlus a r : ℂ) := by rw [hchi]; ring
  · simp [chiPlus, hodd]

/-! ### Finite Fourier inversion for `chiPlus` and `chiMinus` -/

lemma chiPlus_fourier {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    (chiPlus a n : ℝ) = (1 / (4 * (a : ℝ))) *
      ∑ t ∈ Finset.range (4 * a), (GPlus a t).re * Real.cos (2 * Real.pi * n * ((t : ℝ) / (4 * a))) := by
  have hC : (chiPlus a n : ℂ) = (1 / (4 * (a : ℂ))) *
      ∑ t ∈ Finset.range (4 * a), GPlus a t * eMod (4 * a) (-((n : ℤ) * t)) := by
    unfold GPlus
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ r ∈ Finset.range (4 * a),
        (∑ t ∈ Finset.range (4 * a), (chiPlus a r : ℂ) * eMod (4 * a) ((r : ℤ) * t) * eMod (4 * a) (-((n : ℤ) * t))) =
        if r = n % (4 * a) then (4 * (a : ℂ)) * (chiPlus a r : ℂ) else 0 := by
      intro r hr
      have hterm : ∀ t ∈ Finset.range (4 * a),
          (chiPlus a r : ℂ) * eMod (4 * a) ((r : ℤ) * t) * eMod (4 * a) (-((n : ℤ) * t)) =
          (chiPlus a r : ℂ) * eMod (4 * a) ((t : ℤ) * ((r : ℤ) - n)) := by
        intro t _
        rw [mul_assoc, ← eMod_add]
        congr 2; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_eMod_range (by omega : 1 ≤ 4 * a)]
      have hiff : ((4 * a : ℕ) : ℤ) ∣ (r : ℤ) - n ↔ r = n % (4 * a) := by
        have hrlt : r < 4 * a := Finset.mem_range.1 hr
        constructor
        · intro h
          have hmod : (r : ℤ) % (4 * a : ℕ) = (n : ℤ) % (4 * a : ℕ) :=
            Int.ModEq.symm (Int.modEq_iff_dvd.2 h)
          have hmodN : r % (4 * a) = n % (4 * a) := by exact_mod_cast hmod
          rwa [Nat.mod_eq_of_lt hrlt] at hmodN
        · rintro rfl
          have hmod : ((n % (4 * a) : ℕ) : ℤ) % (4 * a : ℕ) = (n : ℤ) % (4 * a : ℕ) := by
            exact_mod_cast Nat.mod_mod n (4 * a)
          exact Int.modEq_iff_dvd.1 hmod.symm
      by_cases h : r = n % (4 * a)
      · rw [if_pos (hiff.2 h), if_pos h]; push_cast; ring
      · rw [if_neg (mt hiff.1 h), if_neg h, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    have hmem : n % (4 * a) ∈ Finset.range (4 * a) := Finset.mem_range.2 (Nat.mod_lt n (by omega))
    rw [if_pos hmem, ← chiPlus_mod ha n]
    have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    field_simp [ha0]
  have hre := congrArg Complex.re hC
  simp only [Complex.intCast_re, Complex.mul_re] at hre
  have h1div : (1 / (4 * (a : ℂ))).re = 1 / (4 * (a : ℝ)) ∧ (1 / (4 * (a : ℂ))).im = 0 := by
    have : (1 / (4 * (a : ℂ))) = ((1 / (4 * (a : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
  rw [h1div.1, h1div.2, zero_mul, sub_zero, Complex.re_sum] at hre
  rw [hre]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Complex.mul_re, GPlus_im_eq_zero ha t, zero_mul, sub_zero, eMod_re]
  congr 1
  rw [show 2 * Real.pi * (-((n : ℤ) * (t : ℤ)) : ℤ) / ((4 * a : ℕ) : ℝ) =
      -(2 * Real.pi * n * ((t : ℝ) / (4 * a))) by push_cast; ring, Real.cos_neg]

lemma chiMinus_fourier {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    (chiMinus a n : ℝ) = (1 / (4 * (a : ℝ))) *
      ∑ t ∈ Finset.range (4 * a), (GMinus a t).im * Real.sin (2 * Real.pi * n * ((t : ℝ) / (4 * a))) := by
  have hC : (chiMinus a n : ℂ) = (1 / (4 * (a : ℂ))) *
      ∑ t ∈ Finset.range (4 * a), GMinus a t * eMod (4 * a) (-((n : ℤ) * t)) := by
    unfold GMinus
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ r ∈ Finset.range (4 * a),
        (∑ t ∈ Finset.range (4 * a), (chiMinus a r : ℂ) * eMod (4 * a) ((r : ℤ) * t) * eMod (4 * a) (-((n : ℤ) * t))) =
        if r = n % (4 * a) then (4 * (a : ℂ)) * (chiMinus a r : ℂ) else 0 := by
      intro r hr
      have hterm : ∀ t ∈ Finset.range (4 * a),
          (chiMinus a r : ℂ) * eMod (4 * a) ((r : ℤ) * t) * eMod (4 * a) (-((n : ℤ) * t)) =
          (chiMinus a r : ℂ) * eMod (4 * a) ((t : ℤ) * ((r : ℤ) - n)) := by
        intro t _
        rw [mul_assoc, ← eMod_add]
        congr 2; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_eMod_range (by omega : 1 ≤ 4 * a)]
      have hiff : ((4 * a : ℕ) : ℤ) ∣ (r : ℤ) - n ↔ r = n % (4 * a) := by
        have hrlt : r < 4 * a := Finset.mem_range.1 hr
        constructor
        · intro h
          have hmod : (r : ℤ) % (4 * a : ℕ) = (n : ℤ) % (4 * a : ℕ) :=
            Int.ModEq.symm (Int.modEq_iff_dvd.2 h)
          have hmodN : r % (4 * a) = n % (4 * a) := by exact_mod_cast hmod
          rwa [Nat.mod_eq_of_lt hrlt] at hmodN
        · rintro rfl
          have hmod : ((n % (4 * a) : ℕ) : ℤ) % (4 * a : ℕ) = (n : ℤ) % (4 * a : ℕ) := by
            exact_mod_cast Nat.mod_mod n (4 * a)
          exact Int.modEq_iff_dvd.1 hmod.symm
      by_cases h : r = n % (4 * a)
      · rw [if_pos (hiff.2 h), if_pos h]; push_cast; ring
      · rw [if_neg (mt hiff.1 h), if_neg h, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    have hmem : n % (4 * a) ∈ Finset.range (4 * a) := Finset.mem_range.2 (Nat.mod_lt n (by omega))
    rw [if_pos hmem, ← chiMinus_mod ha n]
    have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    field_simp [ha0]
  have hre := congrArg Complex.re hC
  have h1div : (1 / (4 * (a : ℂ))).re = 1 / (4 * (a : ℝ)) ∧ (1 / (4 * (a : ℂ))).im = 0 := by
    have : (1 / (4 * (a : ℂ))) = ((1 / (4 * (a : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
  rw [Complex.intCast_re, Complex.mul_re, h1div.1, h1div.2, zero_mul, sub_zero, Complex.re_sum] at hre
  rw [hre]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Complex.mul_re, GMinus_re_eq_zero ha t, zero_mul, zero_sub, eMod_im]
  rw [show 2 * Real.pi * (-((n : ℤ) * (t : ℤ)) : ℤ) / ((4 * a : ℕ) : ℝ) =
      -(2 * Real.pi * n * ((t : ℝ) / (4 * a))) by push_cast; ring, Real.sin_neg]
  ring

/-! ### Dirichlet series evaluation via Mathlib's `hasSum_one_div_nat_pow_mul_cos`/`_sin` -/

private lemma hasSum_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, HasSum (f i) (a i)) :
    HasSum (fun m => ∑ i ∈ s, f i m) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact hasSum_zero
  | @insert x s hx ih =>
    have h1 := h x (Finset.mem_insert_self x s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hadd := h1.add h2
    convert hadd using 1
    · funext m; exact Finset.sum_insert hx
    · exact Finset.sum_insert hx

lemma tsum_odd_eq_tsum_all (f : ℕ → ℝ) (hf_even : ∀ k : ℕ, f (2 * k) = 0) :
    ∑' k : ℕ, f (2 * k + 1) = ∑' n : ℕ, f n := by
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun k => 2 * k.1 + 1) ?_ ?_ ?_
  · intro k₁ k₂ h; exact Subtype.ext (by dsimp at h; omega)
  · intro n hn
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso; apply hn; rw [hk, show k + k = 2 * k by ring]; exact hf_even k
    · refine ⟨⟨k, ?_⟩, hk.symm⟩
      simpa [hk] using hn
  · intro _; rfl

lemma LPlus_eq_bernoulli {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) :
    (∑' k : ℕ, (jacobiSym (a : ℤ) (2 * k + 1) : ℝ) / ((2 * k + 1 : ℝ)) ^ (2 * n)) =
    (1 / (4 * (a : ℝ))) * ((-1 : ℝ) ^ (n + 1) * (2 * Real.pi) ^ (2 * n) / 2 / ((2 * n).factorial : ℝ)) *
      ∑ t ∈ Finset.range (2 * a), (GPlus a t).re *
        ((Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * n))).eval ((t : ℝ) / (4 * a)) -
         (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * n))).eval ((t : ℝ) / (4 * a) + 1 / 2)) := by
  have hhs : ∀ t ∈ Finset.range (4 * a),
      HasSum (fun m : ℕ => (1 / (4 * (a : ℝ))) * ((GPlus a t).re *
        (1 / (m : ℝ) ^ (2 * n) * Real.cos (2 * Real.pi * m * ((t : ℝ) / (4 * a))))))
      ((1 / (4 * (a : ℝ))) * ((GPlus a t).re *
        ((-1 : ℝ) ^ (n + 1) * (2 * Real.pi) ^ (2 * n) / 2 / ((2 * n).factorial : ℝ) *
          (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * n))).eval ((t : ℝ) / (4 * a))))) := by
    intro t ht
    have htlt : t < 4 * a := Finset.mem_range.1 ht
    have hx : (t : ℝ) / (4 * a) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]; exact_mod_cast le_of_lt htlt
    exact ((hasSum_one_div_nat_pow_mul_cos (by omega : n ≠ 0) hx).mul_left _).mul_left _
  have hsum := hasSum_finset_sum hhs
  have hfun : (fun m : ℕ => ∑ t ∈ Finset.range (4 * a),
      (1 / (4 * (a : ℝ))) * ((GPlus a t).re *
        (1 / (m : ℝ) ^ (2 * n) * Real.cos (2 * Real.pi * m * ((t : ℝ) / (4 * a)))))) =
      (fun m : ℕ => (chiPlus a m : ℝ) / (m : ℝ) ^ (2 * n)) := by
    funext m
    rw [← Finset.mul_sum]
    have hpull : (∑ t ∈ Finset.range (4 * a),
        (GPlus a t).re * (1 / (m : ℝ) ^ (2 * n) * Real.cos (2 * Real.pi * m * ((t : ℝ) / (4 * a))))) =
        (∑ t ∈ Finset.range (4 * a), (GPlus a t).re * Real.cos (2 * Real.pi * m * ((t : ℝ) / (4 * a)))) *
        (1 / (m : ℝ) ^ (2 * n)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hpull, ← mul_assoc, ← chiPlus_fourier ha m]; ring
  rw [hfun] at hsum
  have htsum_all : (∑' m : ℕ, (chiPlus a m : ℝ) / (m : ℝ) ^ (2 * n)) =
      ∑ t ∈ Finset.range (4 * a),
        (1 / (4 * (a : ℝ))) * ((GPlus a t).re *
          ((-1 : ℝ) ^ (n + 1) * (2 * Real.pi) ^ (2 * n) / 2 / ((2 * n).factorial : ℝ) *
            (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * n))).eval ((t : ℝ) / (4 * a)))) :=
    hsum.tsum_eq
  have hodd : (∑' k : ℕ, (jacobiSym (a : ℤ) (2 * k + 1) : ℝ) / ((2 * k + 1 : ℝ)) ^ (2 * n)) =
      ∑' m : ℕ, (chiPlus a m : ℝ) / (m : ℝ) ^ (2 * n) := by
    have h1 : (fun k : ℕ => (jacobiSym (a : ℤ) (2 * k + 1) : ℝ) / ((2 * k + 1 : ℝ)) ^ (2 * n)) =
        (fun k : ℕ => (chiPlus a (2 * k + 1) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ (2 * n)) := by
      funext k
      have hodd' : Odd (2 * k + 1) := ⟨k, rfl⟩
      simp [chiPlus, hodd']
    rw [h1]
    exact tsum_odd_eq_tsum_all (fun m => (chiPlus a m : ℝ) / (m : ℝ) ^ (2 * n))
      (fun k => by
        have hev : ¬ Odd (2 * k) := Nat.not_odd_iff_even.2 ⟨k, by ring⟩
        simp [chiPlus, hev])
  rw [hodd, htsum_all, show 4 * a = 2 * a + 2 * a by omega, Finset.sum_range_add]
  have hshift : ∀ t ∈ Finset.range (2 * a),
      (GPlus a (t + 2 * a)).re = -(GPlus a t).re ∧
      (((t + 2 * a : ℕ) : ℝ) / (4 * a)) = (t : ℝ) / (4 * a) + 1 / 2 := by
    intro t _
    constructor
    · rw [GPlus_shift_half ha t, Complex.neg_re]
    · have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      push_cast; field_simp [ha0]; ring
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hs := hshift t ht
  have h2a_t : 2 * a + t = t + 2 * a := by omega
  rw [h2a_t, hs.1, hs.2]
  ring

lemma LMinus_eq_bernoulli {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) :
    (∑' k : ℕ, (jacobiSym (-(a : ℤ)) (2 * k + 1) : ℝ) / ((2 * k + 1 : ℝ)) ^ (2 * n + 1)) =
    (1 / (4 * (a : ℝ))) * ((-1 : ℝ) ^ (n + 1) * (2 * Real.pi) ^ (2 * n + 1) / 2 / ((2 * n + 1).factorial : ℝ)) *
      ∑ t ∈ Finset.range (2 * a), (GMinus a t).im *
        ((Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * n + 1))).eval ((t : ℝ) / (4 * a)) -
         (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * n + 1))).eval ((t : ℝ) / (4 * a) + 1 / 2)) := by
  have hhs : ∀ t ∈ Finset.range (4 * a),
      HasSum (fun m : ℕ => (1 / (4 * (a : ℝ))) * ((GMinus a t).im *
        (1 / (m : ℝ) ^ (2 * n + 1) * Real.sin (2 * Real.pi * m * ((t : ℝ) / (4 * a))))))
      ((1 / (4 * (a : ℝ))) * ((GMinus a t).im *
        ((-1 : ℝ) ^ (n + 1) * (2 * Real.pi) ^ (2 * n + 1) / 2 / ((2 * n + 1).factorial : ℝ) *
          (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * n + 1))).eval ((t : ℝ) / (4 * a))))) := by
    intro t ht
    have htlt : t < 4 * a := Finset.mem_range.1 ht
    have hx : (t : ℝ) / (4 * a) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]; exact_mod_cast le_of_lt htlt
    exact ((hasSum_one_div_nat_pow_mul_sin (by omega : n ≠ 0) hx).mul_left _).mul_left _
  have hsum := hasSum_finset_sum hhs
  have hfun : (fun m : ℕ => ∑ t ∈ Finset.range (4 * a),
      (1 / (4 * (a : ℝ))) * ((GMinus a t).im *
        (1 / (m : ℝ) ^ (2 * n + 1) * Real.sin (2 * Real.pi * m * ((t : ℝ) / (4 * a)))))) =
      (fun m : ℕ => (chiMinus a m : ℝ) / (m : ℝ) ^ (2 * n + 1)) := by
    funext m
    rw [← Finset.mul_sum]
    have hpull : (∑ t ∈ Finset.range (4 * a),
        (GMinus a t).im * (1 / (m : ℝ) ^ (2 * n + 1) * Real.sin (2 * Real.pi * m * ((t : ℝ) / (4 * a))))) =
        (∑ t ∈ Finset.range (4 * a), (GMinus a t).im * Real.sin (2 * Real.pi * m * ((t : ℝ) / (4 * a)))) *
        (1 / (m : ℝ) ^ (2 * n + 1)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hpull, ← mul_assoc, ← chiMinus_fourier ha m]; ring
  rw [hfun] at hsum
  have htsum_all : (∑' m : ℕ, (chiMinus a m : ℝ) / (m : ℝ) ^ (2 * n + 1)) =
      ∑ t ∈ Finset.range (4 * a),
        (1 / (4 * (a : ℝ))) * ((GMinus a t).im *
          ((-1 : ℝ) ^ (n + 1) * (2 * Real.pi) ^ (2 * n + 1) / 2 / ((2 * n + 1).factorial : ℝ) *
            (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * n + 1))).eval ((t : ℝ) / (4 * a)))) :=
    hsum.tsum_eq
  have hodd : (∑' k : ℕ, (jacobiSym (-(a : ℤ)) (2 * k + 1) : ℝ) / ((2 * k + 1 : ℝ)) ^ (2 * n + 1)) =
      ∑' m : ℕ, (chiMinus a m : ℝ) / (m : ℝ) ^ (2 * n + 1) := by
    have h1 : (fun k : ℕ => (jacobiSym (-(a : ℤ)) (2 * k + 1) : ℝ) / ((2 * k + 1 : ℝ)) ^ (2 * n + 1)) =
        (fun k : ℕ => (chiMinus a (2 * k + 1) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ (2 * n + 1)) := by
      funext k
      have hodd' : Odd (2 * k + 1) := ⟨k, rfl⟩
      simp [chiMinus, hodd']
    rw [h1]
    exact tsum_odd_eq_tsum_all (fun m => (chiMinus a m : ℝ) / (m : ℝ) ^ (2 * n + 1))
      (fun k => by
        have hev : ¬ Odd (2 * k) := Nat.not_odd_iff_even.2 ⟨k, by ring⟩
        simp [chiMinus, hev])
  rw [hodd, htsum_all, show 4 * a = 2 * a + 2 * a by omega, Finset.sum_range_add]
  have hshift : ∀ t ∈ Finset.range (2 * a),
      (GMinus a (t + 2 * a)).im = -(GMinus a t).im ∧
      (((t + 2 * a : ℕ) : ℝ) / (4 * a)) = (t : ℝ) / (4 * a) + 1 / 2 := by
    intro t _
    constructor
    · rw [GMinus_shift_half ha t, Complex.neg_im]
    · have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      push_cast; field_simp [ha0]; ring
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hs := hshift t ht
  have h2a_t : 2 * a + t = t + 2 * a := by omega
  rw [h2a_t, hs.1, hs.2]
  ring

/-! ### Quadratic Gauss sum integrality for all `a ≥ 1` -/

private noncomputable def gPrime (p : ℕ) : ℂ :=
  ∑ x ∈ Finset.range p, (jacobiSym (x : ℤ) p : ℂ) * eMod p x

private lemma sum_jacobi_prime_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ x ∈ Finset.range p, (jacobiSym (x : ℤ) p : ℂ) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ∀ x ∈ Finset.range p, (jacobiSym (x : ℤ) p : ℂ) = (legendreSym p (x : ℤ) : ℂ) := by
    intro x _; rw [jacobiSym.legendreSym.to_jacobiSym]
  rw [Finset.sum_congr rfl h1]
  have hsumZ : ∑ x : ZMod p, legendreSym p (x.val : ℤ) = 0 := by
    have hq : ∑ x : ZMod p, (quadraticChar (ZMod p) x : ℤ) = 0 := by
      have hne1 : quadraticChar (ZMod p) ≠ 1 := by
        have hp_ne : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
        obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hp_ne
        intro h
        have h1 : quadraticChar (ZMod p) a = 1 := by rw [h]; simp
        linarith
      exact MulChar.sum_eq_zero_of_ne_one hne1
    have hmatch : ∀ x : ZMod p, legendreSym p (x.val : ℤ) = quadraticChar (ZMod p) x := by
      intro x
      simp [legendreSym]
    simp_rw [hmatch]
    exact hq
  have hrange : (∑ x ∈ Finset.range p, (legendreSym p (x : ℤ) : ℂ)) =
      ((∑ x : ZMod p, legendreSym p (x.val : ℤ) : ℤ) : ℂ) := by
    rw [Int.cast_sum]
    refine Finset.sum_bij (fun x hx => (x : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁ < p := Finset.mem_range.1 hx₁
      have h2 : x₂ < p := Finset.mem_range.1 hx₂
      have := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
    · intro x _
      exact ⟨x.val, Finset.mem_range.2 (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
    · intro x hx
      rw [ZMod.val_natCast_of_lt (Finset.mem_range.1 hx)]
  rw [hrange, hsumZ, Int.cast_zero]

private lemma gPrime_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℤ) :
    ∑ x ∈ Finset.range p, (jacobiSym (x : ℤ) p : ℂ) * eMod p ((x : ℤ) * m) =
      (jacobiSym m p : ℂ) * gPrime p := by
  by_cases hdiv : (p : ℤ) ∣ m
  · have hJ0 : jacobiSym m p = 0 := by
      have : NeZero p := ⟨hp.ne_zero⟩
      rw [jacobiSym.eq_zero_iff_not_coprime]
      intro hg
      have hp_dvd_gcd : p ∣ m.gcd p := Nat.dvd_gcd (Int.natCast_dvd.1 hdiv) dvd_rfl
      rw [hg] at hp_dvd_gcd
      exact hp.not_dvd_one hp_dvd_gcd
    rw [hJ0, Int.cast_zero, zero_mul]
    have hterm : ∀ x ∈ Finset.range p,
        (jacobiSym (x : ℤ) p : ℂ) * eMod p ((x : ℤ) * m) = (jacobiSym (x : ℤ) p : ℂ) := by
      intro x _
      rw [(eMod_eq_one_iff hp.one_le _).2 (dvd_mul_of_dvd_right hdiv _), mul_one]
    rw [Finset.sum_congr rfl hterm]
    exact sum_jacobi_prime_eq_zero hp hp2
  · have : Fact p.Prime := ⟨hp⟩
    have hmZ : (m : ZMod p) ≠ 0 := by
      intro h0
      exact hdiv ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).1 h0)
    have hJm_sq : (jacobiSym m p : ℂ) * (jacobiSym m p : ℂ) = 1 := by
      have hg : m.gcd p = 1 := by
        have hcop : Nat.Coprime p m.natAbs := hp.coprime_iff_not_dvd.2 (fun h => hdiv (Int.natCast_dvd.2 h))
        exact hcop.symm
      have hsq := jacobiSym.sq_one hg
      have hC : ((jacobiSym m p ^ 2 : ℤ) : ℂ) = 1 := by exact_mod_cast hsq
      simpa [sq] using hC
    unfold gPrime
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => ((x : ZMod p) * (m : ZMod p)).val) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.2 (ZMod.val_lt _)
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁ < p := Finset.mem_range.1 hx₁
      have h2 : x₂ < p := Finset.mem_range.1 hx₂
      have heqZ : (x₁ : ZMod p) * (m : ZMod p) = (x₂ : ZMod p) * (m : ZMod p) := by
        rw [← ZMod.natCast_zmod_val ((x₁ : ZMod p) * (m : ZMod p)),
            ← ZMod.natCast_zmod_val ((x₂ : ZMod p) * (m : ZMod p)), heq]
      have hxZ : (x₁ : ZMod p) = (x₂ : ZMod p) := mul_right_cancel₀ hmZ heqZ
      have := congrArg ZMod.val hxZ
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
    · intro y hy
      let xZ : ZMod p := (y : ZMod p) * (m : ZMod p)⁻¹
      refine ⟨xZ.val, Finset.mem_range.2 (ZMod.val_lt _), ?_⟩
      rw [ZMod.natCast_zmod_val]
      dsimp only [xZ]
      rw [mul_assoc, inv_mul_cancel₀ hmZ, mul_one, ZMod.val_natCast_of_lt (Finset.mem_range.1 hy)]
    · intro x _
      let y := ((x : ZMod p) * (m : ZMod p)).val
      have hy_mod : (y : ℤ) % (p : ℤ) = ((x : ℤ) * m) % (p : ℤ) := by
        have hZ : (((x : ℤ) * m : ℤ) : ZMod p) = ((y : ℤ) : ZMod p) := by
          dsimp only [y]
          push_cast
          rw [ZMod.natCast_zmod_val]
        exact (Int.modEq_iff_dvd.2 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hZ)).symm
      have heMod : eMod p ((x : ℤ) * m) = eMod p (y : ℤ) := by
        have hdvd : (p : ℤ) ∣ (x : ℤ) * m - (y : ℤ) := Int.modEq_iff_dvd.1 hy_mod
        rcases hdvd with ⟨q, hq⟩
        have h1 : (x : ℤ) * m = (y : ℤ) + q * p := by linarith
        rw [h1, eMod_periodic hp.one_le]
      have hJ : jacobiSym (y : ℤ) p = jacobiSym (x : ℤ) p * jacobiSym m p := by
        rw [jacobiSym.mod_left' hy_mod, jacobiSym.mul_left]
      rw [heMod, hJ, Int.cast_mul]
      calc (jacobiSym (x : ℤ) p : ℂ) * eMod p (y : ℤ)
          = (jacobiSym (x : ℤ) p : ℂ) * ((jacobiSym m p : ℂ) * (jacobiSym m p : ℂ)) * eMod p (y : ℤ) := by
              rw [hJm_sq, mul_one]
        _ = (jacobiSym m p : ℂ) * ((jacobiSym (x : ℤ) p : ℂ) * (jacobiSym m p : ℂ) * eMod p (y : ℤ)) := by ring

private lemma gPrime_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    gPrime p ^ 2 = (jacobiSym (-1 : ℤ) p : ℂ) * (p : ℂ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [sq]
  unfold gPrime
  rw [Finset.sum_mul]
  have h1 : ∀ x ∈ Finset.range p,
      (jacobiSym (x : ℤ) p : ℂ) * eMod p x * (∑ y ∈ Finset.range p, (jacobiSym (y : ℤ) p : ℂ) * eMod p y) =
      if x = 0 then 0 else
        ∑ t ∈ Finset.range p, (jacobiSym (t : ℤ) p : ℂ) * eMod p ((x : ℤ) * (1 + t)) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      have hJ0 : jacobiSym 0 p = 0 := jacobiSym.zero_left hp.one_lt
      simp [hJ0]
    · rw [if_neg hx0, Finset.mul_sum]
      have hxZ : (x : ZMod p) ≠ 0 := by
        intro h0
        have := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt (Finset.mem_range.1 hx), ZMod.val_zero] at this
        exact hx0 this
      have hJx_sq : (jacobiSym (x : ℤ) p : ℂ) * (jacobiSym (x : ℤ) p : ℂ) = 1 := by
        have hcop : Nat.Coprime x p := (hp.coprime_iff_not_dvd.2 (fun h =>
          hx0 (Nat.eq_zero_of_dvd_of_lt h (Finset.mem_range.1 hx)))).symm
        have hsq : jacobiSym (x : ℤ) p ^ 2 = 1 := jacobiSym.sq_one (by simpa using hcop)
        have hC : ((jacobiSym (x : ℤ) p ^ 2 : ℤ) : ℂ) = 1 := by exact_mod_cast hsq
        simpa [sq] using hC
      refine Finset.sum_bij (fun y _ => ((y : ZMod p) * (x : ZMod p)⁻¹).val) ?_ ?_ ?_ ?_
      · intro y _; exact Finset.mem_range.2 (ZMod.val_lt _)
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 : y₁ < p := Finset.mem_range.1 hy₁
        have h2 : y₂ < p := Finset.mem_range.1 hy₂
        have heqZ : (y₁ : ZMod p) * (x : ZMod p)⁻¹ = (y₂ : ZMod p) * (x : ZMod p)⁻¹ := by
          rw [← ZMod.natCast_zmod_val ((y₁ : ZMod p) * (x : ZMod p)⁻¹),
              ← ZMod.natCast_zmod_val ((y₂ : ZMod p) * (x : ZMod p)⁻¹), heq]
        have hyZ : (y₁ : ZMod p) = (y₂ : ZMod p) := mul_right_cancel₀ (inv_ne_zero hxZ) heqZ
        have := congrArg ZMod.val hyZ
        rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
      · intro t ht
        let yZ : ZMod p := (x : ZMod p) * (t : ZMod p)
        refine ⟨yZ.val, Finset.mem_range.2 (ZMod.val_lt _), ?_⟩
        rw [ZMod.natCast_zmod_val]
        dsimp only [yZ]
        rw [mul_comm (x : ZMod p), mul_assoc, mul_inv_cancel₀ hxZ, mul_one,
            ZMod.val_natCast_of_lt (Finset.mem_range.1 ht)]
      · intro y _
        let t := ((y : ZMod p) * (x : ZMod p)⁻¹).val
        have hxt_mod : ((x : ℤ) * (t : ℤ)) % (p : ℤ) = (y : ℤ) % (p : ℤ) := by
          have hZ : (((x : ℤ) * (t : ℤ) : ℤ) : ZMod p) = ((y : ℤ) : ZMod p) := by
            dsimp only [t]
            push_cast
            rw [ZMod.natCast_zmod_val, mul_comm (y : ZMod p), ← mul_assoc, mul_inv_cancel₀ hxZ, one_mul]
          exact Int.modEq_iff_dvd.2 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hZ)
        have heMod : eMod p x * eMod p y = eMod p ((x : ℤ) * (1 + t)) := by
          rw [← eMod_add]
          have hdvd : (p : ℤ) ∣ (x : ℤ) * (1 + t) - ((x : ℤ) + y) := by
            have h1 : (x : ℤ) * (1 + t) - ((x : ℤ) + y) = (x : ℤ) * t - y := by ring
            rw [h1]
            exact Int.modEq_iff_dvd.1 hxt_mod.symm
          rcases hdvd with ⟨q, hq⟩
          have h2 : (x : ℤ) * (1 + t) = ((x : ℤ) + y) + q * p := by linarith
          rw [h2, eMod_periodic hp.one_le]
        have hJ : jacobiSym (y : ℤ) p = jacobiSym (x : ℤ) p * jacobiSym (t : ℤ) p := by
          rw [jacobiSym.mod_left' hxt_mod.symm, jacobiSym.mul_left]
        rw [hJ, Int.cast_mul]
        calc (jacobiSym (x : ℤ) p : ℂ) * eMod p x * (((jacobiSym (x : ℤ) p : ℂ) * (jacobiSym (t : ℤ) p : ℂ)) * eMod p y)
            = ((jacobiSym (x : ℤ) p : ℂ) * (jacobiSym (x : ℤ) p : ℂ)) * (jacobiSym (t : ℤ) p : ℂ) * (eMod p x * eMod p y) := by ring
          _ = (jacobiSym (t : ℤ) p : ℂ) * eMod p ((x : ℤ) * (1 + t)) := by rw [hJx_sq, one_mul, heMod]
  rw [Finset.sum_congr rfl h1]
  have hpos : p = (p - 1) + 1 := by have := hp.pos; omega
  have hdrop : (∑ x ∈ Finset.range p, if x = 0 then (0 : ℂ) else
      ∑ t ∈ Finset.range p, (jacobiSym (t : ℤ) p : ℂ) * eMod p ((x : ℤ) * (1 + t))) =
      ∑ t ∈ Finset.range p, (jacobiSym (t : ℤ) p : ℂ) *
        ((∑ x ∈ Finset.range p, eMod p ((x : ℤ) * (1 + t))) - 1) := by
    have hsplit : ∀ x ∈ Finset.range p,
        (if x = 0 then (0 : ℂ) else ∑ t ∈ Finset.range p, (jacobiSym (t : ℤ) p : ℂ) * eMod p ((x : ℤ) * (1 + t))) =
        (∑ t ∈ Finset.range p, (jacobiSym (t : ℤ) p : ℂ) * eMod p ((x : ℤ) * (1 + t))) -
        (if x = 0 then ∑ t ∈ Finset.range p, (jacobiSym (t : ℤ) p : ℂ) * eMod p ((x : ℤ) * (1 + t)) else 0) := by
      intro x _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_range.2 hp.pos)]
    simp only [Nat.cast_zero, zero_mul, eMod_zero, mul_one]
    rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum]; ring
  rw [hdrop]
  have heval : ∀ t ∈ Finset.range p,
      (jacobiSym (t : ℤ) p : ℂ) * ((∑ x ∈ Finset.range p, eMod p ((x : ℤ) * (1 + t))) - 1) =
      (if t = p - 1 then (jacobiSym (t : ℤ) p : ℂ) * (p : ℂ) else 0) - (jacobiSym (t : ℤ) p : ℂ) := by
    intro t ht
    rw [sum_eMod_range hp.one_le]
    have htlt : t < p := Finset.mem_range.1 ht
    have hiff : (p : ℤ) ∣ 1 + (t : ℤ) ↔ t = p - 1 := by
      constructor
      · rintro ⟨q, hq⟩
        have hpos1 : 1 ≤ 1 + (t : ℤ) := by omega
        have hle1 : 1 + (t : ℤ) ≤ (p : ℤ) := by omega
        have hq1 : q = 1 := by nlinarith
        subst hq1
        omega
      · rintro rfl; exact ⟨1, by omega⟩
    by_cases h : t = p - 1
    · rw [if_pos (hiff.2 h), if_pos h]; ring
    · rw [if_neg (mt hiff.1 h), if_neg h]; ring
  rw [Finset.sum_congr rfl heval, Finset.sum_sub_distrib, sum_jacobi_prime_eq_zero hp hp2, sub_zero,
      Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by have := hp.pos; omega))]
  congr 1
  have hmod : ((p - 1 : ℕ) : ℤ) % (p : ℤ) = (-1 : ℤ) % (p : ℤ) := by
    have h1 : ((p - 1 : ℕ) : ℤ) = (-1 : ℤ) + (p : ℤ) * 1 := by have := hp.pos; omega
    rw [h1, Int.add_mul_emod_self_left]
  rw [jacobiSym.mod_left' hmod]

private lemma gPrime_eq_sign_sqrt {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      gPrime p = (ε : ℂ) * (if p % 4 = 3 then Complex.I else 1) * (Real.sqrt p : ℂ) := by
  have hsq := gPrime_sq hp hp2
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hrt : ((Real.sqrt p : ℂ)) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hp_odd) with h1 | h3
  · have hJ : jacobiSym (-1 : ℤ) p = 1 := by
      rw [jacobiSym.at_neg_one hp_odd, ZMod.χ₄_nat_mod_four, h1]; decide
    rw [hJ, Int.cast_one, one_mul, ← hrt] at hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩; simp [h1, h]
    · refine ⟨-1, Or.inr rfl, ?_⟩; simp [h1, h]
  · have hJ : jacobiSym (-1 : ℤ) p = -1 := by
      rw [jacobiSym.at_neg_one hp_odd, ZMod.χ₄_nat_mod_four, h3]; decide
    rw [hJ, Int.cast_neg, Int.cast_one, neg_one_mul] at hsq
    have hrhs : -(p : ℂ) = (Complex.I * (Real.sqrt p : ℂ)) ^ 2 := by
      rw [mul_pow, Complex.I_sq, hrt]; ring
    rw [hrhs] at hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩; simp [h3, h]
    · refine ⟨-1, Or.inr rfl, ?_⟩; simp [h3, h]

/-! ### Odd squarefree Gauss sum via CRT induction -/

private noncomputable def gOdd (b : ℕ) (m : ℤ) : ℂ :=
  ∑ x ∈ Finset.range b, (jacobiSym (x : ℤ) b : ℂ) * eMod b ((x : ℤ) * m)

private lemma gOdd_mul_coprime {b₁ b₂ : ℕ} (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hcop : Nat.Coprime b₁ b₂) (m : ℤ) :
    ∃ u v : ℤ, u * (b₂ : ℤ) + v * (b₁ : ℤ) = 1 ∧
      gOdd (b₁ * b₂) m = gOdd b₁ (u * m) * gOdd b₂ (v * m) := by
  let u := Nat.gcdA b₂ b₁
  let v := Nat.gcdB b₂ b₁
  have hbez : u * (b₂ : ℤ) + v * (b₁ : ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab b₂ b₁
    rw [hcop.symm.gcd_eq_one] at h
    push_cast at h
    linarith
  refine ⟨u, v, hbez, ?_⟩
  unfold gOdd
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have : NeZero b₁ := ⟨by omega⟩
  have : NeZero b₂ := ⟨by omega⟩
  have : NeZero (b₁ * b₂) := ⟨by positivity⟩
  refine Finset.sum_bij (fun x _ => (x % b₁, x % b₂)) ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.mod_lt x hb₁),
      Finset.mem_range.2 (Nat.mod_lt x hb₂)⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 : x₁ < b₁ * b₂ := Finset.mem_range.1 hx₁
    have h2 : x₂ < b₁ * b₂ := Finset.mem_range.1 hx₂
    have he1 : x₁ % b₁ = x₂ % b₁ := congrArg Prod.fst heq
    have he2 : x₁ % b₂ = x₂ % b₂ := congrArg Prod.snd heq
    have hd1 : (b₁ : ℤ) ∣ (x₁ : ℤ) - (x₂ : ℤ) := Int.modEq_iff_dvd.1 (by exact_mod_cast he1.symm)
    have hd2 : (b₂ : ℤ) ∣ (x₁ : ℤ) - (x₂ : ℤ) := Int.modEq_iff_dvd.1 (by exact_mod_cast he2.symm)
    have hcopZ : IsCoprime (b₁ : ℤ) (b₂ : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]; exact hcop
    have hd12 : ((b₁ * b₂ : ℕ) : ℤ) ∣ (x₁ : ℤ) - (x₂ : ℤ) := by
      rw [Nat.cast_mul]; exact hcopZ.mul_dvd hd1 hd2
    rcases hd12 with ⟨q, hq⟩
    have h1Z : (x₁ : ℤ) < ((b₁ * b₂ : ℕ) : ℤ) := by exact_mod_cast h1
    have h2Z : (x₂ : ℤ) < ((b₁ * b₂ : ℕ) : ℤ) := by exact_mod_cast h2
    have hposZ : (0 : ℤ) < ((b₁ * b₂ : ℕ) : ℤ) := by positivity
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega
  · rintro ⟨r₁, r₂⟩ hy
    rcases Finset.mem_product.1 hy with ⟨hr₁, hr₂⟩
    have hr1 : r₁ < b₁ := Finset.mem_range.1 hr₁
    have hr2 : r₂ < b₂ := Finset.mem_range.1 hr₂
    let cr := Nat.chineseRemainder hcop r₁ r₂
    refine ⟨cr.1 % (b₁ * b₂), Finset.mem_range.2 (Nat.mod_lt _ (by positivity)), Prod.ext ?_ ?_⟩
    · rw [Nat.mod_mod_of_dvd cr.1 (dvd_mul_right b₁ b₂)]
      have := cr.2.1
      rw [Nat.ModEq, Nat.mod_eq_of_lt hr1] at this
      exact this
    · rw [Nat.mod_mod_of_dvd cr.1 (dvd_mul_left b₂ b₁)]
      have := cr.2.2
      rw [Nat.ModEq, Nat.mod_eq_of_lt hr2] at this
      exact this
  · intro x _
    rw [jacobiSym.mul_right, Int.cast_mul]
    have hJ1 : jacobiSym (x : ℤ) b₁ = jacobiSym ((x % b₁ : ℕ) : ℤ) b₁ := by
      rw [jacobiSym.mod_left (x : ℤ) b₁, Int.natCast_mod]
    have hJ2 : jacobiSym (x : ℤ) b₂ = jacobiSym ((x % b₂ : ℕ) : ℤ) b₂ := by
      rw [jacobiSym.mod_left (x : ℤ) b₂, Int.natCast_mod]
    have heMod : eMod (b₁ * b₂) ((x : ℤ) * m) =
        eMod b₁ (((x % b₁ : ℕ) : ℤ) * (u * m)) * eMod b₂ (((x % b₂ : ℕ) : ℤ) * (v * m)) := by
      have h1 : (x : ℤ) * m = (b₂ : ℤ) * ((x : ℤ) * (u * m)) + (b₁ : ℤ) * ((x : ℤ) * (v * m)) := by
        calc (x : ℤ) * m = (u * (b₂ : ℤ) + v * (b₁ : ℤ)) * ((x : ℤ) * m) := by rw [hbez, one_mul]
          _ = (b₂ : ℤ) * ((x : ℤ) * (u * m)) + (b₁ : ℤ) * ((x : ℤ) * (v * m)) := by ring
      rw [h1, eMod_add]
      have ha1 : eMod (b₁ * b₂) ((b₂ : ℤ) * ((x : ℤ) * (u * m))) = eMod b₁ (((x % b₁ : ℕ) : ℤ) * (u * m)) := by
        rw [mul_comm b₁ b₂, eMod_mul_cancel hb₂]
        have hx1 : (x : ℤ) = ((x % b₁ : ℕ) : ℤ) + ((x / b₁ : ℕ) : ℤ) * (b₁ : ℤ) := by
          have := (Nat.mod_add_div x b₁).symm
          have h' : x = x % b₁ + x / b₁ * b₁ := by linarith
          exact_mod_cast h'
        rw [hx1, show (((x % b₁ : ℕ) : ℤ) + ((x / b₁ : ℕ) : ℤ) * (b₁ : ℤ)) * (u * m) =
            ((x % b₁ : ℕ) : ℤ) * (u * m) + (((x / b₁ : ℕ) : ℤ) * (u * m)) * (b₁ : ℤ) by ring,
            eMod_periodic hb₁]
      have ha2 : eMod (b₁ * b₂) ((b₁ : ℤ) * ((x : ℤ) * (v * m))) = eMod b₂ (((x % b₂ : ℕ) : ℤ) * (v * m)) := by
        rw [eMod_mul_cancel hb₁]
        have hx2 : (x : ℤ) = ((x % b₂ : ℕ) : ℤ) + ((x / b₂ : ℕ) : ℤ) * (b₂ : ℤ) := by
          have := (Nat.mod_add_div x b₂).symm
          have h' : x = x % b₂ + x / b₂ * b₂ := by linarith
          exact_mod_cast h'
        rw [hx2, show (((x % b₂ : ℕ) : ℤ) + ((x / b₂ : ℕ) : ℤ) * (b₂ : ℤ)) * (v * m) =
            ((x % b₂ : ℕ) : ℤ) * (v * m) + (((x / b₂ : ℕ) : ℤ) * (v * m)) * (b₂ : ℤ) by ring,
            eMod_periodic hb₂]
      rw [ha1, ha2]
    rw [hJ1, hJ2, heMod]
    ring

private lemma gOdd_sqfree {b : ℕ} (hb : Odd b) (hsq : Squarefree b) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ m : ℤ,
      gOdd b m = (ε : ℂ) * (if b % 4 = 3 then Complex.I else 1) * (Real.sqrt b : ℂ) * (jacobiSym m b : ℂ) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    have hb_pos : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with rfl | hpos
      · exact absurd hb (by decide)
      · exact hpos
    by_cases hb1 : b = 1
    · subst hb1
      refine ⟨1, Or.inl rfl, fun m => ?_⟩
      simp [gOdd, eMod_zero]
    · let p := b.minFac
      have hp : p.Prime := Nat.minFac_prime hb1
      have hpb : p ∣ b := Nat.minFac_dvd b
      let b' := b / p
      have hbeq : b = p * b' := (Nat.mul_div_cancel' hpb).symm
      have hp2 : p ≠ 2 := by
        intro h2
        rw [h2] at hpb
        exact absurd (even_iff_two_dvd.2 hpb) (Nat.not_even_iff_odd.2 hb)
      have hp_odd : Odd p := hp.odd_of_ne_two hp2
      have hb'_odd : Odd b' := by
        rw [hbeq] at hb
        exact (Nat.odd_mul.1 hb).2
      have hsq_b' : Squarefree b' := fun x hx => hsq x (dvd_trans hx ⟨p, by linarith⟩)
      have hndvd : ¬ p ∣ b' := by
        intro h
        have hpp : p * p ∣ b := by rw [hbeq]; exact mul_dvd_mul_left p h
        exact hp.not_isUnit (hsq p hpp)
      have hcop : Nat.Coprime p b' := hp.coprime_iff_not_dvd.2 hndvd
      have hb'_pos : 1 ≤ b' := by
        rcases Nat.eq_zero_or_pos b' with h0 | hpos
        · rw [h0, mul_zero] at hbeq; omega
        · exact hpos
      have hb'_lt : b' < b := by
        rw [hbeq]
        exact lt_mul_of_one_lt_left hb'_pos hp.one_lt
      obtain ⟨ε₂, hε₂, hih⟩ := ih b' hb'_lt hb'_odd hsq_b'
      obtain ⟨ε₁, hε₁, hg₁⟩ := gPrime_eq_sign_sqrt hp hp2
      let u := Nat.gcdA b' p
      let v := Nat.gcdB b' p
      have hbez : u * (b' : ℤ) + v * (p : ℤ) = 1 := by
        have h := Nat.gcd_eq_gcd_ab b' p
        rw [hcop.symm.gcd_eq_one] at h; push_cast at h; linarith
      have hJu : jacobiSym u p = 1 ∨ jacobiSym u p = -1 := by
        refine jacobiSym.eq_one_or_neg_one ?_
        have hcop_u : IsCoprime u (p : ℤ) := ⟨b', v, by linarith⟩
        exact Int.isCoprime_iff_gcd_eq_one.1 hcop_u
      have hJv : jacobiSym v b' = 1 ∨ jacobiSym v b' = -1 := by
        refine jacobiSym.eq_one_or_neg_one ?_
        have hcop_v : IsCoprime v (b' : ℤ) := ⟨p, u, by linarith⟩
        exact Int.isCoprime_iff_gcd_eq_one.1 hcop_v
      let sI : ℤ := if p % 4 = 3 ∧ b' % 4 = 3 then -1 else 1
      let ε : ℤ := ε₁ * ε₂ * jacobiSym u p * jacobiSym v b' * sI
      have hε : ε = 1 ∨ ε = -1 := by
        dsimp only [ε, sI]
        rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;>
        rcases hJu with h1 | h1 <;> rcases hJv with h2 | h2 <;>
        rw [h1, h2] <;> split_ifs <;> decide
      refine ⟨ε, hε, fun m => ?_⟩
      obtain ⟨u', v', hbez', hmul⟩ := gOdd_mul_coprime hp.one_le hb'_pos hcop m
      -- Wait: u', v' are literally Nat.gcdA b' p and Nat.gcdB b' p! Better: just check u' = u, v' = v or prove equality directly from hbez'
      have hu_mod : u' % (p : ℤ) = u % (p : ℤ) := by
        have h1 : (u' - u) * (b' : ℤ) = (v - v') * (p : ℤ) := by linarith
        have hdvd : (p : ℤ) ∣ (u' - u) * (b' : ℤ) := ⟨v - v', by linarith⟩
        have hcopZ : IsCoprime (p : ℤ) (b' : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 (by simpa using hcop)
        exact (Int.modEq_iff_dvd.2 (hcopZ.dvd_of_dvd_mul_right hdvd)).symm
      have hv_mod : v' % (b' : ℤ) = v % (b' : ℤ) := by
        have h1 : (v' - v) * (p : ℤ) = (u - u') * (b' : ℤ) := by linarith
        have hdvd : (b' : ℤ) ∣ (v' - v) * (p : ℤ) := ⟨u - u', by linarith⟩
        have hcopZ : IsCoprime (b' : ℤ) (p : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 (by simpa using hcop.symm)
        exact (Int.modEq_iff_dvd.2 (hcopZ.dvd_of_dvd_mul_right hdvd)).symm
      have hJu' : jacobiSym u' p = jacobiSym u p := jacobiSym.mod_left' hu_mod
      have hJv' : jacobiSym v' b' = jacobiSym v b' := jacobiSym.mod_left' hv_mod
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero b' := ⟨by omega⟩
      rw [hbeq, hmul, show gOdd p (u' * m) = (jacobiSym (u' * m) p : ℂ) * gPrime p from gPrime_mul hp hp2 (u' * m),
          hg₁, hih (v' * m), jacobiSym.mul_left, jacobiSym.mul_left, hJu', hJv',
          jacobiSym.mul_right, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p), Complex.ofReal_mul]
      have hI_prod :
          (if p % 4 = 3 then Complex.I else 1) * (if b' % 4 = 3 then Complex.I else 1) =
          (sI : ℂ) * (if (p * b') % 4 = 3 then Complex.I else 1) := by
        dsimp only [sI]
        rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hp_odd) with hp1 | hp3 <;>
        rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hb'_odd) with hb1' | hb3' <;>
        have hpm : (p * b') % 4 = (p % 4 * (b' % 4)) % 4 := Nat.mul_mod p b' 4
        · rw [hpm, hp1, hb1']; simp
        · rw [hpm, hp1, hb3']; simp
        · rw [hpm, hp3, hb1']; simp
        · rw [hpm, hp3, hb3']; simp
      dsimp only [ε]
      push_cast
      calc (jacobiSym u p : ℂ) * (jacobiSym m p : ℂ) *
            ((ε₁ : ℂ) * (if p % 4 = 3 then Complex.I else 1) * (Real.sqrt p : ℂ)) *
            ((ε₂ : ℂ) * (if b' % 4 = 3 then Complex.I else 1) * (Real.sqrt b' : ℂ) *
              ((jacobiSym v b' : ℂ) * (jacobiSym m b' : ℂ)))
          = (ε₁ : ℂ) * (ε₂ : ℂ) * (jacobiSym u p : ℂ) * (jacobiSym v b' : ℂ) *
            ((if p % 4 = 3 then Complex.I else 1) * (if b' % 4 = 3 then Complex.I else 1)) *
            ((Real.sqrt p : ℂ) * (Real.sqrt b' : ℂ)) * ((jacobiSym m p : ℂ) * (jacobiSym m b' : ℂ)) := by ring
        _ = (ε₁ : ℂ) * (ε₂ : ℂ) * (jacobiSym u p : ℂ) * (jacobiSym v b' : ℂ) * (sI : ℂ) *
            (if (p * b') % 4 = 3 then Complex.I else 1) *
            ((Real.sqrt p : ℂ) * (Real.sqrt b' : ℂ)) * ((jacobiSym m p : ℂ) * (jacobiSym m b' : ℂ)) := by
              rw [hI_prod]; ring

/-! ### Part 4b: 2-part Gauss sums, squarefree CRT, and general lifting `a = s^2 * b` -/

lemma exists_sq_mul_sqfree (a : ℕ) (ha : 1 ≤ a) :
    ∃ s b : ℕ, 1 ≤ s ∧ 1 ≤ b ∧ Squarefree b ∧ a = s ^ 2 * b := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hsq : Squarefree a
    · exact ⟨1, a, le_rfl, ha, hsq, by ring⟩
    · rw [Squarefree] at hsq
      push Not at hsq
      obtain ⟨x, ⟨k, hk⟩, hnu⟩ := hsq
      have hx0 : x ≠ 0 := by
        intro h0; rw [h0, zero_mul, zero_mul] at hk; omega
      have hx1 : x ≠ 1 := fun h1 => hnu (by rw [h1]; exact isUnit_one)
      have hx2 : 2 ≤ x := by omega
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        rw [hk0', mul_zero] at hk; omega
      have hka : k < a := by
        have h4 : 4 ≤ x * x := by nlinarith
        nlinarith
      obtain ⟨s', b, hs', hb, hsqb, hk_eq⟩ := ih k hka hk1
      refine ⟨x * s', b, Nat.mul_pos (by omega) hs', hb, hsqb, ?_⟩
      rw [hk, hk_eq]; ring

private lemma eMod_mod_int {M : ℕ} (hM : 1 ≤ M) (m : ℤ) :
    eMod M m = eMod M (m % (M : ℤ)) := by
  have h : m = m % (M : ℤ) + (m / (M : ℤ)) * (M : ℤ) := by
    linarith [Int.emod_add_mul_ediv m (M : ℤ)]
  conv_lhs => rw [h]
  exact eMod_periodic hM _ _

private lemma eMod_nat_pow (M k : ℕ) : eMod M (k : ℤ) = (eMod M 1) ^ k := by
  induction k with
  | zero => simp [eMod_zero]
  | succ k ih =>
    rw [Nat.cast_succ, eMod_add, ih, pow_succ]

private lemma eMod_four_one : eMod 4 1 = Complex.I := by
  unfold eMod
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) =
      (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]

private lemma eMod_eight_one :
    eMod 8 1 = (Real.sqrt 2 / 2 : ℂ) + (Real.sqrt 2 / 2 : ℂ) * Complex.I := by
  unfold eMod
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((8 : ℕ) : ℂ) =
      ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

private noncomputable def gTwo (M : ℕ) (ψ : ℕ → ℤ) (m : ℤ) : ℂ :=
  ∑ r ∈ Finset.range M, (ψ r : ℂ) * eMod M ((r : ℤ) * m)

private def psi4Triv (r : ℕ) : ℤ := if Odd r then 1 else 0
private def psi4Alt (r : ℕ) : ℤ := if Odd r then ZMod.χ₄ r else 0
private def psi8Even (r : ℕ) : ℤ := if Odd r then ZMod.χ₈ r else 0
private def psi8Odd (r : ℕ) : ℤ := if Odd r then ZMod.χ₄ r * ZMod.χ₈ r else 0

private def wTwo4Triv (m : ℤ) : ℤ :=
  if m % 4 = 0 then 1 else if m % 4 = 2 then -1 else 0

private def wTwo4Alt (m : ℤ) : ℤ :=
  if m % 4 = 1 then 1 else if m % 4 = 3 then -1 else 0

private def wTwo8Even (m : ℤ) : ℤ :=
  if m % 8 = 1 ∨ m % 8 = 7 then 1 else if m % 8 = 3 ∨ m % 8 = 5 then -1 else 0

private def wTwo8Odd (m : ℤ) : ℤ :=
  if m % 8 = 1 ∨ m % 8 = 3 then 1 else if m % 8 = 5 ∨ m % 8 = 7 then -1 else 0

private lemma gTwo4_triv (m : ℤ) :
    gTwo 4 psi4Triv m = 2 * (wTwo4Triv m : ℂ) := by
  unfold gTwo psi4Triv wTwo4Triv
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : ¬ Odd (0 : ℕ) := by decide
  have h1 : Odd (1 : ℕ) := by decide
  have h2 : ¬ Odd (2 : ℕ) := by decide
  have h3 : Odd (3 : ℕ) := by decide
  simp only [h0, h1, h2, h3, ↓reduceIte, Int.cast_zero, Int.cast_one, Nat.cast_one, Nat.cast_ofNat,
      zero_mul, one_mul, add_zero, zero_add]
  let r := m % 4
  have hr0 : 0 ≤ r := Int.emod_nonneg m (by decide)
  have hr4 : r < 4 := Int.emod_lt_of_pos m (by decide)
  have hmodk : ∀ k : ℤ, eMod 4 (k * m) = eMod 4 (k * r) := fun k => by
    rw [eMod_mod_int (by omega : 1 ≤ 4) (k * m), eMod_mod_int (by omega : 1 ≤ 4) (k * r)]
    congr 1; dsimp only [r]
    rw [show ((4 : ℕ) : ℤ) = 4 by rfl]
    simp only [Int.mul_emod, Int.emod_emod]
  have h1m : eMod 4 m = eMod 4 (1 * m) := by rw [one_mul]
  rw [h1m, hmodk 1, hmodk 3]
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hcases with hr | hr | hr | hr
  · change eMod 4 (1 * r) + eMod 4 (3 * r) = 2 * ((if r = 0 then (1 : ℤ) else if r = 2 then -1 else 0 : ℤ) : ℂ)
    rw [hr]; simp [eMod_zero]; norm_num
  · change eMod 4 (1 * r) + eMod 4 (3 * r) = 2 * ((if r = 0 then (1 : ℤ) else if r = 2 then -1 else 0 : ℤ) : ℂ)
    rw [hr, show (1 : ℤ) * 1 = ((1 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 1 = ((3 : ℕ) : ℤ) by rfl,
        eMod_nat_pow, eMod_nat_pow, eMod_four_one]
    simp [pow_succ]
  · change eMod 4 (1 * r) + eMod 4 (3 * r) = 2 * ((if r = 0 then (1 : ℤ) else if r = 2 then -1 else 0 : ℤ) : ℂ)
    rw [hr, show (1 : ℤ) * 2 = ((2 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 2 = ((6 : ℕ) : ℤ) by rfl,
        eMod_nat_pow, eMod_nat_pow, eMod_four_one]
    simp [pow_succ]; ring
  · change eMod 4 (1 * r) + eMod 4 (3 * r) = 2 * ((if r = 0 then (1 : ℤ) else if r = 2 then -1 else 0 : ℤ) : ℂ)
    rw [hr, show (1 : ℤ) * 3 = ((3 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 3 = ((9 : ℕ) : ℤ) by rfl,
        eMod_nat_pow, eMod_nat_pow, eMod_four_one]
    simp [pow_succ]

private lemma gTwo4_alt (m : ℤ) :
    gTwo 4 psi4Alt m = 2 * Complex.I * (wTwo4Alt m : ℂ) := by
  unfold gTwo psi4Alt wTwo4Alt
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : ¬ Odd (0 : ℕ) := by decide
  have h1 : Odd (1 : ℕ) := by decide
  have h2 : ¬ Odd (2 : ℕ) := by decide
  have h3 : Odd (3 : ℕ) := by decide
  have hc1 : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
  have hc3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  simp only [h0, h1, h2, h3, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat, hc1, hc3,
      Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_one_mul, add_zero, zero_add]
  let r := m % 4
  have hr0 : 0 ≤ r := Int.emod_nonneg m (by decide)
  have hr4 : r < 4 := Int.emod_lt_of_pos m (by decide)
  have hmodk : ∀ k : ℤ, eMod 4 (k * m) = eMod 4 (k * r) := fun k => by
    rw [eMod_mod_int (by omega : 1 ≤ 4) (k * m), eMod_mod_int (by omega : 1 ≤ 4) (k * r)]
    congr 1; dsimp only [r]
    rw [show ((4 : ℕ) : ℤ) = 4 by rfl]
    simp only [Int.mul_emod, Int.emod_emod]
  have h1m : eMod 4 m = eMod 4 (1 * m) := by rw [one_mul]
  rw [h1m, hmodk 1, hmodk 3]
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hcases with hr | hr | hr | hr
  · change eMod 4 (1 * r) + -eMod 4 (3 * r) = 2 * Complex.I * ((if r = 1 then (1 : ℤ) else if r = 3 then -1 else 0 : ℤ) : ℂ)
    rw [hr]; simp [eMod_zero]
  · change eMod 4 (1 * r) + -eMod 4 (3 * r) = 2 * Complex.I * ((if r = 1 then (1 : ℤ) else if r = 3 then -1 else 0 : ℤ) : ℂ)
    rw [hr, show (1 : ℤ) * 1 = ((1 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 1 = ((3 : ℕ) : ℤ) by rfl,
        eMod_nat_pow, eMod_nat_pow, eMod_four_one]
    simp [pow_succ]; ring
  · change eMod 4 (1 * r) + -eMod 4 (3 * r) = 2 * Complex.I * ((if r = 1 then (1 : ℤ) else if r = 3 then -1 else 0 : ℤ) : ℂ)
    rw [hr, show (1 : ℤ) * 2 = ((2 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 2 = ((6 : ℕ) : ℤ) by rfl,
        eMod_nat_pow, eMod_nat_pow, eMod_four_one]
    simp [pow_succ]
  · change eMod 4 (1 * r) + -eMod 4 (3 * r) = 2 * Complex.I * ((if r = 1 then (1 : ℤ) else if r = 3 then -1 else 0 : ℤ) : ℂ)
    rw [hr, show (1 : ℤ) * 3 = ((3 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 3 = ((9 : ℕ) : ℤ) by rfl,
        eMod_nat_pow, eMod_nat_pow, eMod_four_one]
    simp [pow_succ]; ring

private lemma zeta8_props :
    let ζ := eMod 8 1
    ζ ^ 2 = Complex.I ∧ ζ ^ 4 = -1 ∧
    (1 - Complex.I) * ζ = (Real.sqrt 2 : ℂ) ∧
    (1 + Complex.I) * ζ = Complex.I * (Real.sqrt 2 : ℂ) := by
  intro ζ
  have hζ : ζ = (Real.sqrt 2 / 2 : ℂ) + (Real.sqrt 2 / 2 : ℂ) * Complex.I := eMod_eight_one
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2 : ζ ^ 2 = Complex.I := by
    rw [hζ]
    linear_combination (Complex.I / 2) * hsq2 + ((Real.sqrt 2 : ℂ) ^ 2 / 4) * Complex.I_sq
  have h4 : ζ ^ 4 = -1 := by
    rw [show ζ ^ 4 = (ζ ^ 2) ^ 2 by ring, h2, Complex.I_sq]
  have he : (1 - Complex.I) * ζ = (Real.sqrt 2 : ℂ) := by
    rw [hζ]
    linear_combination -(Real.sqrt 2 / 2 : ℂ) * Complex.I_sq
  have ho : (1 + Complex.I) * ζ = Complex.I * (Real.sqrt 2 : ℂ) := by
    rw [hζ]
    linear_combination (Real.sqrt 2 / 2 : ℂ) * Complex.I_sq
  exact ⟨h2, h4, he, ho⟩

private lemma eMod_eight_pow_red (n : ℕ) :
    eMod 8 (n : ℤ) = (eMod 8 1) ^ (n % 8) := by
  rw [eMod_mod_int (by omega), show (n : ℤ) % ((8 : ℕ) : ℤ) = ((n % 8 : ℕ) : ℤ) by
    rw [← Int.natCast_mod], eMod_nat_pow]

private lemma gTwo8_even (m : ℤ) :
    gTwo 8 psi8Even m = 2 * (Real.sqrt 2 : ℂ) * (wTwo8Even m : ℂ) := by
  unfold gTwo psi8Even wTwo8Even
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hp0 : ¬ Odd (0 : ℕ) := by decide
  have hp1 : Odd (1 : ℕ) := by decide
  have hp2 : ¬ Odd (2 : ℕ) := by decide
  have hp3 : Odd (3 : ℕ) := by decide
  have hp4 : ¬ Odd (4 : ℕ) := by decide
  have hp5 : Odd (5 : ℕ) := by decide
  have hp6 : ¬ Odd (6 : ℕ) := by decide
  have hp7 : Odd (7 : ℕ) := by decide
  have hc1 : ZMod.χ₈ (1 : ZMod 8) = 1 := by decide
  have hc3 : ZMod.χ₈ (3 : ZMod 8) = -1 := by decide
  have hc5 : ZMod.χ₈ (5 : ZMod 8) = -1 := by decide
  have hc7 : ZMod.χ₈ (7 : ZMod 8) = 1 := by decide
  simp only [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat,
      hc1, hc3, hc5, hc7, Int.cast_zero, Int.cast_one, Int.cast_neg,
      zero_mul, one_mul, neg_one_mul, add_zero, zero_add]
  let r := m % 8
  have hr0 : 0 ≤ r := Int.emod_nonneg m (by decide)
  have hr8 : r < 8 := Int.emod_lt_of_pos m (by decide)
  have hmodk : ∀ k : ℤ, eMod 8 (k * m) = eMod 8 (k * r) := fun k => by
    rw [eMod_mod_int (by omega : 1 ≤ 8) (k * m), eMod_mod_int (by omega : 1 ≤ 8) (k * r)]
    congr 1; dsimp only [r]
    rw [show ((8 : ℕ) : ℤ) = 8 by rfl]
    simp only [Int.mul_emod, Int.emod_emod]
  have h1m : eMod 8 m = eMod 8 (1 * m) := by rw [one_mul]
  rw [h1m, hmodk 1, hmodk 3, hmodk 5, hmodk 7]
  obtain ⟨hζ2, hζ4, hζe, _⟩ := zeta8_props
  set ζ := eMod 8 1
  have hζ3 : ζ ^ 3 = Complex.I * ζ := by rw [show ζ ^ 3 = ζ ^ 2 * ζ by ring, hζ2]
  have hζ5 : ζ ^ 5 = -ζ := by rw [show ζ ^ 5 = ζ ^ 4 * ζ by ring, hζ4]; ring
  have hζ6 : ζ ^ 6 = -Complex.I := by rw [show ζ ^ 6 = ζ ^ 4 * ζ ^ 2 by ring, hζ4, hζ2]; ring
  have hζ7 : ζ ^ 7 = -Complex.I * ζ := by rw [show ζ ^ 7 = ζ ^ 4 * ζ ^ 3 by ring, hζ4, hζ3]; ring
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  change eMod 8 (1 * r) + -eMod 8 (3 * r) + -eMod 8 (5 * r) + eMod 8 (7 * r) =
      2 * (Real.sqrt 2 : ℂ) *
        ((if r = 1 ∨ r = 7 then (1 : ℤ) else if r = 3 ∨ r = 5 then -1 else 0 : ℤ) : ℂ)
  rcases hcases with hr | hr | hr | hr | hr | hr | hr | hr <;> rw [hr]
  · simp [eMod_zero]
  · simp only [show (1 : ℤ) * 1 = ((1 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 1 = ((3 : ℕ) : ℤ) by rfl,
      show (5 : ℤ) * 1 = ((5 : ℕ) : ℤ) by rfl, show (7 : ℤ) * 1 = ((7 : ℕ) : ℤ) by rfl,
      eMod_eight_pow_red]
    change ζ ^ 1 + -(ζ ^ 3) + -(ζ ^ 5) + ζ ^ 7 = 2 * (Real.sqrt 2 : ℂ) * ((1 : ℤ) : ℂ)
    rw [pow_one, hζ3, hζ5, hζ7, ← hζe]; ring
  · simp only [show (1 : ℤ) * 2 = ((2 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 2 = ((6 : ℕ) : ℤ) by rfl,
      show (5 : ℤ) * 2 = ((10 : ℕ) : ℤ) by rfl, show (7 : ℤ) * 2 = ((14 : ℕ) : ℤ) by rfl,
      eMod_eight_pow_red]
    change ζ ^ 2 + -(ζ ^ 6) + -(ζ ^ 2) + ζ ^ 6 = 2 * (Real.sqrt 2 : ℂ) * ((0 : ℤ) : ℂ)
    ring
  · simp only [show (1 : ℤ) * 3 = ((3 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 3 = ((9 : ℕ) : ℤ) by rfl,
      show (5 : ℤ) * 3 = ((15 : ℕ) : ℤ) by rfl, show (7 : ℤ) * 3 = ((21 : ℕ) : ℤ) by rfl,
      eMod_eight_pow_red]
    change ζ ^ 3 + -(ζ ^ 1) + -(ζ ^ 7) + ζ ^ 5 = 2 * (Real.sqrt 2 : ℂ) * ((-1 : ℤ) : ℂ)
    rw [pow_one, hζ3, hζ5, hζ7, ← hζe]; push_cast; ring
  · simp only [show (1 : ℤ) * 4 = ((4 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 4 = ((12 : ℕ) : ℤ) by rfl,
      show (5 : ℤ) * 4 = ((20 : ℕ) : ℤ) by rfl, show (7 : ℤ) * 4 = ((28 : ℕ) : ℤ) by rfl,
      eMod_eight_pow_red]
    change ζ ^ 4 + -(ζ ^ 4) + -(ζ ^ 4) + ζ ^ 4 = 2 * (Real.sqrt 2 : ℂ) * ((0 : ℤ) : ℂ)
    ring
  · simp only [show (1 : ℤ) * 5 = ((5 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 5 = ((15 : ℕ) : ℤ) by rfl,
      show (5 : ℤ) * 5 = ((25 : ℕ) : ℤ) by rfl, show (7 : ℤ) * 5 = ((35 : ℕ) : ℤ) by rfl,
      eMod_eight_pow_red]
    change ζ ^ 5 + -(ζ ^ 7) + -(ζ ^ 1) + ζ ^ 3 = 2 * (Real.sqrt 2 : ℂ) * ((-1 : ℤ) : ℂ)
    rw [pow_one, hζ3, hζ5, hζ7, ← hζe]; push_cast; ring
  · simp only [show (1 : ℤ) * 6 = ((6 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 6 = ((18 : ℕ) : ℤ) by rfl,
      show (5 : ℤ) * 6 = ((30 : ℕ) : ℤ) by rfl, show (7 : ℤ) * 6 = ((42 : ℕ) : ℤ) by rfl,
      eMod_eight_pow_red]
    change ζ ^ 6 + -(ζ ^ 2) + -(ζ ^ 6) + ζ ^ 2 = 2 * (Real.sqrt 2 : ℂ) * ((0 : ℤ) : ℂ)
    ring
  · simp only [show (1 : ℤ) * 7 = ((7 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 7 = ((21 : ℕ) : ℤ) by rfl,
      show (5 : ℤ) * 7 = ((35 : ℕ) : ℤ) by rfl, show (7 : ℤ) * 7 = ((49 : ℕ) : ℤ) by rfl,
      eMod_eight_pow_red]
    change ζ ^ 7 + -(ζ ^ 5) + -(ζ ^ 3) + ζ ^ 1 = 2 * (Real.sqrt 2 : ℂ) * ((1 : ℤ) : ℂ)
    rw [pow_one, hζ3, hζ5, hζ7, ← hζe]; push_cast; ring

private lemma gTwo8_odd (m : ℤ) :
    gTwo 8 psi8Odd m = 2 * Complex.I * (Real.sqrt 2 : ℂ) * (wTwo8Odd m : ℂ) := by
  unfold gTwo psi8Odd wTwo8Odd
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hp0 : ¬ Odd (0 : ℕ) := by decide
  have hp1 : Odd (1 : ℕ) := by decide
  have hp2 : ¬ Odd (2 : ℕ) := by decide
  have hp3 : Odd (3 : ℕ) := by decide
  have hp4 : ¬ Odd (4 : ℕ) := by decide
  have hp5 : Odd (5 : ℕ) := by decide
  have hp6 : ¬ Odd (6 : ℕ) := by decide
  have hp7 : Odd (7 : ℕ) := by decide
  have hv1 : ZMod.χ₄ (1 : ZMod 4) * ZMod.χ₈ (1 : ZMod 8) = 1 := by decide
  have hv3 : ZMod.χ₄ (3 : ZMod 4) * ZMod.χ₈ (3 : ZMod 8) = 1 := by decide
  have hv5 : ZMod.χ₄ (5 : ZMod 4) * ZMod.χ₈ (5 : ZMod 8) = -1 := by decide
  have hv7 : ZMod.χ₄ (7 : ZMod 4) * ZMod.χ₈ (7 : ZMod 8) = -1 := by decide
  simp only [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat,
      hv1, hv3, hv5, hv7, Int.cast_zero, Int.cast_one, Int.cast_neg,
      zero_mul, one_mul, neg_one_mul, add_zero, zero_add]
  let r := m % 8
  have hr0 : 0 ≤ r := Int.emod_nonneg m (by decide)
  have hr8 : r < 8 := Int.emod_lt_of_pos m (by decide)
  have hmodk : ∀ k : ℤ, eMod 8 (k * m) = eMod 8 (k * r) := fun k => by
    rw [eMod_mod_int (by omega : 1 ≤ 8) (k * m), eMod_mod_int (by omega : 1 ≤ 8) (k * r)]
    congr 1; dsimp only [r]
    rw [show ((8 : ℕ) : ℤ) = 8 by rfl]
    simp only [Int.mul_emod, Int.emod_emod]
  have h1m : eMod 8 m = eMod 8 (1 * m) := by rw [one_mul]
  rw [h1m, hmodk 1, hmodk 3, hmodk 5, hmodk 7]
  obtain ⟨hζ2, hζ4, _, hζo⟩ := zeta8_props
  set ζ := eMod 8 1
  have hζ3 : ζ ^ 3 = Complex.I * ζ := by rw [show ζ ^ 3 = ζ ^ 2 * ζ by ring, hζ2]
  have hζ5 : ζ ^ 5 = -ζ := by rw [show ζ ^ 5 = ζ ^ 4 * ζ by ring, hζ4]; ring
  have hζ6 : ζ ^ 6 = -Complex.I := by rw [show ζ ^ 6 = ζ ^ 4 * ζ ^ 2 by ring, hζ4, hζ2]; ring
  have hζ7 : ζ ^ 7 = -Complex.I * ζ := by rw [show ζ ^ 7 = ζ ^ 4 * ζ ^ 3 by ring, hζ4, hζ3]; ring
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  change eMod 8 (1 * r) + eMod 8 (3 * r) + -eMod 8 (5 * r) + -eMod 8 (7 * r) =
      2 * Complex.I * (Real.sqrt 2 : ℂ) *
        ((if r = 1 ∨ r = 3 then (1 : ℤ) else if r = 5 ∨ r = 7 then -1 else 0 : ℤ) : ℂ)
  rcases hcases with hr | hr | hr | hr | hr | hr | hr | hr <;> rw [hr]
  · simp [eMod_zero]
  · simp only [show (1 : ℤ) * 1 = ((1 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 1 = ((3 : ℕ) : ℤ) by rfl,
      show (5 : ℤ) * 1 = ((5 : ℕ) : ℤ) by rfl, show (7 : ℤ) * 1 = ((7 : ℕ) : ℤ) by rfl,
      eMod_eight_pow_red]
    change ζ ^ 1 + ζ ^ 3 + -(ζ ^ 5) + -(ζ ^ 7) = 2 * Complex.I * (Real.sqrt 2 : ℂ) * ((1 : ℤ) : ℂ)
    rw [pow_one, hζ3, hζ5, hζ7, show 2 * Complex.I * (Real.sqrt 2 : ℂ) * ((1 : ℤ) : ℂ) = 2 * (Complex.I * (Real.sqrt 2 : ℂ)) by push_cast; ring, ← hζo]; ring
  · simp only [show (1 : ℤ) * 2 = ((2 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 2 = ((6 : ℕ) : ℤ) by rfl,
      show (5 : ℤ) * 2 = ((10 : ℕ) : ℤ) by rfl, show (7 : ℤ) * 2 = ((14 : ℕ) : ℤ) by rfl,
      eMod_eight_pow_red]
    change ζ ^ 2 + ζ ^ 6 + -(ζ ^ 2) + -(ζ ^ 6) = 2 * Complex.I * (Real.sqrt 2 : ℂ) * ((0 : ℤ) : ℂ)
    ring
  · simp only [show (1 : ℤ) * 3 = ((3 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 3 = ((9 : ℕ) : ℤ) by rfl,
      show (5 : ℤ) * 3 = ((15 : ℕ) : ℤ) by rfl, show (7 : ℤ) * 3 = ((21 : ℕ) : ℤ) by rfl,
      eMod_eight_pow_red]
    change ζ ^ 3 + ζ ^ 1 + -(ζ ^ 7) + -(ζ ^ 5) = 2 * Complex.I * (Real.sqrt 2 : ℂ) * ((1 : ℤ) : ℂ)
    rw [pow_one, hζ3, hζ5, hζ7, show 2 * Complex.I * (Real.sqrt 2 : ℂ) * ((1 : ℤ) : ℂ) = 2 * (Complex.I * (Real.sqrt 2 : ℂ)) by push_cast; ring, ← hζo]; ring
  · simp only [show (1 : ℤ) * 4 = ((4 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 4 = ((12 : ℕ) : ℤ) by rfl,
      show (5 : ℤ) * 4 = ((20 : ℕ) : ℤ) by rfl, show (7 : ℤ) * 4 = ((28 : ℕ) : ℤ) by rfl,
      eMod_eight_pow_red]
    change ζ ^ 4 + ζ ^ 4 + -(ζ ^ 4) + -(ζ ^ 4) = 2 * Complex.I * (Real.sqrt 2 : ℂ) * ((0 : ℤ) : ℂ)
    ring
  · simp only [show (1 : ℤ) * 5 = ((5 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 5 = ((15 : ℕ) : ℤ) by rfl,
      show (5 : ℤ) * 5 = ((25 : ℕ) : ℤ) by rfl, show (7 : ℤ) * 5 = ((35 : ℕ) : ℤ) by rfl,
      eMod_eight_pow_red]
    change ζ ^ 5 + ζ ^ 7 + -(ζ ^ 1) + -(ζ ^ 3) = 2 * Complex.I * (Real.sqrt 2 : ℂ) * ((-1 : ℤ) : ℂ)
    rw [pow_one, hζ3, hζ5, hζ7, show 2 * Complex.I * (Real.sqrt 2 : ℂ) * ((-1 : ℤ) : ℂ) = -2 * (Complex.I * (Real.sqrt 2 : ℂ)) by push_cast; ring, ← hζo]; ring
  · simp only [show (1 : ℤ) * 6 = ((6 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 6 = ((18 : ℕ) : ℤ) by rfl,
      show (5 : ℤ) * 6 = ((30 : ℕ) : ℤ) by rfl, show (7 : ℤ) * 6 = ((42 : ℕ) : ℤ) by rfl,
      eMod_eight_pow_red]
    change ζ ^ 6 + ζ ^ 2 + -(ζ ^ 6) + -(ζ ^ 2) = 2 * Complex.I * (Real.sqrt 2 : ℂ) * ((0 : ℤ) : ℂ)
    ring
  · simp only [show (1 : ℤ) * 7 = ((7 : ℕ) : ℤ) by rfl, show (3 : ℤ) * 7 = ((21 : ℕ) : ℤ) by rfl,
      show (5 : ℤ) * 7 = ((35 : ℕ) : ℤ) by rfl, show (7 : ℤ) * 7 = ((49 : ℕ) : ℤ) by rfl,
      eMod_eight_pow_red]
    change ζ ^ 7 + ζ ^ 5 + -(ζ ^ 3) + -(ζ ^ 1) = 2 * Complex.I * (Real.sqrt 2 : ℂ) * ((-1 : ℤ) : ℂ)
    rw [pow_one, hζ3, hζ5, hζ7, show 2 * Complex.I * (Real.sqrt 2 : ℂ) * ((-1 : ℤ) : ℂ) = -2 * (Complex.I * (Real.sqrt 2 : ℂ)) by push_cast; ring, ← hζo]; ring

private lemma sum_crt_factor {M b' : ℕ} (hM : 1 ≤ M) (hb' : 1 ≤ b') (hcop : Nat.Coprime M b')
    {u v : ℤ} (hbez : u * (b' : ℤ) + v * (M : ℤ) = 1)
    (ψ : ℕ → ℤ) (hψ : ∀ r, ψ r = ψ (r % M)) (t : ℕ) :
    (∑ r ∈ Finset.range (M * b'), (ψ r : ℂ) * (jacobiSym (r : ℤ) b' : ℂ) * eMod (M * b') ((r : ℤ) * t)) =
    gTwo M ψ (u * t) * gOdd b' (v * t) := by
  unfold gTwo gOdd
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun r _ => (r % M, r % b')) ?_ ?_ ?_ ?_
  · intro r _
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.mod_lt r hM),
      Finset.mem_range.2 (Nat.mod_lt r hb')⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 : r₁ < M * b' := Finset.mem_range.1 hr₁
    have h2 : r₂ < M * b' := Finset.mem_range.1 hr₂
    have he1 : r₁ % M = r₂ % M := congrArg Prod.fst heq
    have he2 : r₁ % b' = r₂ % b' := congrArg Prod.snd heq
    have hd1 : (M : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) := Int.modEq_iff_dvd.1 (by exact_mod_cast he1.symm)
    have hd2 : (b' : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) := Int.modEq_iff_dvd.1 (by exact_mod_cast he2.symm)
    have hcopZ : IsCoprime (M : ℤ) (b' : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]; exact hcop
    have hd12 : ((M * b' : ℕ) : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) := by
      rw [Nat.cast_mul]; exact hcopZ.mul_dvd hd1 hd2
    rcases hd12 with ⟨q, hq⟩
    have h1Z : (r₁ : ℤ) < ((M * b' : ℕ) : ℤ) := by exact_mod_cast h1
    have h2Z : (r₂ : ℤ) < ((M * b' : ℕ) : ℤ) := by exact_mod_cast h2
    have hposZ : (0 : ℤ) < ((M * b' : ℕ) : ℤ) := by positivity
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega
  · rintro ⟨r₁, r₂⟩ hy
    rcases Finset.mem_product.1 hy with ⟨hr₁, hr₂⟩
    have hr1 : r₁ < M := Finset.mem_range.1 hr₁
    have hr2 : r₂ < b' := Finset.mem_range.1 hr₂
    let cr := Nat.chineseRemainder hcop r₁ r₂
    refine ⟨cr.1 % (M * b'), Finset.mem_range.2 (Nat.mod_lt _ (by positivity)), Prod.ext ?_ ?_⟩
    · rw [Nat.mod_mod_of_dvd cr.1 (dvd_mul_right M b')]
      have := cr.2.1
      rw [Nat.ModEq, Nat.mod_eq_of_lt hr1] at this
      exact this
    · rw [Nat.mod_mod_of_dvd cr.1 (dvd_mul_left b' M)]
      have := cr.2.2
      rw [Nat.ModEq, Nat.mod_eq_of_lt hr2] at this
      exact this
  · intro r _
    have hψr : ψ r = ψ (r % M) := hψ r
    have hJr : jacobiSym (r : ℤ) b' = jacobiSym ((r % b' : ℕ) : ℤ) b' := by
      rw [jacobiSym.mod_left (r : ℤ) b', Int.natCast_mod]
    have heMod : eMod (M * b') ((r : ℤ) * t) =
        eMod M (((r % M : ℕ) : ℤ) * (u * t)) * eMod b' (((r % b' : ℕ) : ℤ) * (v * t)) := by
      have h1 : (r : ℤ) * t = (b' : ℤ) * ((r : ℤ) * (u * t)) + (M : ℤ) * ((r : ℤ) * (v * t)) := by
        calc (r : ℤ) * t = (u * (b' : ℤ) + v * (M : ℤ)) * ((r : ℤ) * t) := by rw [hbez, one_mul]
          _ = (b' : ℤ) * ((r : ℤ) * (u * t)) + (M : ℤ) * ((r : ℤ) * (v * t)) := by ring
      rw [h1, eMod_add]
      have ha1 : eMod (M * b') ((b' : ℤ) * ((r : ℤ) * (u * t))) = eMod M (((r % M : ℕ) : ℤ) * (u * t)) := by
        rw [mul_comm M b', eMod_mul_cancel hb']
        have hx1 : (r : ℤ) = ((r % M : ℕ) : ℤ) + ((r / M : ℕ) : ℤ) * (M : ℤ) := by
          have := (Nat.mod_add_div r M).symm
          have h' : r = r % M + r / M * M := by linarith
          exact_mod_cast h'
        rw [hx1, show (((r % M : ℕ) : ℤ) + ((r / M : ℕ) : ℤ) * (M : ℤ)) * (u * t) =
            ((r % M : ℕ) : ℤ) * (u * t) + (((r / M : ℕ) : ℤ) * (u * t)) * (M : ℤ) by ring,
            eMod_periodic hM]
      have ha2 : eMod (M * b') ((M : ℤ) * ((r : ℤ) * (v * t))) = eMod b' (((r % b' : ℕ) : ℤ) * (v * t)) := by
        rw [eMod_mul_cancel hM]
        have hx2 : (r : ℤ) = ((r % b' : ℕ) : ℤ) + ((r / b' : ℕ) : ℤ) * (b' : ℤ) := by
          have := (Nat.mod_add_div r b').symm
          have h' : r = r % b' + r / b' * b' := by linarith
          exact_mod_cast h'
        rw [hx2, show (((r % b' : ℕ) : ℤ) + ((r / b' : ℕ) : ℤ) * (b' : ℤ)) * (v * t) =
            ((r % b' : ℕ) : ℤ) * (v * t) + (((r / b' : ℕ) : ℤ) * (v * t)) * (b' : ℤ) by ring,
            eMod_periodic hb']
      rw [ha1, ha2]
    rw [hψr, hJr, heMod]
    ring

private lemma chi4_eq_neg_one_pow_half {r : ℕ} (hr : Odd r) :
    ZMod.χ₄ r = (-1 : ℤ) ^ (r / 2) := by
  rw [ZMod.χ₄_nat_mod_four]
  rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hr) with h1 | h3
  · have hev : Even (r / 2) := Nat.even_iff.2 (by omega)
    rw [h1, hev.neg_one_pow]; decide
  · have hod : Odd (r / 2) := Nat.odd_iff.2 (by omega)
    rw [h3, hod.neg_one_pow]; decide

private lemma chi4_sq_of_odd {r : ℕ} (hr : Odd r) : ZMod.χ₄ r * ZMod.χ₄ r = 1 := by
  rw [chi4_eq_neg_one_pow_half hr, ← pow_add, show r / 2 + r / 2 = 2 * (r / 2) by ring]
  exact (even_two_mul (r / 2)).neg_one_pow

private lemma jacobi_reciprocity_chi4 {b' r : ℕ} (hb' : Odd b') (hr : Odd r) :
    jacobiSym (b' : ℤ) r = (if b' % 4 = 3 then ZMod.χ₄ r else 1) * jacobiSym (r : ℤ) b' := by
  rw [jacobiSym.quadratic_reciprocity hb' hr]
  congr 1
  rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hb') with h1 | h3
  · rw [if_neg (by omega)]
    have hev : Even (b' / 2 * (r / 2)) := Even.mul_right (Nat.even_iff.2 (by omega)) _
    exact hev.neg_one_pow
  · rw [if_pos h3, chi4_eq_neg_one_pow_half hr]
    have hod : Odd (b' / 2) := Nat.odd_iff.2 (by omega)
    rcases Nat.even_or_odd (r / 2) with hev | hod'
    · rw [(Even.mul_left hev _).neg_one_pow, hev.neg_one_pow]
    · rw [(hod.mul hod').neg_one_pow, hod'.neg_one_pow]

private lemma psi_mod_eq :
    (∀ r, psi4Triv r = psi4Triv (r % 4)) ∧
    (∀ r, psi4Alt r = psi4Alt (r % 4)) ∧
    (∀ r, psi8Even r = psi8Even (r % 8)) ∧
    (∀ r, psi8Odd r = psi8Odd (r % 8)) := by
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_⟩
  · unfold psi4Triv
    have hiff : Odd r ↔ Odd (r % 4) := by rw [Nat.odd_iff, Nat.odd_iff]; omega
    by_cases h : Odd r <;> simp [h, hiff.1, mt hiff.2]
  · unfold psi4Alt
    have hiff : Odd r ↔ Odd (r % 4) := by rw [Nat.odd_iff, Nat.odd_iff]; omega
    by_cases h : Odd r
    · rw [if_pos h, if_pos (hiff.1 h), ZMod.χ₄_nat_mod_four]
    · rw [if_neg h, if_neg (mt hiff.2 h)]
  · unfold psi8Even
    have hiff : Odd r ↔ Odd (r % 8) := by rw [Nat.odd_iff, Nat.odd_iff]; omega
    by_cases h : Odd r
    · rw [if_pos h, if_pos (hiff.1 h), ZMod.χ₈_nat_mod_eight]
    · rw [if_neg h, if_neg (mt hiff.2 h)]
  · unfold psi8Odd
    have hiff : Odd r ↔ Odd (r % 8) := by rw [Nat.odd_iff, Nat.odd_iff]; omega
    by_cases h : Odd r
    · rw [if_pos h, if_pos (hiff.1 h), ZMod.χ₈_nat_mod_eight, ZMod.χ₄_nat_mod_four r,
          ZMod.χ₄_nat_mod_four (r % 8), Nat.mod_mod_of_dvd r (by decide : 4 ∣ 8)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

private lemma sqfree_decomp {b : ℕ} (hb : 1 ≤ b) (hsq : Squarefree b) :
    (Odd b ∧ Squarefree b) ∨ (∃ b', 1 ≤ b' ∧ Odd b' ∧ Squarefree b' ∧ b = 2 * b') := by
  rcases Nat.even_or_odd b with ⟨b', hb'⟩ | hodd
  · right
    have hbeq : b = 2 * b' := by omega
    have hb'_pos : 1 ≤ b' := by omega
    have hb'_sq : Squarefree b' := fun x hx => hsq x (dvd_trans hx ⟨2, by linarith⟩)
    have hb'_odd : Odd b' := by
      rcases Nat.even_or_odd b' with ⟨c, hc⟩ | ho
      · exfalso
        have h4 : 2 * 2 ∣ b := ⟨c, by omega⟩
        exact (by decide : ¬ IsUnit (2 : ℕ)) (hsq 2 h4)
      · exact ho
    exact ⟨b', hb'_pos, hb'_odd, hb'_sq, hbeq⟩
  · left; exact ⟨hodd, hsq⟩

lemma GPlus_sqfree {b : ℕ} (hb : 1 ≤ b) (hsq : Squarefree b) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ w : ℕ → ℤ,
      (∀ t : ℕ, GPlus b t = (ε : ℂ) * (2 * (Real.sqrt b : ℂ)) * (w t : ℂ)) ∧
      (1 < b → w 0 = 0) := by
  obtain ⟨hp4t, hp4a, hp8e, hp8o⟩ := psi_mod_eq
  rcases sqfree_decomp hb hsq with ⟨hb_odd, _⟩ | ⟨b', hb'_pos, hb'_odd, hb'_sq, rfl⟩
  · have hcop : Nat.Coprime 4 b :=
      (Nat.prime_two.coprime_iff_not_dvd.2 hb_odd.not_two_dvd_nat).pow_left 2
    let u := Nat.gcdA b 4
    let v := Nat.gcdB b 4
    have hbez : u * (b : ℤ) + v * (4 : ℤ) = 1 := by
      have h := Nat.gcd_eq_gcd_ab b 4
      rw [hcop.symm.gcd_eq_one] at h; push_cast at h; linarith
    obtain ⟨ε₁, hε₁, hgOdd⟩ := gOdd_sqfree hb_odd hsq
    rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hb_odd) with hb1 | hb3
    · refine ⟨ε₁, hε₁, fun t => wTwo4Triv (u * t) * jacobiSym (v * t) b, fun t => ?_, fun hbgt => ?_⟩
      · unfold GPlus
        have hterm : ∀ r ∈ Finset.range (4 * b),
            (chiPlus b r : ℂ) * eMod (4 * b) ((r : ℤ) * t) =
            (psi4Triv r : ℂ) * (jacobiSym (r : ℤ) b : ℂ) * eMod (4 * b) ((r : ℤ) * t) := by
          intro r _
          unfold chiPlus psi4Triv
          by_cases hodd : Odd r
          · rw [if_pos hodd, if_pos hodd, jacobi_reciprocity_chi4 hb_odd hodd, if_neg (by omega)]
            simp
          · simp [hodd]
        rw [Finset.sum_congr rfl hterm, sum_crt_factor (by omega) hb hcop hbez psi4Triv hp4t t,
            gTwo4_triv, hgOdd (v * t), if_neg (by omega)]
        push_cast; ring
      · simp [jacobiSym.zero_left hbgt]
    · refine ⟨-ε₁, by rcases hε₁ with rfl | rfl <;> decide,
          fun t => wTwo4Alt (u * t) * jacobiSym (v * t) b, fun t => ?_, fun hbgt => ?_⟩
      · unfold GPlus
        have hterm : ∀ r ∈ Finset.range (4 * b),
            (chiPlus b r : ℂ) * eMod (4 * b) ((r : ℤ) * t) =
            (psi4Alt r : ℂ) * (jacobiSym (r : ℤ) b : ℂ) * eMod (4 * b) ((r : ℤ) * t) := by
          intro r _
          unfold chiPlus psi4Alt
          by_cases hodd : Odd r
          · rw [if_pos hodd, if_pos hodd, jacobi_reciprocity_chi4 hb_odd hodd, if_pos hb3]
            push_cast; ring
          · simp [hodd]
        rw [Finset.sum_congr rfl hterm, sum_crt_factor (by omega) hb hcop hbez psi4Alt hp4a t,
            gTwo4_alt, hgOdd (v * t), if_pos hb3]
        push_cast
        linear_combination (2 * (wTwo4Alt (u * t) : ℂ) * (ε₁ : ℂ) * (Real.sqrt b : ℂ) *
            (jacobiSym (v * t) b : ℂ)) * Complex.I_sq
      · simp [jacobiSym.zero_left hbgt]
  · have hcop : Nat.Coprime 8 b' :=
      (Nat.prime_two.coprime_iff_not_dvd.2 hb'_odd.not_two_dvd_nat).pow_left 3
    let u := Nat.gcdA b' 8
    let v := Nat.gcdB b' 8
    have hbez : u * (b' : ℤ) + v * (8 : ℤ) = 1 := by
      have h := Nat.gcd_eq_gcd_ab b' 8
      rw [hcop.symm.gcd_eq_one] at h; push_cast at h; linarith
    obtain ⟨ε₁, hε₁, hgOdd⟩ := gOdd_sqfree hb'_odd hb'_sq
    have h42 : 4 * (2 * b') = 8 * b' := by ring
    have hsqrt : (Real.sqrt (2 * b' : ℕ) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt b' : ℂ) := by
      rw [Nat.cast_mul, Real.sqrt_mul (by positivity), Complex.ofReal_mul]; simp
    rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hb'_odd) with hb1 | hb3
    · refine ⟨ε₁, hε₁, fun t => wTwo8Even (u * t) * jacobiSym (v * t) b', fun t => ?_, fun _ => ?_⟩
      · unfold GPlus
        rw [h42]
        have hterm : ∀ r ∈ Finset.range (8 * b'),
            (chiPlus (2 * b') r : ℂ) * eMod (8 * b') ((r : ℤ) * t) =
            (psi8Even r : ℂ) * (jacobiSym (r : ℤ) b' : ℂ) * eMod (8 * b') ((r : ℤ) * t) := by
          intro r _
          unfold chiPlus psi8Even
          by_cases hodd : Odd r
          · rw [if_pos hodd, if_pos hodd, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left,
                jacobiSym.at_two hodd, jacobi_reciprocity_chi4 hb'_odd hodd, if_neg (by omega)]
            simp
          · simp [hodd]
        rw [Finset.sum_congr rfl hterm, sum_crt_factor (by omega) hb'_pos hcop hbez psi8Even hp8e t,
            gTwo8_even, hgOdd (v * t), if_neg (by omega), hsqrt]
        push_cast; ring
      · simp [wTwo8Even]
    · refine ⟨-ε₁, by rcases hε₁ with rfl | rfl <;> decide,
          fun t => wTwo8Odd (u * t) * jacobiSym (v * t) b', fun t => ?_, fun _ => ?_⟩
      · unfold GPlus
        rw [h42]
        have hterm : ∀ r ∈ Finset.range (8 * b'),
            (chiPlus (2 * b') r : ℂ) * eMod (8 * b') ((r : ℤ) * t) =
            (psi8Odd r : ℂ) * (jacobiSym (r : ℤ) b' : ℂ) * eMod (8 * b') ((r : ℤ) * t) := by
          intro r _
          unfold chiPlus psi8Odd
          by_cases hodd : Odd r
          · rw [if_pos hodd, if_pos hodd, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left,
                jacobiSym.at_two hodd, jacobi_reciprocity_chi4 hb'_odd hodd, if_pos hb3]
            push_cast; ring
          · simp [hodd]
        rw [Finset.sum_congr rfl hterm, sum_crt_factor (by omega) hb'_pos hcop hbez psi8Odd hp8o t,
            gTwo8_odd, hgOdd (v * t), if_pos hb3, hsqrt]
        push_cast
        linear_combination (2 * (Real.sqrt 2 : ℂ) * (wTwo8Odd (u * t) : ℂ) * (ε₁ : ℂ) *
            (Real.sqrt b' : ℂ) * (jacobiSym (v * t) b' : ℂ)) * Complex.I_sq
      · simp [wTwo8Odd]

lemma GMinus_sqfree {b : ℕ} (hb : 1 ≤ b) (hsq : Squarefree b) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ w : ℕ → ℤ,
      ∀ t : ℕ, GMinus b t = (ε : ℂ) * (2 * Complex.I * (Real.sqrt b : ℂ)) * (w t : ℂ) := by
  obtain ⟨hp4t, hp4a, hp8e, hp8o⟩ := psi_mod_eq
  rcases sqfree_decomp hb hsq with ⟨hb_odd, _⟩ | ⟨b', hb'_pos, hb'_odd, hb'_sq, rfl⟩
  · have hcop : Nat.Coprime 4 b :=
      (Nat.prime_two.coprime_iff_not_dvd.2 hb_odd.not_two_dvd_nat).pow_left 2
    let u := Nat.gcdA b 4
    let v := Nat.gcdB b 4
    have hbez : u * (b : ℤ) + v * (4 : ℤ) = 1 := by
      have h := Nat.gcd_eq_gcd_ab b 4
      rw [hcop.symm.gcd_eq_one] at h; push_cast at h; linarith
    obtain ⟨ε₁, hε₁, hgOdd⟩ := gOdd_sqfree hb_odd hsq
    rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hb_odd) with hb1 | hb3
    · refine ⟨ε₁, hε₁, fun t => wTwo4Alt (u * t) * jacobiSym (v * t) b, fun t => ?_⟩
      unfold GMinus
      have hterm : ∀ r ∈ Finset.range (4 * b),
          (chiMinus b r : ℂ) * eMod (4 * b) ((r : ℤ) * t) =
          (psi4Alt r : ℂ) * (jacobiSym (r : ℤ) b : ℂ) * eMod (4 * b) ((r : ℤ) * t) := by
        intro r _
        rw [chiMinus_eq_chi4_mul_chiPlus]
        unfold chiPlus psi4Alt
        by_cases hodd : Odd r
        · rw [if_pos hodd, if_pos hodd, jacobi_reciprocity_chi4 hb_odd hodd, if_neg (by omega)]
          simp
        · simp [hodd]
      rw [Finset.sum_congr rfl hterm, sum_crt_factor (by omega) hb hcop hbez psi4Alt hp4a t,
          gTwo4_alt, hgOdd (v * t), if_neg (by omega)]
      push_cast; ring
    · refine ⟨ε₁, hε₁, fun t => wTwo4Triv (u * t) * jacobiSym (v * t) b, fun t => ?_⟩
      unfold GMinus
      have hterm : ∀ r ∈ Finset.range (4 * b),
          (chiMinus b r : ℂ) * eMod (4 * b) ((r : ℤ) * t) =
          (psi4Triv r : ℂ) * (jacobiSym (r : ℤ) b : ℂ) * eMod (4 * b) ((r : ℤ) * t) := by
        intro r _
        rw [chiMinus_eq_chi4_mul_chiPlus]
        unfold chiPlus psi4Triv
        by_cases hodd : Odd r
        · rw [if_pos hodd, if_pos hodd, jacobi_reciprocity_chi4 hb_odd hodd, if_pos hb3,
              ← mul_assoc, chi4_sq_of_odd hodd]
          simp
        · simp [hodd]
      rw [Finset.sum_congr rfl hterm, sum_crt_factor (by omega) hb hcop hbez psi4Triv hp4t t,
          gTwo4_triv, hgOdd (v * t), if_pos hb3]
      push_cast; ring
  · have hcop : Nat.Coprime 8 b' :=
      (Nat.prime_two.coprime_iff_not_dvd.2 hb'_odd.not_two_dvd_nat).pow_left 3
    let u := Nat.gcdA b' 8
    let v := Nat.gcdB b' 8
    have hbez : u * (b' : ℤ) + v * (8 : ℤ) = 1 := by
      have h := Nat.gcd_eq_gcd_ab b' 8
      rw [hcop.symm.gcd_eq_one] at h; push_cast at h; linarith
    obtain ⟨ε₁, hε₁, hgOdd⟩ := gOdd_sqfree hb'_odd hb'_sq
    have h42 : 4 * (2 * b') = 8 * b' := by ring
    have hsqrt : (Real.sqrt (2 * b' : ℕ) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt b' : ℂ) := by
      rw [Nat.cast_mul, Real.sqrt_mul (by positivity), Complex.ofReal_mul]; simp
    rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hb'_odd) with hb1 | hb3
    · refine ⟨ε₁, hε₁, fun t => wTwo8Odd (u * t) * jacobiSym (v * t) b', fun t => ?_⟩
      unfold GMinus
      rw [h42]
      have hterm : ∀ r ∈ Finset.range (8 * b'),
          (chiMinus (2 * b') r : ℂ) * eMod (8 * b') ((r : ℤ) * t) =
          (psi8Odd r : ℂ) * (jacobiSym (r : ℤ) b' : ℂ) * eMod (8 * b') ((r : ℤ) * t) := by
        intro r _
        rw [chiMinus_eq_chi4_mul_chiPlus]
        unfold chiPlus psi8Odd
        by_cases hodd : Odd r
        · rw [if_pos hodd, if_pos hodd, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left,
              jacobiSym.at_two hodd, jacobi_reciprocity_chi4 hb'_odd hodd, if_neg (by omega)]
          push_cast; ring
        · simp [hodd]
      rw [Finset.sum_congr rfl hterm, sum_crt_factor (by omega) hb'_pos hcop hbez psi8Odd hp8o t,
          gTwo8_odd, hgOdd (v * t), if_neg (by omega), hsqrt]
      push_cast; ring
    · refine ⟨ε₁, hε₁, fun t => wTwo8Even (u * t) * jacobiSym (v * t) b', fun t => ?_⟩
      unfold GMinus
      rw [h42]
      have hterm : ∀ r ∈ Finset.range (8 * b'),
          (chiMinus (2 * b') r : ℂ) * eMod (8 * b') ((r : ℤ) * t) =
          (psi8Even r : ℂ) * (jacobiSym (r : ℤ) b' : ℂ) * eMod (8 * b') ((r : ℤ) * t) := by
        intro r _
        rw [chiMinus_eq_chi4_mul_chiPlus]
        unfold chiPlus psi8Even
        by_cases hodd : Odd r
        · rw [if_pos hodd, if_pos hodd, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left,
              jacobiSym.at_two hodd, jacobi_reciprocity_chi4 hb'_odd hodd, if_pos hb3]
          have hsq4 : ZMod.χ₄ r * (ZMod.χ₈ r * (ZMod.χ₄ r * jacobiSym (r : ℤ) b')) =
              (ZMod.χ₄ r * ZMod.χ₄ r) * (ZMod.χ₈ r * jacobiSym (r : ℤ) b') := by ring
          rw [hsq4, chi4_sq_of_odd hodd, one_mul]
          push_cast; ring
        · simp [hodd]
      rw [Finset.sum_congr rfl hterm, sum_crt_factor (by omega) hb'_pos hcop hbez psi8Even hp8e t,
          gTwo8_even, hgOdd (v * t), if_pos hb3, hsqrt]
      push_cast; ring

private lemma sum_moebius_divisors_f (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) = if m = 1 then 1 else 0 := by
  have h1 := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) m
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
  have h2 : ∑ x ∈ m.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) *
      ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) := by
    rw [Nat.sum_divisorsAntidiagonal (f := fun a b =>
      (ArithmeticFunction.moebius a : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) b))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hq_ne : m / d ≠ 0 := by
      intro h0
      rcases Nat.div_eq_zero_iff.1 h0 with h | h
      · omega
      · exact absurd (Nat.le_of_dvd (by omega) hd_dvd) (by omega)
    simp [ArithmeticFunction.zeta_apply, hq_ne]
  rw [← h2, h1]

private lemma G_sq_mul {s b : ℕ} (hs : 1 ≤ s) (hb : 1 ≤ b)
    (χ : ℕ → ℤ) (hper : ∀ r, χ (r + 4 * b) = χ r) (hmul : ∀ d k, χ (d * k) = χ d * χ k)
    (C : ℂ) (w : ℕ → ℤ)
    (hG : ∀ t : ℕ, (∑ r ∈ Finset.range (4 * b), (χ r : ℂ) * eMod (4 * b) ((r : ℤ) * t)) = C * (w t : ℂ))
    (t : ℕ) :
    (∑ r ∈ Finset.range (4 * (s ^ 2 * b)),
      (((if Nat.gcd r s = 1 then (1 : ℤ) else 0) * χ r : ℤ) : ℂ) * eMod (4 * (s ^ 2 * b)) ((r : ℤ) * t)) =
    (s : ℂ) * C *
      ((∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℤ) * χ d *
        (if s * (s / d) ∣ t then ((s / d : ℕ) : ℤ) * w (t / (s * (s / d))) else 0) : ℤ) : ℂ) := by
  have hper_mul : ∀ j r : ℕ, χ (j * (4 * b) + r) = χ r := by
    intro j
    induction j with
    | zero => intro r; simp
    | succ j ih =>
      intro r
      rw [show (j + 1) * (4 * b) + r = (j * (4 * b) + r) + 4 * b by ring, hper, ih]
  have hcop_moeb : ∀ r : ℕ, (if Nat.gcd r s = 1 then (1 : ℤ) else 0) =
      ∑ d ∈ s.divisors, if d ∣ r then (ArithmeticFunction.moebius d : ℤ) else 0 := by
    intro r
    rw [← Finset.sum_filter]
    have hfilt : s.divisors.filter (fun d => d ∣ r) = (Nat.gcd r s).divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      have hg0 : Nat.gcd r s ≠ 0 := Nat.gcd_ne_zero_right (by omega)
      constructor
      · rintro ⟨⟨hds, _⟩, hdr⟩; exact ⟨⟨hdr, hds⟩, hg0⟩
      · rintro ⟨⟨hdr, hds⟩, _⟩; exact ⟨⟨hds, by omega⟩, hdr⟩
    rw [hfilt]
    exact (sum_moebius_divisors_f (Nat.gcd r s) (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (by omega)))).symm
  have hstep1 : (∑ r ∈ Finset.range (4 * (s ^ 2 * b)),
      (((if Nat.gcd r s = 1 then (1 : ℤ) else 0) * χ r : ℤ) : ℂ) * eMod (4 * (s ^ 2 * b)) ((r : ℤ) * t)) =
      ∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ r ∈ (Finset.range (4 * (s ^ 2 * b))).filter (fun r => d ∣ r),
          (χ r : ℂ) * eMod (4 * (s ^ 2 * b)) ((r : ℤ) * t) := by
    have hrew : ∀ r ∈ Finset.range (4 * (s ^ 2 * b)),
        (((if Nat.gcd r s = 1 then (1 : ℤ) else 0) * χ r : ℤ) : ℂ) * eMod (4 * (s ^ 2 * b)) ((r : ℤ) * t) =
        ∑ d ∈ s.divisors,
          if d ∣ r then (ArithmeticFunction.moebius d : ℂ) * ((χ r : ℂ) * eMod (4 * (s ^ 2 * b)) ((r : ℤ) * t)) else 0 := by
      intro r _
      rw [hcop_moeb r, Int.cast_mul, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> simp [mul_assoc]
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hstep1, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hds : d ∣ s := Nat.dvd_of_mem_divisors hd
  let q := s / d
  have hdq : d * q = s := Nat.mul_div_cancel' hds
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h0 | hp
    · rw [h0, mul_zero] at hdq; omega
    · exact hp
  let M := s * q
  have hM_pos : 1 ≤ M := Nat.mul_pos hs hq_pos
  have hN : 4 * (s ^ 2 * b) = d * (M * (4 * b)) := by
    dsimp only [M]; rw [sq, ← hdq]; ring
  have hreindex : (∑ r ∈ (Finset.range (4 * (s ^ 2 * b))).filter (fun r => d ∣ r),
      (χ r : ℂ) * eMod (4 * (s ^ 2 * b)) ((r : ℤ) * t)) =
      (χ d : ℂ) * ∑ k ∈ Finset.range (M * (4 * b)), (χ k : ℂ) * eMod (M * (4 * b)) ((k : ℤ) * t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => r / d) ?_ ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.1 hr with ⟨hrr, hdr⟩
      have hrlt : r < d * (M * (4 * b)) := by rw [← hN]; exact Finset.mem_range.1 hrr
      exact Finset.mem_range.2 (Nat.div_lt_of_lt_mul hrlt)
    · intro r₁ hr₁ r₂ hr₂ heq
      have hd1 : d ∣ r₁ := (Finset.mem_filter.1 hr₁).2
      have hd2 : d ∣ r₂ := (Finset.mem_filter.1 hr₂).2
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
    · intro k hk
      have hklt : k < M * (4 * b) := Finset.mem_range.1 hk
      refine ⟨d * k, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, dvd_mul_right d k⟩,
          Nat.mul_div_right k hd_pos⟩
      rw [hN]; exact Nat.mul_lt_mul_of_pos_left hklt hd_pos
    · intro r hr
      have hdr : d ∣ r := (Finset.mem_filter.1 hr).2
      have hreq : r = d * (r / d) := (Nat.mul_div_cancel' hdr).symm
      conv_lhs => rw [hreq, hmul, Int.cast_mul, hN]
      rw [show (((d * (r / d) : ℕ) : ℤ) * t) = (d : ℤ) * (((r / d : ℕ) : ℤ) * t) by push_cast; ring,
          eMod_mul_cancel hd_pos]
      ring
  have hinner : (∑ k ∈ Finset.range (M * (4 * b)), (χ k : ℂ) * eMod (M * (4 * b)) ((k : ℤ) * t)) =
      if M ∣ t then (M : ℂ) * (C * (w (t / M) : ℂ)) else 0 := by
    have hsplit : (∑ k ∈ Finset.range (M * (4 * b)), (χ k : ℂ) * eMod (M * (4 * b)) ((k : ℤ) * t)) =
        ∑ p ∈ Finset.range M ×ˢ Finset.range (4 * b),
          eMod M ((p.1 : ℤ) * t) * ((χ p.2 : ℂ) * eMod (M * (4 * b)) ((p.2 : ℤ) * t)) := by
      refine Finset.sum_bij (fun k _ => (k / (4 * b), k % (4 * b))) ?_ ?_ ?_ ?_
      · intro k hk
        have hklt : k < M * (4 * b) := Finset.mem_range.1 hk
        exact Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.div_lt_of_lt_mul (by rwa [mul_comm])),
            Finset.mem_range.2 (Nat.mod_lt k (by omega))⟩
      · intro k₁ _ k₂ _ heq
        have h1 : k₁ / (4 * b) = k₂ / (4 * b) := congrArg Prod.fst heq
        have h2 : k₁ % (4 * b) = k₂ % (4 * b) := congrArg Prod.snd heq
        rw [← Nat.div_add_mod k₁ (4 * b), ← Nat.div_add_mod k₂ (4 * b), h1, h2]
      · rintro ⟨j, r⟩ hp
        rcases Finset.mem_product.1 hp with ⟨hj, hr⟩
        have hjlt : j < M := Finset.mem_range.1 hj
        have hrlt : r < 4 * b := Finset.mem_range.1 hr
        refine ⟨j * (4 * b) + r, Finset.mem_range.2 ?_, Prod.ext ?_ ?_⟩
        · have : (j + 1) * (4 * b) ≤ M * (4 * b) := Nat.mul_le_mul_right _ hjlt
          nlinarith
        · dsimp only
          rw [mul_comm j (4 * b), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrlt, add_zero]
        · dsimp only
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
      · intro k _
        have hkeq : k = k / (4 * b) * (4 * b) + k % (4 * b) := by
          have := Nat.div_add_mod k (4 * b); linarith
        conv_lhs => rw [hkeq, hper_mul]
        have harg : (((k / (4 * b) * (4 * b) + k % (4 * b) : ℕ) : ℤ) * t) =
            ((4 * b : ℕ) : ℤ) * (((k / (4 * b) : ℕ) : ℤ) * t) + ((k % (4 * b) : ℕ) : ℤ) * t := by
          push_cast; ring
        rw [harg, eMod_add, show eMod (M * (4 * b)) (((4 * b : ℕ) : ℤ) * (((k / (4 * b) : ℕ) : ℤ) * t)) =
            eMod M (((k / (4 * b) : ℕ) : ℤ) * t) by
              rw [mul_comm M (4 * b), eMod_mul_cancel (by omega : 1 ≤ 4 * b)]]
        ring
    rw [hsplit, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum, sum_eMod_range hM_pos]
    by_cases hMt : M ∣ t
    · have hMtZ : (M : ℤ) ∣ (t : ℤ) := Int.natCast_dvd_natCast.2 hMt
      rw [if_pos hMtZ, if_pos hMt]
      congr 1
      have hteq : t = M * (t / M) := (Nat.mul_div_cancel' hMt).symm
      have hrew : ∀ r ∈ Finset.range (4 * b),
          (χ r : ℂ) * eMod (M * (4 * b)) ((r : ℤ) * t) =
          (χ r : ℂ) * eMod (4 * b) ((r : ℤ) * ((t / M : ℕ) : ℤ)) := by
        intro r _
        conv_lhs => rw [hteq]
        rw [show (r : ℤ) * ((M * (t / M) : ℕ) : ℤ) = (M : ℤ) * ((r : ℤ) * ((t / M : ℕ) : ℤ)) by
              rw [Nat.cast_mul]; ring,
            eMod_mul_cancel hM_pos]
      rw [Finset.sum_congr rfl hrew, hG (t / M)]
    · have hMtZ : ¬ (M : ℤ) ∣ (t : ℤ) := mt Int.natCast_dvd_natCast.1 hMt
      rw [if_neg hMtZ, if_neg hMt, zero_mul]
  rw [hreindex, hinner]
  by_cases hMt : M ∣ t
  · rw [if_pos hMt, if_pos hMt]
    dsimp only [M, q]
    rw [Nat.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast]
    ring
  · rw [if_neg hMt, if_neg hMt]
    simp

private lemma chiPlus_mul (b d k : ℕ) : chiPlus b (d * k) = chiPlus b d * chiPlus b k := by
  unfold chiPlus
  by_cases hd : Odd d
  · by_cases hk : Odd k
    · have : NeZero d := ⟨by rcases hd with ⟨q, rfl⟩; omega⟩
      have : NeZero k := ⟨by rcases hk with ⟨q, rfl⟩; omega⟩
      rw [if_pos (hd.mul hk), if_pos hd, if_pos hk, jacobiSym.mul_right]
    · have hdk : ¬ Odd (d * k) := fun h => hk (Nat.odd_mul.1 h).2
      rw [if_neg hdk, if_pos hd, if_neg hk, mul_zero]
  · have hdk : ¬ Odd (d * k) := fun h => hd (Nat.odd_mul.1 h).1
    rw [if_neg hdk, if_neg hd, zero_mul]

private lemma chiMinus_mul (b d k : ℕ) : chiMinus b (d * k) = chiMinus b d * chiMinus b k := by
  unfold chiMinus
  by_cases hd : Odd d
  · by_cases hk : Odd k
    · have : NeZero d := ⟨by rcases hd with ⟨q, rfl⟩; omega⟩
      have : NeZero k := ⟨by rcases hk with ⟨q, rfl⟩; omega⟩
      rw [if_pos (hd.mul hk), if_pos hd, if_pos hk, jacobiSym.mul_right]
    · have hdk : ¬ Odd (d * k) := fun h => hk (Nat.odd_mul.1 h).2
      rw [if_neg hdk, if_pos hd, if_neg hk, mul_zero]
  · have hdk : ¬ Odd (d * k) := fun h => hd (Nat.odd_mul.1 h).1
    rw [if_neg hdk, if_neg hd, zero_mul]

private lemma chiPlus_sq_mul (s b r : ℕ) :
    chiPlus (s ^ 2 * b) r = (if Nat.gcd r s = 1 then 1 else 0) * chiPlus b r := by
  unfold chiPlus
  by_cases hr : Odd r
  · rw [if_pos hr, if_pos hr, Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left]
    by_cases hcop : Nat.gcd r s = 1
    · rw [if_pos hcop, one_mul, jacobiSym.sq_one' (by simpa [Int.gcd, Nat.gcd_comm] using hcop), one_mul]
    · rw [if_neg hcop, zero_mul, jacobiSym.pow_left]
      have hr0 : r ≠ 0 := by rcases hr with ⟨k, rfl⟩; omega
      have hJ0 : jacobiSym (s : ℤ) r = 0 :=
        jacobiSym.eq_zero_iff.2 ⟨hr0, by simpa [Int.gcd, Nat.gcd_comm] using hcop⟩
      rw [hJ0, zero_pow (by decide), zero_mul]
  · rw [if_neg hr, if_neg hr, mul_zero]

private lemma chiMinus_sq_mul (s b r : ℕ) :
    chiMinus (s ^ 2 * b) r = (if Nat.gcd r s = 1 then 1 else 0) * chiMinus b r := by
  rw [chiMinus_eq_chi4_mul_chiPlus, chiMinus_eq_chi4_mul_chiPlus, chiPlus_sq_mul]; ring

lemma GPlus_general {a : ℕ} (ha : 1 ≤ a) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ w : ℕ → ℤ,
      (∀ t : ℕ, GPlus a t = (ε : ℂ) * (2 * (Real.sqrt a : ℂ)) * (w t : ℂ)) ∧
      (∀ t ≤ 2 * a, w (2 * a - t) = -w t) ∧
      (1 < a → Even (w 0)) := by
  obtain ⟨s, b, hs, hb, hsq, rfl⟩ := exists_sq_mul_sqfree a ha
  obtain ⟨ε, hε, wb, hwb, hwb0⟩ := GPlus_sqfree hb hsq
  let wa : ℕ → ℤ := fun t =>
    ∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℤ) * chiPlus b d *
      (if s * (s / d) ∣ t then ((s / d : ℕ) : ℤ) * wb (t / (s * (s / d))) else 0)
  have hsqrt : (s : ℂ) * ((ε : ℂ) * (2 * (Real.sqrt b : ℂ))) =
      (ε : ℂ) * (2 * (Real.sqrt (s ^ 2 * b : ℕ) : ℂ)) := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg s),
        Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  have hwa : ∀ t : ℕ, GPlus (s ^ 2 * b) t = (ε : ℂ) * (2 * (Real.sqrt (s ^ 2 * b : ℕ) : ℂ)) * (wa t : ℂ) := by
    intro t
    unfold GPlus
    have hrew : ∀ r ∈ Finset.range (4 * (s ^ 2 * b)),
        (chiPlus (s ^ 2 * b) r : ℂ) * eMod (4 * (s ^ 2 * b)) ((r : ℤ) * t) =
        (((if Nat.gcd r s = 1 then (1 : ℤ) else 0) * chiPlus b r : ℤ) : ℂ) *
          eMod (4 * (s ^ 2 * b)) ((r : ℤ) * t) := by
      intro r _; rw [chiPlus_sq_mul]
    rw [Finset.sum_congr rfl hrew,
        G_sq_mul hs hb (chiPlus b)
          (fun r => by rw [chiPlus_mod hb (r + 4 * b), Nat.add_mod_right, ← chiPlus_mod hb r])
          (chiPlus_mul b) ((ε : ℂ) * (2 * (Real.sqrt b : ℂ))) wb hwb t, hsqrt]
  have hne0 : (ε : ℂ) * (2 * (Real.sqrt (s ^ 2 * b : ℕ) : ℂ)) ≠ 0 := by
    have hε0 : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have ha0 : (0 : ℝ) < ((s ^ 2 * b : ℕ) : ℝ) := by positivity
    have hrt0 : (Real.sqrt (s ^ 2 * b : ℕ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 ha0)
    exact mul_ne_zero hε0 (mul_ne_zero two_ne_zero hrt0)
  have hrefl : ∀ t ≤ 2 * (s ^ 2 * b), wa (2 * (s ^ 2 * b) - t) = -wa t := by
    intro t ht
    have h1 := GPlus_reflect ha ht
    rw [hwa (2 * (s ^ 2 * b) - t), hwa t] at h1
    have h2 : (wa (2 * (s ^ 2 * b) - t) : ℂ) = ((-wa t : ℤ) : ℂ) := by
      apply mul_left_cancel₀ hne0
      rw [Int.cast_neg]; linear_combination h1
    exact_mod_cast h2
  have hev0 : 1 < s ^ 2 * b → Even (wa 0) := by
    intro hgt
    by_cases hb1 : 1 < b
    · have h0 : wa 0 = 0 := by
        dsimp only [wa]
        refine Finset.sum_eq_zero fun d _ => ?_
        simp [hwb0 hb1]
      rw [h0]; exact ⟨0, rfl⟩
    · have hbeq : b = 1 := by omega
      subst hbeq
      have hs2 : 2 ≤ s := by nlinarith
      have htot_eq : GPlus (s ^ 2 * 1) 0 = ((Nat.totient (4 * s ^ 2) : ℕ) : ℂ) := by
        rw [mul_one, Nat.totient_eq_card_coprime, Finset.card_filter]
        unfold GPlus
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Nat.cast_zero, mul_zero, eMod_zero, mul_one]
        have hcop_iff : (4 * s ^ 2).Coprime r ↔ Odd r ∧ Nat.gcd r s = 1 := by
          rw [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (by decide : 0 < 2),
              show (4 : ℕ) = 2 ^ 2 by rfl, Nat.coprime_pow_left_iff (by decide : 0 < 2),
              Nat.prime_two.coprime_iff_not_dvd, Nat.Coprime, Nat.gcd_comm s r]
          constructor
          · rintro ⟨h2, hs'⟩; exact ⟨Nat.odd_iff.2 (by omega), hs'⟩
          · rintro ⟨ho, hs'⟩; exact ⟨ho.not_two_dvd_nat, hs'⟩
        rw [show chiPlus (s ^ 2) r = chiPlus (s ^ 2 * 1) r by rw [mul_one], chiPlus_sq_mul]
        unfold chiPlus
        by_cases hc : (4 * s ^ 2).Coprime r
        · rcases hcop_iff.1 hc with ⟨ho, hg⟩
          simp [hc, ho, hg]
        · rw [if_neg hc]
          by_cases ho : Odd r
          · have hg : Nat.gcd r s ≠ 1 := fun h => hc (hcop_iff.2 ⟨ho, h⟩)
            simp [ho, hg]
          · simp [ho]
      have htot_fac : (4 * s ^ 2).totient = 2 * s * (2 * s).totient := by
        have h1 := Nat.totient_gcd_mul_totient_mul (2 * s) (2 * s)
        rw [Nat.gcd_self, show 2 * s * (2 * s) = 4 * s ^ 2 by ring] at h1
        have hpos : 0 < (2 * s).totient := Nat.totient_pos.2 (by omega)
        apply Nat.eq_of_mul_eq_mul_left hpos
        linarith
      obtain ⟨k, hk⟩ := Nat.totient_even (by omega : 2 < 2 * s)
      have hval := hwa 0
      rw [htot_eq, htot_fac, hk] at hval
      have hsqrt_s : (Real.sqrt (s ^ 2 * 1 : ℕ) : ℂ) = (s : ℂ) := by
        rw [mul_one, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg s), Complex.ofReal_natCast]
      rw [hsqrt_s] at hval
      have h2s0 : (2 * (s : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (by exact_mod_cast (by omega : s ≠ 0))
      have hmulZ : (ε : ℂ) * (wa 0 : ℂ) = (((k + k : ℕ) : ℤ) : ℂ) := by
        apply mul_left_cancel₀ h2s0
        push_cast at hval ⊢
        linear_combination -hval
      have hZ : ε * wa 0 = (k : ℤ) + (k : ℤ) := by
        have hC : ((ε * wa 0 : ℤ) : ℂ) = (((k + k : ℕ) : ℤ) : ℂ) := by
          rw [Int.cast_mul]; exact hmulZ
        have hZ' : ε * wa 0 = ((k + k : ℕ) : ℤ) := by exact_mod_cast hC
        push_cast at hZ'
        exact hZ'
      rcases hε with rfl | rfl
      · exact ⟨(k : ℤ), by linarith⟩
      · exact ⟨-(k : ℤ), by linarith⟩
  exact ⟨ε, hε, wa, hwa, hrefl, hev0⟩

lemma GMinus_general {a : ℕ} (ha : 1 ≤ a) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ w : ℕ → ℤ,
      (∀ t : ℕ, GMinus a t = (ε : ℂ) * (2 * Complex.I * (Real.sqrt a : ℂ)) * (w t : ℂ)) ∧
      w 0 = 0 ∧
      (∀ t ≤ 2 * a, w (2 * a - t) = w t) ∧
      (1 < a → Even (w a)) := by
  obtain ⟨s, b, hs, hb, hsq, rfl⟩ := exists_sq_mul_sqfree a ha
  obtain ⟨ε, hε, wb, hwb⟩ := GMinus_sqfree hb hsq
  let wa : ℕ → ℤ := fun t =>
    ∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℤ) * chiMinus b d *
      (if s * (s / d) ∣ t then ((s / d : ℕ) : ℤ) * wb (t / (s * (s / d))) else 0)
  have hsqrt : (s : ℂ) * ((ε : ℂ) * (2 * Complex.I * (Real.sqrt b : ℂ))) =
      (ε : ℂ) * (2 * Complex.I * (Real.sqrt (s ^ 2 * b : ℕ) : ℂ)) := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg s),
        Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  have hwa : ∀ t : ℕ, GMinus (s ^ 2 * b) t =
      (ε : ℂ) * (2 * Complex.I * (Real.sqrt (s ^ 2 * b : ℕ) : ℂ)) * (wa t : ℂ) := by
    intro t
    unfold GMinus
    have hrew : ∀ r ∈ Finset.range (4 * (s ^ 2 * b)),
        (chiMinus (s ^ 2 * b) r : ℂ) * eMod (4 * (s ^ 2 * b)) ((r : ℤ) * t) =
        (((if Nat.gcd r s = 1 then (1 : ℤ) else 0) * chiMinus b r : ℤ) : ℂ) *
          eMod (4 * (s ^ 2 * b)) ((r : ℤ) * t) := by
      intro r _; rw [chiMinus_sq_mul]
    rw [Finset.sum_congr rfl hrew,
        G_sq_mul hs hb (chiMinus b)
          (fun r => by rw [chiMinus_mod hb (r + 4 * b), Nat.add_mod_right, ← chiMinus_mod hb r])
          (chiMinus_mul b) ((ε : ℂ) * (2 * Complex.I * (Real.sqrt b : ℂ))) wb hwb t, hsqrt]
  have hne0 : (ε : ℂ) * (2 * Complex.I * (Real.sqrt (s ^ 2 * b : ℕ) : ℂ)) ≠ 0 := by
    have hε0 : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have ha0 : (0 : ℝ) < ((s ^ 2 * b : ℕ) : ℝ) := by positivity
    have hrt0 : (Real.sqrt (s ^ 2 * b : ℕ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 ha0)
    exact mul_ne_zero hε0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hrt0)
  have hw0 : wa 0 = 0 := by
    have h1 := GMinus_zero ha
    rw [hwa 0] at h1
    have h2 : (wa 0 : ℂ) = 0 := (mul_eq_zero.1 h1).resolve_left hne0
    exact_mod_cast h2
  have hrefl : ∀ t ≤ 2 * (s ^ 2 * b), wa (2 * (s ^ 2 * b) - t) = wa t := by
    intro t ht
    have h1 := GMinus_reflect ha ht
    rw [hwa (2 * (s ^ 2 * b) - t), hwa t] at h1
    have h2 : (wa (2 * (s ^ 2 * b) - t) : ℂ) = (wa t : ℂ) := mul_left_cancel₀ hne0 h1
    exact_mod_cast h2
  have heva : 1 < s ^ 2 * b → Even (wa (s ^ 2 * b)) := by
    intro hgt
    obtain ⟨ε', hε', w', hw', _, hev'⟩ := GPlus_general ha
    have hhalf := GMinus_half ha
    rw [hwa (s ^ 2 * b), hw' 0] at hhalf
    have hfac : (2 * Complex.I * (Real.sqrt (s ^ 2 * b : ℕ) : ℂ)) ≠ 0 := by
      have ha0 : (0 : ℝ) < ((s ^ 2 * b : ℕ) : ℝ) := by positivity
      have hrt0 : (Real.sqrt (s ^ 2 * b : ℕ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 ha0)
      exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hrt0
    have hmul : (ε : ℂ) * (wa (s ^ 2 * b) : ℂ) = (ε' : ℂ) * (w' 0 : ℂ) := by
      apply mul_left_cancel₀ hfac
      linear_combination hhalf
    have hZ : ε * wa (s ^ 2 * b) = ε' * w' 0 := by
      have : ((ε * wa (s ^ 2 * b) : ℤ) : ℂ) = ((ε' * w' 0 : ℤ) : ℂ) := by push_cast; exact hmul
      exact_mod_cast this
    obtain ⟨k, hk⟩ := hev' hgt
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by linarith⟩
    · exact ⟨-k, by linarith⟩
    · exact ⟨k, by linarith⟩
  exact ⟨ε, hε, wa, hwa, hw0, hrefl, heva⟩

lemma GPlus_one_zero : GPlus 1 0 = 2 := by
  unfold GPlus chiPlus
  have h0 : ¬ Odd (0 : ℕ) := by decide
  have h1 : Odd (1 : ℕ) := by decide
  have h2 : ¬ Odd (2 : ℕ) := by decide
  have h3 : Odd (3 : ℕ) := by decide
  simp only [mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, mul_zero, eMod_zero, mul_one, h0, h1, h2, h3, ↓reduceIte,
      Nat.cast_one, jacobiSym.one_left, Int.cast_zero, Int.cast_one, add_zero]
  norm_num

lemma GPlus_one_one : GPlus 1 1 = 0 := by
  have h := GPlus_reflect (a := 1) le_rfl (t := 1) (by omega)
  have h2 : 2 * 1 - 1 = 1 := rfl
  rw [h2] at h
  have : (2 : ℂ) * GPlus 1 1 = 0 := by linear_combination h
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

lemma GMinus_one_one : GMinus 1 1 = 2 * Complex.I := by
  rw [GMinus_half (a := 1) le_rfl, GPlus_one_zero]; ring

end ShanksFourier

namespace ShanksGlue

private lemma bernoulli_sub_add_half_eq_U_real {a : ℕ} (ha : 1 ≤ a) (t k : ℕ) (hk : 1 ≤ k) :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli k)).eval ((t : ℝ) / (4 * (a : ℝ))) -
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli k)).eval ((t : ℝ) / (4 * (a : ℝ)) + 1 / 2) =
    -((k : ℝ) * (2 * (a : ℝ)) * (ShanksCore.U a (t : ℤ) (k - 1) : ℝ)) / (4 * (a : ℝ)) ^ k := by
  have hQ := ShanksCore.bernoulli_sub_add_half_eq_U ha (t : ℤ) k hk
  have hR := congrArg (algebraMap ℚ ℝ) hQ
  have hx1 : (algebraMap ℚ ℝ) (((t : ℤ) : ℚ) / (4 * (a : ℚ))) = (t : ℝ) / (4 * (a : ℝ)) := by
    simp
  have hx2 : (algebraMap ℚ ℝ) (((t : ℤ) : ℚ) / (4 * (a : ℚ)) + 1 / 2) =
      (t : ℝ) / (4 * (a : ℝ)) + 1 / 2 := by
    simp
  simp only [map_mul, map_sub, map_pow, map_neg, map_ofNat, map_natCast, map_intCast,
      ← Polynomial.eval_map_apply, hx1, hx2] at hR
  have h4a0 : (4 * (a : ℝ)) ^ k ≠ 0 := by positivity
  rw [eq_div_iff h4a0]
  linarith

private lemma U_half_odd_eq_zero {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) :
    ShanksCore.U a (a : ℤ) (2 * n - 1) = 0 := by
  have h := ShanksCore.U_reflect ha (a : ℤ) (2 * n - 1)
  have hsub : 2 * (a : ℤ) - (a : ℤ) = (a : ℤ) := by ring
  have hodd : Odd (2 * n - 1) := Nat.odd_iff.2 (by omega)
  rw [hsub, hodd.neg_one_pow] at h
  linarith

private lemma sum_Ico_rev {α : Type*} [AddCommMonoid α] (a : ℕ) (f : ℕ → α) :
    ∑ t ∈ Finset.Ico 1 a, f (a + t) = ∑ t ∈ Finset.Ico 1 a, f (2 * a - t) := by
  refine Finset.sum_bij (fun t _ => a - t) ?_ ?_ ?_ ?_
  · intro t ht
    rcases Finset.mem_Ico.1 ht with ⟨h1, h2⟩
    exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    rcases Finset.mem_Ico.1 ht₁ with ⟨_, h1⟩
    rcases Finset.mem_Ico.1 ht₂ with ⟨_, h2⟩
    omega
  · intro u hu
    rcases Finset.mem_Ico.1 hu with ⟨h1, h2⟩
    exact ⟨a - u, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
  · intro t ht
    rcases Finset.mem_Ico.1 ht with ⟨h1, h2⟩
    congr 1; omega

/-! ### OEIS A262144 (`d a n`) -/

lemma d_one_eq {n : ℕ} (hn : 1 ≤ n) :
    OMA.S_oeis_a262144.d 1 n = (((-1 : ℤ) ^ n * ShanksCore.U 1 0 (2 * n - 1) : ℤ) : ℝ) := by
  unfold OMA.S_oeis_a262144.d OMA.S_oeis_a262144.L
  rw [if_pos rfl, ShanksFourier.LPlus_eq_bernoulli le_rfl hn]
  have hsum2 : (∑ t ∈ Finset.range (2 * 1), (ShanksFourier.GPlus 1 t).re *
      ((Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * n))).eval ((t : ℝ) / (4 * (1 : ℕ))) -
       (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * n))).eval ((t : ℝ) / (4 * (1 : ℕ)) + 1 / 2))) =
      2 * (-(((2 * n : ℕ) : ℝ) * (2 * (1 : ℝ)) * (ShanksCore.U 1 0 (2 * n - 1) : ℝ)) / (4 * (1 : ℝ)) ^ (2 * n)) := by
    rw [show 2 * 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, ShanksFourier.GPlus_one_zero, ShanksFourier.GPlus_one_one]
    simp only [Complex.re_ofNat, Complex.zero_re, zero_mul, add_zero]
    rw [bernoulli_sub_add_half_eq_U_real le_rfl 0 (2 * n) (by omega)]
    simp
  rw [hsum2]
  have hfac : ((2 * n).factorial : ℝ) = ((2 * n : ℕ) : ℝ) * ((2 * n - 1).factorial : ℝ) := by
    have hnat : (2 * n).factorial = (2 * n) * (2 * n - 1).factorial := by
      conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, Nat.factorial_succ]
      rw [show 2 * n - 1 + 1 = 2 * n by omega]
    exact_mod_cast hnat
  rw [hfac]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfac0 : ((2 * n - 1).factorial : ℝ) ≠ 0 := by positivity
  have h2n0 : ((2 * n : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow : (2 * Real.pi) ^ (2 * n) * (2 * (1 : ℕ) / Real.pi) ^ (2 * n) = (4 * (1 : ℝ)) ^ (2 * n) := by
    rw [← mul_pow]; congr 1; push_cast; field_simp [hpi]; ring
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_succ (-1 : ℝ) n]
  have h4pos : (4 * (1 : ℝ)) ^ (2 * n) ≠ 0 := by positivity
  have hgoal : 2 * ((2 * n - 1).factorial : ℝ) *
      (1 / (4 * ((1 : ℕ) : ℝ)) * ((-1 : ℝ) ^ n * -1 * (2 * Real.pi) ^ (2 * n) / 2 /
        (((2 * n : ℕ) : ℝ) * ((2 * n - 1).factorial : ℝ))) *
      (2 * (-(((2 * n : ℕ) : ℝ) * (2 * (1 : ℝ)) * (ShanksCore.U 1 0 (2 * n - 1) : ℝ)) /
        (4 * (1 : ℝ)) ^ (2 * n)))) * (2 * ((1 : ℕ) : ℝ) / Real.pi) ^ (2 * n) =
      (-1 : ℝ) ^ n * (ShanksCore.U 1 0 (2 * n - 1) : ℝ) := by
    calc 2 * ((2 * n - 1).factorial : ℝ) *
          (1 / (4 * ((1 : ℕ) : ℝ)) * ((-1 : ℝ) ^ n * -1 * (2 * Real.pi) ^ (2 * n) / 2 /
            (((2 * n : ℕ) : ℝ) * ((2 * n - 1).factorial : ℝ))) *
          (2 * (-(((2 * n : ℕ) : ℝ) * (2 * (1 : ℝ)) * (ShanksCore.U 1 0 (2 * n - 1) : ℝ)) /
            (4 * (1 : ℝ)) ^ (2 * n)))) * (2 * ((1 : ℕ) : ℝ) / Real.pi) ^ (2 * n)
        = (((2 * Real.pi) ^ (2 * n) * (2 * ((1 : ℕ) : ℝ) / Real.pi) ^ (2 * n)) / (4 * (1 : ℝ)) ^ (2 * n)) *
          ((-1 : ℝ) ^ n * (ShanksCore.U 1 0 (2 * n - 1) : ℝ)) *
          ((((2 * n : ℕ) : ℝ) * ((2 * n - 1).factorial : ℝ)) /
            (((2 * n : ℕ) : ℝ) * ((2 * n - 1).factorial : ℝ))) := by
              push_cast; ring
      _ = (-1 : ℝ) ^ n * (ShanksCore.U 1 0 (2 * n - 1) : ℝ) := by
            rw [hpow, div_self h4pos, div_self (mul_ne_zero h2n0 hfac0)]
            ring
  exact hgoal

lemma d_gt_one_eq {a : ℕ} (ha : 1 < a) :
    ∃ (ε w0 : ℤ) (w : ℕ → ℤ), ∀ n : ℕ, 1 ≤ n →
      OMA.S_oeis_a262144.d a n = ((ε * (w0 * ((-1 : ℤ) ^ n * ShanksCore.U a 0 (2 * n - 1)) +
        ∑ t ∈ Finset.Ico 1 a, w t * ((-1 : ℤ) ^ n * ShanksCore.U a t (2 * n - 1))) : ℤ) : ℝ) := by
  have ha1 : 1 ≤ a := by omega
  obtain ⟨ε, _, w, hw, hrefl, hev0⟩ := ShanksFourier.GPlus_general ha1
  obtain ⟨w0, hw0⟩ := hev0 ha
  refine ⟨ε, w0, w, fun n hn => ?_⟩
  unfold OMA.S_oeis_a262144.d OMA.S_oeis_a262144.L
  rw [if_neg (by omega : a ≠ 1), ShanksFourier.LPlus_eq_bernoulli ha1 hn]
  have hGre : ∀ t : ℕ, (ShanksFourier.GPlus a t).re = (ε : ℝ) * (2 * Real.sqrt a) * (w t : ℝ) := by
    intro t
    rw [hw t]
    have : ((ε : ℂ) * (2 * (Real.sqrt a : ℂ)) * (w t : ℂ)) =
        (((ε : ℝ) * (2 * Real.sqrt a) * (w t : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
  have hsum_rew :
      (∑ t ∈ Finset.range (2 * a), (ShanksFourier.GPlus a t).re *
        ((Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * n))).eval ((t : ℝ) / (4 * a)) -
         (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * n))).eval ((t : ℝ) / (4 * a) + 1 / 2))) =
      ((ε : ℝ) * (2 * Real.sqrt a) * (-(((2 * n : ℕ) : ℝ) * (2 * (a : ℝ))) / (4 * (a : ℝ)) ^ (2 * n))) *
        ((∑ t ∈ Finset.range (2 * a), w t * ShanksCore.U a (t : ℤ) (2 * n - 1) : ℤ) : ℝ) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hGre t, bernoulli_sub_add_half_eq_U_real ha1 t (2 * n) (by omega), Int.cast_mul]
    ring
  rw [hsum_rew]
  have hpair : ∑ t ∈ Finset.range (2 * a), w t * ShanksCore.U a (t : ℤ) (2 * n - 1) =
      2 * (w0 * ShanksCore.U a 0 (2 * n - 1) +
        ∑ t ∈ Finset.Ico 1 a, w t * ShanksCore.U a (t : ℤ) (2 * n - 1)) := by
    rw [show 2 * a = a + a by omega, Finset.sum_range_add]
    have hfirst : ∑ t ∈ Finset.range a, w t * ShanksCore.U a (t : ℤ) (2 * n - 1) =
        w 0 * ShanksCore.U a 0 (2 * n - 1) +
        ∑ t ∈ Finset.Ico 1 a, w t * ShanksCore.U a (t : ℤ) (2 * n - 1) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot ha1]; simp
    have hsecond : ∑ t ∈ Finset.range a, w (a + t) * ShanksCore.U a ((a + t : ℕ) : ℤ) (2 * n - 1) =
        w a * ShanksCore.U a (a : ℤ) (2 * n - 1) +
        ∑ t ∈ Finset.Ico 1 a, w (a + t) * ShanksCore.U a ((a + t : ℕ) : ℤ) (2 * n - 1) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot ha1]; simp
    rw [hfirst, hsecond, U_half_odd_eq_zero ha1 hn, mul_zero, zero_add,
        sum_Ico_rev a (fun k => w k * ShanksCore.U a (k : ℤ) (2 * n - 1))]
    have hrev_eq : ∑ t ∈ Finset.Ico 1 a, w (2 * a - t) * ShanksCore.U a ((2 * a - t : ℕ) : ℤ) (2 * n - 1) =
        ∑ t ∈ Finset.Ico 1 a, w t * ShanksCore.U a (t : ℤ) (2 * n - 1) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rcases Finset.mem_Ico.1 ht with ⟨_, hta⟩
      rw [hrefl t (by omega), show ((2 * a - t : ℕ) : ℤ) = 2 * (a : ℤ) - (t : ℤ) by omega,
          ShanksCore.U_reflect ha1 (t : ℤ) (2 * n - 1),
          (Nat.odd_iff.2 (by omega : (2 * n - 1) % 2 = 1)).neg_one_pow]
      ring
    rw [hrev_eq, hw0]; ring
  rw [hpair]
  have hfac : ((2 * n).factorial : ℝ) = ((2 * n : ℕ) : ℝ) * ((2 * n - 1).factorial : ℝ) := by
    have hnat : (2 * n).factorial = (2 * n) * (2 * n - 1).factorial := by
      conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, Nat.factorial_succ]
      rw [show 2 * n - 1 + 1 = 2 * n by omega]
    exact_mod_cast hnat
  rw [hfac]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  have hrt0 : Real.sqrt a ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
  have hfac0 : ((2 * n - 1).factorial : ℝ) ≠ 0 := by positivity
  have h2n0 : ((2 * n : ℕ) : ℝ) ≠ 0 := by positivity
  have h4a0 : (4 * (a : ℝ)) ^ (2 * n) ≠ 0 := by positivity
  have hpow : (2 * Real.pi) ^ (2 * n) * (2 * (a : ℝ) / Real.pi) ^ (2 * n) = (4 * (a : ℝ)) ^ (2 * n) := by
    rw [← mul_pow]; congr 1; field_simp [hpi]; ring
  set S : ℝ := (w0 : ℝ) * (ShanksCore.U a 0 (2 * n - 1) : ℝ) +
      ∑ t ∈ Finset.Ico 1 a, (w t : ℝ) * (ShanksCore.U a (t : ℤ) (2 * n - 1) : ℝ)
  have hS_lhs : ((2 * (w0 * ShanksCore.U a 0 (2 * n - 1) +
      ∑ t ∈ Finset.Ico 1 a, w t * ShanksCore.U a (t : ℤ) (2 * n - 1)) : ℤ) : ℝ) = 2 * S := by
    dsimp only [S]; push_cast; rfl
  have hS_rhs : ((ε * (w0 * ((-1 : ℤ) ^ n * ShanksCore.U a 0 (2 * n - 1)) +
      ∑ t ∈ Finset.Ico 1 a, w t * ((-1 : ℤ) ^ n * ShanksCore.U a (t : ℤ) (2 * n - 1))) : ℤ) : ℝ) =
      (ε : ℝ) * (-1 : ℝ) ^ n * S := by
    dsimp only [S]
    push_cast
    have : ∑ x ∈ Finset.Ico 1 a, (w x : ℝ) * ((-1 : ℝ) ^ n * (ShanksCore.U a (x : ℤ) (2 * n - 1) : ℝ)) =
        (-1 : ℝ) ^ n * ∑ x ∈ Finset.Ico 1 a, (w x : ℝ) * (ShanksCore.U a (x : ℤ) (2 * n - 1) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [this]; ring
  rw [hS_lhs, hS_rhs, pow_succ (-1 : ℝ) n]
  calc 1 / Real.sqrt a * ((2 * n - 1).factorial : ℝ) *
        (1 / (4 * (a : ℝ)) * ((-1 : ℝ) ^ n * -1 * (2 * Real.pi) ^ (2 * n) / 2 /
          (((2 * n : ℕ) : ℝ) * ((2 * n - 1).factorial : ℝ))) *
        ((ε : ℝ) * (2 * Real.sqrt a) * (-(((2 * n : ℕ) : ℝ) * (2 * (a : ℝ))) / (4 * (a : ℝ)) ^ (2 * n)) *
          (2 * S))) * (2 * (a : ℝ) / Real.pi) ^ (2 * n)
      = (((2 * Real.pi) ^ (2 * n) * (2 * (a : ℝ) / Real.pi) ^ (2 * n)) / (4 * (a : ℝ)) ^ (2 * n)) *
        (Real.sqrt a / Real.sqrt a) * ((a : ℝ) / (a : ℝ)) *
        ((((2 * n : ℕ) : ℝ) * ((2 * n - 1).factorial : ℝ)) /
          (((2 * n : ℕ) : ℝ) * ((2 * n - 1).factorial : ℝ))) *
        ((ε : ℝ) * (-1 : ℝ) ^ n * S) := by ring
    _ = (ε : ℝ) * (-1 : ℝ) ^ n * S := by
        rw [hpow, div_self h4a0, div_self hrt0, div_self ha0, div_self (mul_ne_zero h2n0 hfac0)]
        ring

lemma solve_a262144 : ∀ r n m : ℕ, 1 ≤ r → 1 ≤ n → ∃ z : ℤ, OMA.S_oeis_a262144.e r n m = z := by
  intro r a m hr ha
  have he0 : OMA.S_oeis_a262144.e r a 0 = 1 := by unfold OMA.S_oeis_a262144.e; simp
  have herec : ∀ k : ℕ, 1 ≤ k →
      OMA.S_oeis_a262144.e r a k = (1 / (k : ℝ)) * ∑ i : Fin k, OMA.S_oeis_a262144.d a (i.1 + 1 + r) * OMA.S_oeis_a262144.e r a (k - 1 - i.1) := by
    intro k hk
    conv_lhs => unfold OMA.S_oeis_a262144.e
    rw [dif_neg (by omega : k ≠ 0)]
  by_cases ha1 : a = 1
  · subst ha1
    let s : ℕ → ℤ := fun k => (-1 : ℤ) ^ (k + r) * ShanksCore.U 1 0 (2 * (k + r) - 1)
    refine ShanksCore.gauss_cong_imp_exp_int s ?_ (OMA.S_oeis_a262144.e r 1) he0 ?_ m
    · intro p hp k hk t ht
      exact ShanksCore.signed_U_odd_gauss 1 0 r hr hp hk ht
    · intro k hk
      rw [herec k hk]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [d_one_eq (by omega)]
  · obtain ⟨ε, w0, w, hd⟩ := d_gt_one_eq (by omega : 1 < a)
    let s : ℕ → ℤ := fun k => ε * (w0 * ((-1 : ℤ) ^ (k + r) * ShanksCore.U a 0 (2 * (k + r) - 1)) +
        ∑ t ∈ Finset.Ico 1 a, w t * ((-1 : ℤ) ^ (k + r) * ShanksCore.U a (t : ℤ) (2 * (k + r) - 1)))
    refine ShanksCore.gauss_cong_imp_exp_int s ?_ (OMA.S_oeis_a262144.e r a) he0 ?_ m
    · intro p hp k hk t ht
      dsimp only [s]
      rw [← mul_sub]
      refine dvd_mul_of_dvd_right ?_ ε
      have hsub :
          (w0 * ((-1 : ℤ) ^ (p ^ k * t + r) * ShanksCore.U a 0 (2 * (p ^ k * t + r) - 1)) +
            ∑ x ∈ Finset.Ico 1 a, w x * ((-1 : ℤ) ^ (p ^ k * t + r) * ShanksCore.U a (x : ℤ) (2 * (p ^ k * t + r) - 1))) -
          (w0 * ((-1 : ℤ) ^ (p ^ (k - 1) * t + r) * ShanksCore.U a 0 (2 * (p ^ (k - 1) * t + r) - 1)) +
            ∑ x ∈ Finset.Ico 1 a, w x * ((-1 : ℤ) ^ (p ^ (k - 1) * t + r) * ShanksCore.U a (x : ℤ) (2 * (p ^ (k - 1) * t + r) - 1))) =
          w0 * ((-1 : ℤ) ^ (p ^ k * t + r) * ShanksCore.U a 0 (2 * (p ^ k * t + r) - 1) -
            (-1 : ℤ) ^ (p ^ (k - 1) * t + r) * ShanksCore.U a 0 (2 * (p ^ (k - 1) * t + r) - 1)) +
          ∑ x ∈ Finset.Ico 1 a, w x * ((-1 : ℤ) ^ (p ^ k * t + r) * ShanksCore.U a (x : ℤ) (2 * (p ^ k * t + r) - 1) -
            (-1 : ℤ) ^ (p ^ (k - 1) * t + r) * ShanksCore.U a (x : ℤ) (2 * (p ^ (k - 1) * t + r) - 1)) := by
        rw [show ∀ A B C D : ℤ, (A + B) - (C + D) = (A - C) + (B - D) by intros; ring, ← Finset.sum_sub_distrib]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsub]
      refine dvd_add (dvd_mul_of_dvd_right (ShanksCore.signed_U_odd_gauss a 0 r hr hp hk ht) w0) ?_
      refine Finset.dvd_sum fun x _ =>
        dvd_mul_of_dvd_right (ShanksCore.signed_U_odd_gauss a (x : ℤ) r hr hp hk ht) (w x)
    · intro k hk
      rw [herec k hk]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hd (i.1 + 1 + r) (by omega)]

end ShanksGlue

theorem OMA.solution : type_of% @OMA.S_oeis_a262144.main :=
  ShanksGlue.solve_a262144
