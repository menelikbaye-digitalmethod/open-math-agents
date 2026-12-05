import OMAStatements.S_oeis_a181080
import Mathlib

namespace OMA.S_oeis_a181080

open PowerSeries BigOperators

/-! ### Part 1: `p`-integrality of rationals -/

private def isPInt (p : ℕ) (q : ℚ) : Prop :=
  ∃ (num : ℤ) (den : ℕ), ¬ p ∣ den ∧ q = (num : ℚ) / (den : ℚ)

private lemma isPInt_int {p : ℕ} (hp : p.Prime) (z : ℤ) : isPInt p (z : ℚ) :=
  ⟨z, 1, hp.not_dvd_one, by simp⟩

private lemma isPInt_zero {p : ℕ} (hp : p.Prime) : isPInt p 0 :=
  ⟨0, 1, hp.not_dvd_one, by simp⟩

private lemma isPInt_neg {p : ℕ} {x : ℚ} (hx : isPInt p x) : isPInt p (-x) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  exact ⟨-a, b, hb, by push_cast; ring⟩

private lemma isPInt_add {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : isPInt p x) (hy : isPInt p y) :
    isPInt p (x + y) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  obtain ⟨c, d, hd, rfl⟩ := hy
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by intro h; subst h; exact hb (dvd_zero p))
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by intro h; subst h; exact hd (dvd_zero p))
  refine ⟨a * d + c * b, b * d, fun h => (hp.dvd_mul.mp h).elim hb hd, ?_⟩
  push_cast; field_simp [hb0, hd0]

private lemma isPInt_sub {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : isPInt p x) (hy : isPInt p y) :
    isPInt p (x - y) := by
  rw [sub_eq_add_neg]; exact isPInt_add hp hx (isPInt_neg hy)

private lemma isPInt_mul {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : isPInt p x) (hy : isPInt p y) :
    isPInt p (x * y) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  obtain ⟨c, d, hd, rfl⟩ := hy
  refine ⟨a * c, b * d, fun h => (hp.dvd_mul.mp h).elim hb hd, ?_⟩
  push_cast; ring

private lemma isPInt_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, isPInt p (f i)) : isPInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPInt_zero hp
  | @insert a s has ih =>
      rw [Finset.sum_insert has]
      exact isPInt_add hp (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma not_dvd_den_of_isPInt {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : isPInt p q) :
    ¬ p ∣ q.den := by
  obtain ⟨a, b, hb, heq⟩ := hq
  have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero p)
  have h1 : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq_eq] at heq
    have hqd0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hbq0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
    field_simp [hqd0, hbq0] at heq
    linarith
  have hz : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast h1
  intro hpd
  have hpdz : (p : ℤ) ∣ (q.den : ℤ) := Int.natCast_dvd_natCast.mpr hpd
  have hprod : (p : ℤ) ∣ q.num * (b : ℤ) := by rw [hz]; exact dvd_mul_of_dvd_right hpdz a
  have hpn : (p : ℤ) ∣ q.num := by
    have hcop : IsCoprime (p : ℤ) (b : ℤ) := (hp.coprime_iff_not_dvd.mpr hb).isCoprime
    exact hcop.dvd_of_dvd_mul_right hprod
  have hp_num : p ∣ q.num.natAbs := by
    obtain ⟨t, ht⟩ := hpn
    exact ⟨t.natAbs, by
      have := congr_arg Int.natAbs ht
      simpa [Int.natAbs_mul] using this⟩
  have hcop_q : Nat.Coprime q.num.natAbs q.den := q.reduced
  exact hp.not_dvd_one (hcop_q ▸ Nat.dvd_gcd hp_num hpd)

private lemma isInt_of_forall_prime_isPInt {q : ℚ} (h : ∀ p : ℕ, p.Prime → isPInt p q) :
    ∃ z : ℤ, q = (z : ℚ) := by
  have hden : q.den = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    exact not_dvd_den_of_isPInt hp (h p hp) hpd
  refine ⟨q.num, ?_⟩
  rw [← Rat.num_div_den q, hden]
  simp

/-! ### Part 2: `p`-adic valuation of factorials `v_p(k!) ≤ k - 1` -/

private lemma factorization_factorial_rec {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, (Nat.factorial k).factorization p = k / p + (Nat.factorial (k / p)).factorization p := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k),
          Finsupp.add_apply, ih]
      by_cases hdiv : p ∣ k + 1
      · obtain ⟨q, hq⟩ := hdiv
        have hq_pos : 1 ≤ q := by
          by_contra h0; have : q = 0 := by omega
          rw [this, mul_zero] at hq; omega
        have hdiv1 : (k + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left _ hp.pos]
        have hdiv0 : k / p = q - 1 := by
          have hkeq : k = p * (q - 1) + (p - 1) := by
            cases q with
            | zero => omega
            | succ q' => rw [Nat.mul_succ] at hq; simp only [Nat.add_sub_cancel]; have := hp.two_le; omega
          rw [hkeq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by have := hp.two_le; omega), add_zero]
        have hfac_q : Nat.factorial q = q * Nat.factorial (q - 1) := by
          cases q with
          | zero => omega
          | succ q' => simp [Nat.factorial_succ]
        rw [Nat.succ_eq_add_one, hdiv1, hdiv0, hq, Nat.factorization_mul hp.ne_zero (by omega), Finsupp.add_apply,
            hp.factorization_self, hfac_q, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
            Finsupp.add_apply]
        omega
      · have hdiv_eq : (k + 1) / p = k / p := by
          have hmod : (k + 1) % p ≠ 0 := fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
          have h1 := Nat.div_add_mod k p
          have h2 := Nat.div_add_mod (k + 1) p
          have hlt1 := Nat.mod_lt k hp.pos
          have hlt2 := Nat.mod_lt (k + 1) hp.pos
          have hp1 : 1 ≤ (k + 1) % p := Nat.pos_of_ne_zero hmod
          by_contra hne
          have hlt : k / p < (k + 1) / p := lt_of_le_of_ne (Nat.div_le_div_right (by omega)) (Ne.symm hne)
          have : p * (k / p + 1) ≤ p * ((k + 1) / p) := Nat.mul_le_mul_left p hlt
          nlinarith
        rw [hdiv_eq, Nat.factorization_eq_zero_of_not_dvd hdiv, zero_add]

private lemma factorization_factorial_lt {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, 1 ≤ k → (Nat.factorial k).factorization p ≤ k - 1 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [factorization_factorial_rec hp]
    by_cases hlt : k < p
    · rw [Nat.div_eq_of_lt hlt]; simp
    · have hq_pos : 1 ≤ k / p := Nat.div_pos (by omega) hp.pos
      have hq_lt : k / p < k := Nat.div_lt_self (by omega) hp.one_lt
      have ih' := ih (k / p) hq_lt hq_pos
      have h2q : 2 * (k / p) ≤ k := by
        have := Nat.mul_div_le k p
        have := hp.two_le
        nlinarith
      omega

private lemma isPInt_pow_div_factorial {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    isPInt p ((p : ℚ) ^ (k - 1) / (Nat.factorial k : ℚ)) := by
  set F := Nat.factorial k
  set v := F.factorization p
  set u := F / p ^ v
  have hF_pos : 0 < F := Nat.factorial_pos k
  have hpow_dvd : p ^ v ∣ F := Nat.ordProj_dvd F p
  have hFu : p ^ v * u = F := Nat.mul_div_cancel' hpow_dvd
  have hpu : ¬ p ∣ u := by
    intro h
    have hpow1 : p ^ (v + 1) ∣ F := by
      rw [← hFu, pow_succ]; exact Nat.mul_dvd_mul_left (p ^ v) h
    have hle := (hp.pow_dvd_iff_le_factorization hF_pos.ne').mp hpow1
    omega
  have hv_le : v ≤ k - 1 := factorization_factorial_lt hp k hk
  refine ⟨((p ^ (k - 1 - v) : ℕ) : ℤ), u, hpu, ?_⟩
  have hF_cast : (F : ℚ) = (p : ℚ) ^ v * (u : ℚ) := by exact_mod_cast hFu.symm
  have hpv0 : (p : ℚ) ^ v ≠ 0 := by
    have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    positivity
  have hu0 : (u : ℚ) ≠ 0 := by
    exact_mod_cast (show u ≠ 0 by intro h; rw [h, mul_zero] at hFu; omega)
  have hexp : (p : ℚ) ^ (k - 1) = (p : ℚ) ^ (k - 1 - v) * (p : ℚ) ^ v := by
    rw [← pow_add]; congr 1; omega
  rw [show (Nat.factorial k : ℚ) = (F : ℚ) from rfl, hF_cast, hexp]
  push_cast
  field_simp [hpv0, hu0]

/-! ### Part 3: Formal `expSeries` and `substPow p` (i.e. `F(X^p)`) -/

private noncomputable def expCoeffs (G : PowerSeries ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
      (∑ k : Fin (n + 1),
        ((k.val + 1 : ℕ) : ℚ) * coeff (k.val + 1) G * expCoeffs G (n - k.val)) /
        ((n + 1 : ℕ) : ℚ)
termination_by n => n
decreasing_by
  have := k.isLt
  omega

private noncomputable def expSeries (G : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (expCoeffs G)

private lemma coeff_zero_expSeries (G : PowerSeries ℚ) :
    coeff 0 (expSeries G) = 1 := by
  rw [expSeries, coeff_mk, expCoeffs]

private lemma expSeries_ode (G : PowerSeries ℚ) :
    PowerSeries.X * derivative ℚ (expSeries G) =
      expSeries G * (PowerSeries.X * derivative ℚ G) := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
      rw [coeff_zero_X_mul, coeff_zero_eq_constantCoeff, map_mul,
          ← coeff_zero_eq_constantCoeff, coeff_zero_X_mul, mul_zero]
  | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, expSeries,
          coeff_mk, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i (PowerSeries.mk (expCoeffs G)) *
              coeff j (PowerSeries.X * derivative ℚ G))]
      rw [expCoeffs]
      have hpos : ((n : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      rw [div_mul_cancel₀ _ hpos]
      rw [Finset.sum_range_succ, Nat.sub_self, coeff_zero_X_mul, mul_zero, add_zero]
      rw [Fin.sum_univ_eq_sum_range
        (fun k => ((k : ℚ) + 1) * coeff (k + 1) G * expCoeffs G (n - k)) (n + 1)]
      rw [← Finset.sum_range_reflect
        (fun k => ((k : ℚ) + 1) * coeff (k + 1) G * expCoeffs G (n - k)) (n + 1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < n + 1 := Finset.mem_range.mp hi
      rw [coeff_mk]
      have h1 : n + 1 - 1 - i + 1 = n + 1 - i := by omega
      have h2 : n - (n + 1 - 1 - i) = i := by omega
      have h3 : n + 1 - i = (n - i) + 1 := by omega
      rw [h1, h2, h3, coeff_succ_X_mul, coeff_derivative]
      have h4 : ((n + 1 - 1 - i : ℕ) : ℚ) + 1 = ((n - i : ℕ) : ℚ) + 1 := by
        rw [show n + 1 - 1 - i = n - i by omega]
      rw [h4]
      ring

private lemma eq_expSeries_upTo {G F : PowerSeries ℚ} {N : ℕ}
    (h0 : coeff 0 F = 1)
    (hode : ∀ n, 1 ≤ n → n ≤ N →
      coeff n (PowerSeries.X * derivative ℚ F) =
      coeff n (F * (PowerSeries.X * derivative ℚ G))) :
    ∀ n ≤ N, coeff n F = coeff n (expSeries G) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [h0, coeff_zero_expSeries]
    | succ n =>
        have hF := hode (n + 1) (by omega) hn
        have hE := congr_arg (coeff (n + 1)) (expSeries_ode G)
        rw [coeff_succ_X_mul, coeff_derivative, coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => coeff i F *
                coeff j (PowerSeries.X * derivative ℚ G))] at hF
        rw [coeff_succ_X_mul, coeff_derivative, coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => coeff i (expSeries G) *
                coeff j (PowerSeries.X * derivative ℚ G))] at hE
        rw [Finset.sum_range_succ, Nat.sub_self, coeff_zero_X_mul, mul_zero, add_zero] at hF hE
        have hsum :
            ∑ k ∈ Finset.range (n + 1),
              coeff k F * coeff (n + 1 - k) (PowerSeries.X * derivative ℚ G) =
            ∑ k ∈ Finset.range (n + 1),
              coeff k (expSeries G) *
                coeff (n + 1 - k) (PowerSeries.X * derivative ℚ G) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [ih k (Finset.mem_range.mp hk) (by have := Finset.mem_range.mp hk; omega)]
        rw [hsum, ← hE] at hF
        have hpos : ((n : ℚ) + 1) ≠ 0 := by positivity
        exact mul_right_cancel₀ hpos hF

private lemma eq_expSeries_of_ode {G F : PowerSeries ℚ}
    (h0 : coeff 0 F = 1)
    (hode : PowerSeries.X * derivative ℚ F =
      F * (PowerSeries.X * derivative ℚ G)) :
    F = expSeries G := by
  apply PowerSeries.ext; intro n
  exact eq_expSeries_upTo h0 (fun m _ _ => congr_arg (coeff m) hode) n (le_refl n)

private lemma expSeries_add (G₁ G₂ : PowerSeries ℚ) :
    expSeries (G₁ + G₂) = expSeries G₁ * expSeries G₂ := by
  symm
  apply eq_expSeries_of_ode
  · rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff,
        coeff_zero_expSeries, coeff_zero_expSeries, mul_one]
  · rw [Derivation.leibniz, map_add, mul_add, mul_add]
    simp only [smul_eq_mul]
    have h1 := expSeries_ode G₁
    have h2 := expSeries_ode G₂
    calc
      PowerSeries.X * (expSeries G₁ * derivative ℚ (expSeries G₂)) +
          PowerSeries.X * (expSeries G₂ * derivative ℚ (expSeries G₁))
        = expSeries G₁ * (PowerSeries.X * derivative ℚ (expSeries G₂)) +
            expSeries G₂ * (PowerSeries.X * derivative ℚ (expSeries G₁)) := by ring
      _ = expSeries G₁ * (expSeries G₂ * (PowerSeries.X * derivative ℚ G₂)) +
            expSeries G₂ * (expSeries G₁ * (PowerSeries.X * derivative ℚ G₁)) := by
            rw [h1, h2]
      _ = expSeries G₁ * expSeries G₂ *
            (PowerSeries.X * derivative ℚ G₁ +
             PowerSeries.X * derivative ℚ G₂) := by ring

private lemma expSeries_zero : expSeries 0 = 1 := by
  symm
  apply eq_expSeries_of_ode
  · simp
  · simp

private lemma expSeries_nsmul (G : PowerSeries ℚ) (m : ℕ) :
    expSeries (PowerSeries.C (m : ℚ) * G) = (expSeries G) ^ m := by
  induction m with
  | zero => simp [expSeries_zero]
  | succ m ih =>
      rw [Nat.cast_succ, map_add, map_one, add_mul, one_mul, expSeries_add, ih, pow_succ]

/-- Formal substitution `F(X^p)`. -/
private noncomputable def substPow (p : ℕ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if p ∣ n then coeff (n / p) F else 0

private lemma coeff_substPow (p : ℕ) (F : PowerSeries ℚ) (n : ℕ) :
    coeff n (substPow p F) = if p ∣ n then coeff (n / p) F else 0 := by
  rw [substPow, coeff_mk]

private lemma substPow_mul {p : ℕ} (hp : 0 < p) (F G : PowerSeries ℚ) :
    substPow p (F * G) = substPow p F * substPow p G := by
  apply PowerSeries.ext; intro n
  rw [coeff_substPow]
  conv_rhs =>
    rw [coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i (substPow p F) * coeff j (substPow p G))]
  by_cases hdiv : p ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hp]
    rw [coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i F * coeff j G)]
    have hsub : (Finset.range (m + 1)).image (fun k => p * k) ⊆ Finset.range (p * m + 1) := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hkl : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact Finset.mem_range.mpr (by nlinarith)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hp hab)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkl : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub_eq : p * m - p * k = p * (m - k) := (Nat.mul_sub_left_distrib p m k).symm
      rw [coeff_substPow, coeff_substPow, hsub_eq]
      simp [dvd_mul_right, Nat.mul_div_cancel_left _ hp]
    · intro x hx hnot
      rw [coeff_substPow]
      split_ifs with hpx
      · exfalso; apply hnot
        obtain ⟨k, rfl⟩ := hpx
        have hxl : p * k ≤ p * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        have hkl : k ≤ m := Nat.le_of_mul_le_mul_left hxl hp
        exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      · rw [zero_mul]
  · simp only [hdiv, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkl : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_substPow, coeff_substPow]
    split_ifs with h1 h2
    · exfalso; apply hdiv
      rw [← Nat.add_sub_of_le hkl]
      exact dvd_add h1 h2
    · ring
    · ring
    · ring

private lemma X_mul_deriv_substPow {p : ℕ} (hp : 0 < p) (F : PowerSeries ℚ) :
    PowerSeries.X * derivative ℚ (substPow p F) =
      PowerSeries.C (p : ℚ) * substPow p (PowerSeries.X * derivative ℚ F) := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
      rw [coeff_zero_X_mul, coeff_C_mul, coeff_substPow]
      simp [coeff_zero_X_mul]
  | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, coeff_substPow,
          coeff_C_mul, coeff_substPow]
      by_cases hdiv : p ∣ n + 1
      · simp only [hdiv, ↓reduceIte]
        obtain ⟨m, hm⟩ := hdiv
        have hm_pos : 1 ≤ m := by
          by_contra h0; have : m = 0 := by omega
          rw [this, mul_zero] at hm; omega
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        have hdiv_eq : (n + 1) / p = m' + 1 := by rw [hm, Nat.mul_div_cancel_left _ hp]
        rw [hdiv_eq, coeff_succ_X_mul, coeff_derivative]
        have hcast : ((n : ℚ) + 1) = (p : ℚ) * ((m' : ℚ) + 1) := by exact_mod_cast hm
        rw [hcast]; ring
      · simp [hdiv]

private lemma expSeries_substPow {p : ℕ} (hp : 0 < p) (G : PowerSeries ℚ) :
    expSeries (substPow p G) = substPow p (expSeries G) := by
  symm
  apply eq_expSeries_of_ode
  · rw [coeff_substPow]; simp [coeff_zero_expSeries]
  · rw [X_mul_deriv_substPow hp, X_mul_deriv_substPow hp, expSeries_ode, substPow_mul hp]
    ring

/-! ### Part 4: Dwork's Lemma -/

private lemma exp_p_mul_div_p_isPInt {p N : ℕ} (hp : p.Prime) {F : PowerSeries ℚ}
    (hF0 : coeff 0 F = 0)
    (hFp : ∀ n ≤ N, isPInt p (coeff n F)) :
    ∀ n, 1 ≤ n → n ≤ N → isPInt p (coeff n (expSeries (PowerSeries.C (p : ℚ) * F)) / (p : ℚ)) := by
  have hFpow_pInt : ∀ (k n : ℕ), n ≤ N → isPInt p (coeff n (F ^ k)) := by
    intro k
    induction k with
    | zero =>
        intro n _
        rw [pow_zero, coeff_one]
        split_ifs
        · exact isPInt_int hp 1
        · exact isPInt_zero hp
    | succ k ih =>
        intro n hn
        rw [pow_succ, coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => coeff i (F ^ k) * coeff j F)]
        refine isPInt_sum hp _ _ fun j hj => ?_
        have hjl : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact isPInt_mul hp (ih j (by omega)) (hFp (n - j) (by omega))
  have hFpow_zero : ∀ (k n : ℕ), n < k → coeff n (F ^ k) = 0 := by
    intro k
    induction k with
    | zero => intro n hn; omega
    | succ k ih =>
        intro n hn
        rw [pow_succ, coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => coeff i (F ^ k) * coeff j F)]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjl : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hjn : j = n
        · subst hjn; rw [Nat.sub_self, hF0, mul_zero]
        · rw [ih j (by omega), zero_mul]
  let Etrunc : PowerSeries ℚ :=
    ∑ k ∈ Finset.range (N + 1),
      PowerSeries.C ((p : ℚ) ^ k / (Nat.factorial k : ℚ)) * F ^ k
  have hE0 : coeff 0 Etrunc = 1 := by
    simp only [Etrunc, map_sum, coeff_C_mul]
    rw [Finset.sum_range_succ']
    have htail :
        ∑ k ∈ Finset.range N,
          ((p : ℚ) ^ (k + 1) / (Nat.factorial (k + 1) : ℚ)) * coeff 0 (F ^ (k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hFpow_zero (k + 1) 0 (by omega), mul_zero]
    rw [htail, zero_add]
    simp
  have hE_ode : ∀ n, 1 ≤ n → n ≤ N →
      coeff n (PowerSeries.X * derivative ℚ Etrunc) =
      coeff n (Etrunc * (PowerSeries.X * derivative ℚ (PowerSeries.C (p : ℚ) * F))) := by
    have hderiv_E :
        derivative ℚ Etrunc =
          PowerSeries.C (p : ℚ) *
            (∑ k ∈ Finset.range N, PowerSeries.C ((p : ℚ) ^ k / (Nat.factorial k : ℚ)) * F ^ k) *
            derivative ℚ F := by
      simp only [Etrunc, map_sum]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_mul,
        Derivation.map_one_eq_zero, add_zero, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Derivation.leibniz, derivative_C, smul_eq_mul, smul_eq_mul,
          mul_zero, add_zero, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
      simp only [Nat.add_sub_cancel]
      have hc : PowerSeries.C ((p : ℚ) ^ (k + 1) / (Nat.factorial (k + 1) : ℚ)) *
          ((k + 1 : ℕ) : PowerSeries ℚ) =
          PowerSeries.C (p : ℚ) * PowerSeries.C ((p : ℚ) ^ k / (Nat.factorial k : ℚ)) := by
        rw [show ((k + 1 : ℕ) : PowerSeries ℚ) = PowerSeries.C ((k + 1 : ℕ) : ℚ) by rw [map_natCast],
            ← map_mul, ← map_mul]
        congr 1
        rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
        have hpos : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp [hpos]
      calc
        PowerSeries.C ((p : ℚ) ^ (k + 1) / (Nat.factorial (k + 1) : ℚ)) *
            (((k + 1 : ℕ) : PowerSeries ℚ) * (F ^ k * derivative ℚ F))
          = (PowerSeries.C ((p : ℚ) ^ (k + 1) / (Nat.factorial (k + 1) : ℚ)) *
              ((k + 1 : ℕ) : PowerSeries ℚ)) * (F ^ k * derivative ℚ F) := by ring
        _ = PowerSeries.C (p : ℚ) * PowerSeries.C ((p : ℚ) ^ k / (Nat.factorial k : ℚ)) *
              (F ^ k * derivative ℚ F) := by rw [hc]
        _ = PowerSeries.C (p : ℚ) * (PowerSeries.C ((p : ℚ) ^ k / (Nat.factorial k : ℚ)) * F ^ k) *
              derivative ℚ F := by ring
    have hE_split : Etrunc =
        (∑ k ∈ Finset.range N, PowerSeries.C ((p : ℚ) ^ k / (Nat.factorial k : ℚ)) * F ^ k) +
        PowerSeries.C ((p : ℚ) ^ N / (Nat.factorial N : ℚ)) * F ^ N :=
      Finset.sum_range_succ _ N
    have hderiv_C : derivative ℚ (PowerSeries.C (p : ℚ) * F) =
        PowerSeries.C (p : ℚ) * derivative ℚ F := by
      rw [Derivation.leibniz, derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    intro n hn1 hnN
    rw [hderiv_E, hderiv_C]
    have hdiff :
        Etrunc * (PowerSeries.X * (PowerSeries.C (p : ℚ) * derivative ℚ F)) -
        PowerSeries.X * (PowerSeries.C (p : ℚ) *
          (∑ k ∈ Finset.range N, PowerSeries.C ((p : ℚ) ^ k / (Nat.factorial k : ℚ)) * F ^ k) *
          derivative ℚ F) =
        PowerSeries.C ((p : ℚ) ^ (N + 1) / (Nat.factorial N : ℚ)) *
          (F ^ N * (PowerSeries.X * derivative ℚ F)) := by
      rw [hE_split]
      have hcp : PowerSeries.C ((p : ℚ) ^ N / (Nat.factorial N : ℚ)) * PowerSeries.C (p : ℚ) =
          PowerSeries.C ((p : ℚ) ^ (N + 1) / (Nat.factorial N : ℚ)) := by
        rw [← map_mul]; congr 1; rw [pow_succ]; ring
      linear_combination (F ^ N * PowerSeries.X * derivative ℚ F) * hcp
    have hzero : coeff n
        (PowerSeries.C ((p : ℚ) ^ (N + 1) / (Nat.factorial N : ℚ)) *
          (F ^ N * (PowerSeries.X * derivative ℚ F))) = 0 := by
      rw [coeff_C_mul, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i (F ^ N) * coeff j (PowerSeries.X * derivative ℚ F))]
      have hsum0 :
          ∑ k ∈ Finset.range (n + 1),
            coeff k (F ^ N) * coeff (n - k) (PowerSeries.X * derivative ℚ F) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkl : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hkn : k = n
        · subst hkn; rw [Nat.sub_self, coeff_zero_X_mul, mul_zero]
        · rw [hFpow_zero N k (by omega), zero_mul]
      rw [hsum0, mul_zero]
    have hsub := congr_arg (coeff n) hdiff
    rw [map_sub, hzero] at hsub
    linarith
  have hE_eq := eq_expSeries_upTo hE0 hE_ode
  intro n hn1 hnN
  rw [← hE_eq n hnN]
  simp only [Etrunc, map_sum, coeff_C_mul]
  rw [Finset.sum_range_succ', add_div, Finset.sum_div]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    coeff_one, show n ≠ 0 by omega, ↓reduceIte, zero_div, add_zero]
  refine isPInt_sum hp _ _ fun k _ => ?_
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hrew : ((p : ℚ) ^ (k + 1) / (Nat.factorial (k + 1) : ℚ)) * coeff n (F ^ (k + 1)) / (p : ℚ) =
      ((p : ℚ) ^ k / (Nat.factorial (k + 1) : ℚ)) * coeff n (F ^ (k + 1)) := by
    rw [pow_succ]; field_simp [hp0]
  rw [hrew]
  exact isPInt_mul hp (by simpa using isPInt_pow_div_factorial hp (show 1 ≤ k + 1 by omega))
    (hFpow_pInt (k + 1) n hnN)

/-- Freshman's dream for `p`-integral power series: if `H` has `p`-integral coefficients `≤ n`,
then `([X^n] H^p - (if p ∣ n then ([X^(n/p)] H)^p else 0)) / p` is `p`-integral! -/
private lemma freshman_dream_series {p n : ℕ} (hp : p.Prime) {H : PowerSeries ℚ}
    (hHp : ∀ j ≤ n, isPInt p (coeff j H)) :
    isPInt p ((coeff n (H ^ p) -
      if p ∣ n then (coeff (n / p) H) ^ p else 0) / (p : ℚ)) := by
  have hden_nd : ∀ j ∈ Finset.range (n + 1), ¬ p ∣ (coeff j H).den := fun j hj =>
    not_dvd_den_of_isPInt hp (hHp j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  set D : ℕ := ∏ j ∈ Finset.range (n + 1), (coeff j H).den
  have hD_nd : ¬ p ∣ D := by
    intro h
    obtain ⟨j, hj, hjd⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp h
    exact hden_nd j hj hjd
  have hD0 : (D : ℚ) ≠ 0 := by
    exact_mod_cast (show D ≠ 0 by intro h; rw [h] at hD_nd; exact hD_nd (dvd_zero p))
  -- Build the integer polynomial `Pz ∈ ℤ[X]` agreeing with `D * H` through degree `n`!
  have hDH_int : ∀ j, ∃ z : ℤ, (if j ≤ n then (D : ℚ) * coeff j H else 0) = (z : ℚ) := by
    intro j
    by_cases hjn : j ≤ n
    · simp only [hjn, ↓reduceIte]
      have hmem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hdiv : (coeff j H).den ∣ D := Finset.dvd_prod_of_mem _ hmem
      obtain ⟨c, hc⟩ := hdiv
      set x := coeff j H
      have hq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      have hqd0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
      refine ⟨x.num * (c : ℤ), ?_⟩
      calc (D : ℚ) * x
        _ = (x.den : ℚ) * (c : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) := by
              rw [hc, Nat.cast_mul]; congr 1
        _ = ((x.num * (c : ℤ) : ℤ) : ℚ) := by
              push_cast; field_simp [hqd0]
    · exact ⟨0, by simp [hjn]⟩
  choose z hz using hDH_int
  let Pz : Polynomial ℤ := ∑ j ∈ Finset.range (n + 1), Polynomial.C (z j) * Polynomial.X ^ j
  have hPz_coeff : ∀ j ≤ n, (Pz.coeff j : ℚ) = (D : ℚ) * coeff j H := by
    intro j hj
    simp only [Pz, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one]; have := hz j; simpa [hj] using this.symm
    · intro b _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hPz_pow : ((Pz ^ p).coeff n : ℚ) = (D : ℚ) ^ p * coeff n (H ^ p) := by
    have hagree : ∀ (t r : ℕ), r ≤ n →
        coeff r ((Polynomial.toPowerSeries (Pz.map (Int.castRingHom ℚ))) ^ t) =
        coeff r ((PowerSeries.C (D : ℚ) * H) ^ t) := by
      intro t
      induction t with
      | zero => intro r _; rfl
      | succ t iht =>
          intro r hr
          rw [pow_succ, pow_succ, coeff_mul, coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun a b => coeff a ((Polynomial.toPowerSeries (Pz.map (Int.castRingHom ℚ))) ^ t) *
                  coeff b (Polynomial.toPowerSeries (Pz.map (Int.castRingHom ℚ)))),
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun a b => coeff a ((PowerSeries.C (D : ℚ) * H) ^ t) *
                  coeff b (PowerSeries.C (D : ℚ) * H))]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hal : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          rw [iht a (by omega), Polynomial.coeff_coe, Polynomial.coeff_map, Int.coe_castRingHom,
              coeff_C_mul]
          dsimp only
          rw [hPz_coeff (r - a) (by omega)]
    have h := hagree p n (le_refl n)
    rw [← Polynomial.coe_pow, ← Polynomial.map_pow, Polynomial.coeff_coe, Polynomial.coeff_map,
        Int.coe_castRingHom, mul_pow, ← map_pow, coeff_C_mul] at h
    exact h
  -- Reduce `Pz ^ p` modulo `p` in `(ZMod p)[X]` using `Finset.sum_pow_char`!
  have : Fact p.Prime := ⟨hp⟩
  have hmod : (p : ℤ) ∣ ((Pz ^ p).coeff n - if p ∣ n then (z (n / p)) ^ p else 0) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hpoly_mod : (Pz.map (Int.castRingHom (ZMod p))) ^ p =
        ∑ j ∈ Finset.range (n + 1), Polynomial.C ((z j : ZMod p) ^ p) * Polynomial.X ^ (p * j) := by
      have h1 : Pz.map (Int.castRingHom (ZMod p)) =
          ∑ j ∈ Finset.range (n + 1), Polynomial.C (z j : ZMod p) * Polynomial.X ^ j := by
        simp [Pz, Polynomial.map_sum]
      rw [h1, ← frobenius_def, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [frobenius_def, mul_pow, ← map_pow, ← pow_mul, mul_comm j p]
    have hc := congr_arg (fun Q : Polynomial (ZMod p) => Q.coeff n) hpoly_mod
    rw [← Polynomial.map_pow, Polynomial.coeff_map, Int.coe_castRingHom] at hc
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
    rw [Int.cast_sub, hc]
    by_cases hdiv : p ∣ n
    · simp only [hdiv, ↓reduceIte, Int.cast_pow]
      obtain ⟨m, rfl⟩ := hdiv
      have hm_le : m ≤ p * m := Nat.le_mul_of_pos_left m hp.pos
      rw [Finset.sum_eq_single m]
      · simp [Nat.mul_div_cancel_left _ hp.pos]
      · intro b _ hne
        have : p * m ≠ p * b := fun h => hne (Nat.eq_of_mul_eq_mul_left hp.pos h).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · simp only [hdiv, ↓reduceIte, Int.cast_zero, sub_zero]
      refine Finset.sum_eq_zero fun b _ => ?_
      have : n ≠ p * b := fun h => hdiv ⟨b, h⟩
      simp [this]
  obtain ⟨t, ht⟩ := hmod
  have hDp_nd : ¬ p ∣ D ^ p := fun h => hD_nd (hp.dvd_of_dvd_pow h)
  refine ⟨t, D ^ p, hDp_nd, ?_⟩
  have ht_q : ((Pz ^ p).coeff n : ℚ) - (if p ∣ n then ((z (n / p) : ℚ) ^ p) else 0) =
      (p : ℚ) * (t : ℚ) := by
    have : ((Pz ^ p).coeff n - if p ∣ n then (z (n / p)) ^ p else 0 : ℤ) = (p : ℤ) * t := ht
    have hq : (((Pz ^ p).coeff n - if p ∣ n then (z (n / p)) ^ p else 0 : ℤ) : ℚ) = (p : ℚ) * (t : ℚ) := by
      exact_mod_cast this
    rw [← hq]
    split_ifs <;> push_cast <;> ring
  rw [hPz_pow] at ht_q
  have hrhs : (if p ∣ n then (z (n / p) : ℚ) ^ p else 0) =
      (D : ℚ) ^ p * (if p ∣ n then (coeff (n / p) H) ^ p else 0) := by
    split_ifs
    · have hle : n / p ≤ n := Nat.div_le_self n p
      have hzn := hz (n / p)
      simp only [hle, ↓reduceIte] at hzn
      rw [← mul_pow, hzn]
    · ring
  rw [hrhs] at ht_q
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hDp0 : (D : ℚ) ^ p ≠ 0 := pow_ne_zero p hD0
  push_cast
  field_simp [hp0, hDp0]
  linarith

/-- Fermat's Little Theorem for `p`-integral rationals: `(x^p - x) / p` is `p`-integral! -/
private lemma fermat_pInt {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : isPInt p x) :
    isPInt p ((x ^ p - x) / (p : ℚ)) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by intro h; subst h; exact hb (dvd_zero p))
  have : Fact p.Prime := ⟨hp⟩
  have hmod : (p : ℤ) ∣ (a ^ p - a * (b : ℤ) ^ (p - 1)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card]
    have hb_ne : (b : ZMod p) ≠ 0 := by
      intro h; exact hb ((ZMod.natCast_eq_zero_iff b p).mp h)
    rw [ZMod.pow_card_sub_one_eq_one hb_ne, mul_one, sub_self]
  obtain ⟨t, ht⟩ := hmod
  have hbp_nd : ¬ p ∣ b ^ p := fun h => hb (hp.dvd_of_dvd_pow h)
  refine ⟨t, b ^ p, hbp_nd, ?_⟩
  have ht_q : (a : ℚ) ^ p - (a : ℚ) * (b : ℚ) ^ (p - 1) = (p : ℚ) * (t : ℚ) := by exact_mod_cast ht
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hbp0 : (b : ℚ) ^ p ≠ 0 := pow_ne_zero p hb0
  have hbp_split : (b : ℚ) ^ p = (b : ℚ) * (b : ℚ) ^ (p - 1) := by
    rw [← pow_succ']; congr 1; have := hp.two_le; omega
  push_cast
  rw [div_pow]
  field_simp [hp0, hb0, hbp0]
  linear_combination (b : ℚ) * ht_q - (a : ℚ) * hbp_split

/-- **Dwork's Lemma (truncated)**: if `G(0) = 0` and `(G(X^p) - p * G(X)) / p` has `p`-integral
coefficients through degree `N`, then `expSeries G` has `p`-integral coefficients through degree `N`! -/
private lemma dwork_lemma {p N : ℕ} (hp : p.Prime) {G : PowerSeries ℚ}
    (hG0 : coeff 0 G = 0)
    (hG : ∀ m, 1 ≤ m → m ≤ N →
      isPInt p (coeff m (substPow p G - PowerSeries.C (p : ℚ) * G) / (p : ℚ))) :
    ∀ n ≤ N, isPInt p (coeff n (expSeries G)) := by
  set H := expSeries G
  let F : PowerSeries ℚ := PowerSeries.mk fun m =>
    if m = 0 then 0 else coeff m (substPow p G - PowerSeries.C (p : ℚ) * G) / (p : ℚ)
  have hF0 : coeff 0 F = 0 := by simp [F]
  have hFp : ∀ m ≤ N, isPInt p (coeff m F) := by
    intro m hm
    rw [coeff_mk]
    split_ifs with h0
    · exact isPInt_zero hp
    · exact hG m (by omega) hm
  have hCF_eq : PowerSeries.C (p : ℚ) * F = substPow p G - PowerSeries.C (p : ℚ) * G := by
    apply PowerSeries.ext; intro m
    rw [coeff_C_mul, coeff_mk]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte, mul_zero, map_sub, coeff_substPow, dvd_zero, Nat.zero_div,
        coeff_C_mul, hG0, sub_zero]
    · simp only [hm0, ↓reduceIte]
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp [hp0]
  set E := expSeries (PowerSeries.C (p : ℚ) * F)
  have hE0 : coeff 0 E = 1 := coeff_zero_expSeries _
  have hEp : ∀ m, 1 ≤ m → m ≤ N → isPInt p (coeff m E / (p : ℚ)) :=
    exp_p_mul_div_p_isPInt hp hF0 hFp
  have hH_rel : substPow p H = H ^ p * E := by
    rw [← expSeries_substPow hp.pos G, ← expSeries_nsmul G p, ← expSeries_add]
    congr 1
    rw [hCF_eq]; ring
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
        rw [coeff_zero_expSeries]; exact isPInt_int hp 1
    | succ n' =>
        set n := n' + 1
        let Htrunc : PowerSeries ℚ := PowerSeries.mk fun j => if j < n then coeff j H else 0
        have hHt_pInt : ∀ j, isPInt p (coeff j Htrunc) := by
          intro j; rw [coeff_mk]
          split_ifs with hj
          · exact ih j hj (by omega)
          · exact isPInt_zero hp
        have hHt_pow_pInt : ∀ (k j : ℕ), isPInt p (coeff j (Htrunc ^ k)) := by
          intro k
          induction k with
          | zero =>
              intro j; rw [pow_zero, coeff_one]
              split_ifs
              · exact isPInt_int hp 1
              · exact isPInt_zero hp
          | succ k ihk =>
              intro j
              rw [pow_succ, coeff_mul,
                  Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                    (fun i r => coeff i (Htrunc ^ k) * coeff r Htrunc)]
              exact isPInt_sum hp _ _ fun i _ => isPInt_mul hp (ihk i) (hHt_pInt (j - i))
        have hHt0 : coeff 0 Htrunc = 1 := by
          rw [coeff_mk, if_pos (by omega : 0 < n), coeff_zero_expSeries]
        let R : PowerSeries ℚ := H - Htrunc
        have hR_lt : ∀ j < n, coeff j R = 0 := by
          intro j hj
          rw [map_sub, coeff_mk, if_pos hj, sub_self]
        have hR_n : coeff n R = coeff n H := by
          rw [map_sub, coeff_mk, if_neg (by omega), sub_zero]
        have hR_pow_zero : ∀ (k j : ℕ), 2 ≤ k → j ≤ n → coeff j (R ^ k) = 0 := by
          intro k j hk hj
          obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
          rw [pow_add, sq, coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i r => coeff i (R * R) * coeff r (R ^ k'))]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hil : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hRR : coeff i (R * R) = 0 := by
            rw [coeff_mul,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b => coeff a R * coeff b R)]
            refine Finset.sum_eq_zero fun a ha => ?_
            have hal : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            by_cases han : a < n
            · rw [hR_lt a han, zero_mul]
            · rw [hR_lt (i - a) (by omega), mul_zero]
          rw [hRR, zero_mul]
        -- Expand `H ^ p = (R + Htrunc) ^ p` and read off coefficients `≤ n`!
        have hHp_eq : H ^ p = ∑ k ∈ Finset.range (p + 1),
            PowerSeries.C ((Nat.choose p k : ℕ) : ℚ) * (R ^ k * Htrunc ^ (p - k)) := by
          have hHR : H = R + Htrunc := by simp [R]
          rw [hHR, add_pow]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show ((Nat.choose p k : ℕ) : PowerSeries ℚ) = PowerSeries.C ((Nat.choose p k : ℕ) : ℚ) by
            rw [map_natCast]]
          ring
        have hHp_lt : ∀ j < n, coeff j (H ^ p) = coeff j (Htrunc ^ p) := by
          intro j hj
          rw [hHp_eq, map_sum, Finset.sum_range_succ']
          have htail :
              ∑ k ∈ Finset.range p,
                coeff j (PowerSeries.C ((Nat.choose p (k + 1) : ℕ) : ℚ) *
                  (R ^ (k + 1) * Htrunc ^ (p - (k + 1)))) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [coeff_C_mul, coeff_mul,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b => coeff a (R ^ (k + 1)) * coeff b (Htrunc ^ (p - (k + 1))))]
            have hsum0 :
                ∑ a ∈ Finset.range (j + 1),
                  coeff a (R ^ (k + 1)) * coeff (j - a) (Htrunc ^ (p - (k + 1))) = 0 := by
              refine Finset.sum_eq_zero fun a ha => ?_
              have hal : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
              have hRa : coeff a (R ^ (k + 1)) = 0 := by
                rw [pow_succ', coeff_mul,
                    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                      (fun u v => coeff u R * coeff v (R ^ k))]
                refine Finset.sum_eq_zero fun u hu => ?_
                have hul : u ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
                rw [hR_lt u (by omega), zero_mul]
              rw [hRa, zero_mul]
            rw [hsum0, mul_zero]
          rw [htail, zero_add]
          simp
        have hHp_n : coeff n (H ^ p) =
            coeff n (Htrunc ^ p) + (p : ℚ) * coeff n H := by
          rw [hHp_eq, map_sum, Finset.sum_range_succ']
          obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
          rw [hp', Finset.sum_range_succ']
          have htail :
              ∑ k ∈ Finset.range p',
                coeff n (PowerSeries.C ((Nat.choose (p' + 1) (k + 1 + 1) : ℕ) : ℚ) *
                  (R ^ (k + 1 + 1) * Htrunc ^ (p' + 1 - (k + 1 + 1)))) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [coeff_C_mul, coeff_mul,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b => coeff a (R ^ (k + 1 + 1)) *
                    coeff b (Htrunc ^ (p' + 1 - (k + 1 + 1))))]
            have hsum0 :
                ∑ a ∈ Finset.range (n + 1),
                  coeff a (R ^ (k + 1 + 1)) *
                    coeff (n - a) (Htrunc ^ (p' + 1 - (k + 1 + 1))) = 0 := by
              refine Finset.sum_eq_zero fun a ha => ?_
              have hal : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
              rw [hR_pow_zero (k + 1 + 1) a (by omega) hal, zero_mul]
            rw [hsum0, mul_zero]
          rw [htail, zero_add, ← hp']
          have hterm1 : coeff n (PowerSeries.C ((Nat.choose p 1 : ℕ) : ℚ) *
              (R ^ 1 * Htrunc ^ (p - 1))) = (p : ℚ) * coeff n H := by
            rw [Nat.choose_one_right, pow_one, coeff_C_mul, coeff_mul,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b => coeff a R * coeff b (Htrunc ^ (p - 1))),
                Finset.sum_range_succ]
            have h0 : ∑ a ∈ Finset.range n, coeff a R * coeff (n - a) (Htrunc ^ (p - 1)) = 0 := by
              refine Finset.sum_eq_zero fun a ha => ?_
              rw [hR_lt a (Finset.mem_range.mp ha), zero_mul]
            rw [h0, zero_add, hR_n, Nat.sub_self, coeff_zero_eq_constantCoeff, map_pow,
                ← coeff_zero_eq_constantCoeff, hHt0, one_pow, mul_one]
          rw [hterm1]
          simp [add_comm]
        -- Extract `[X^n]` from `substPow p H = H ^ p * E`!
        have hrel_n := congr_arg (coeff n) hH_rel
        rw [coeff_substPow, coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => coeff i (H ^ p) * coeff j E),
            Finset.sum_range_succ, Nat.sub_self, hE0, mul_one, hHp_n] at hrel_n
        have hsum_tail :
            ∑ k ∈ Finset.range n, coeff k (H ^ p) * coeff (n - k) E =
            ∑ k ∈ Finset.range n, coeff k (Htrunc ^ p) * coeff (n - k) E := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hHp_lt k (Finset.mem_range.mp hk)]
        rw [hsum_tail] at hrel_n
        have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hHn_eq : coeff n H =
            ((if p ∣ n then coeff (n / p) H else 0) - coeff n (Htrunc ^ p)) / (p : ℚ) -
            ∑ k ∈ Finset.range n, coeff k (Htrunc ^ p) * (coeff (n - k) E / (p : ℚ)) := by
          have hdiv_sum :
              ∑ k ∈ Finset.range n, coeff k (Htrunc ^ p) * (coeff (n - k) E / (p : ℚ)) =
              (∑ k ∈ Finset.range n, coeff k (Htrunc ^ p) * coeff (n - k) E) / (p : ℚ) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hdiv_sum]
          field_simp [hp0]
          linarith
        rw [hHn_eq]
        refine isPInt_sub hp ?_ ?_
        · -- First term: combine `freshman_dream_series` and `fermat_pInt`!
          have hfr := freshman_dream_series (n := n) hp (fun j _ => hHt_pInt j)
          have hHt_div : (if p ∣ n then (coeff (n / p) Htrunc) ^ p else 0) =
              if p ∣ n then (coeff (n / p) H) ^ p else 0 := by
            split_ifs with hdiv
            · have hlt : n / p < n := Nat.div_lt_self (by omega) hp.one_lt
              rw [coeff_mk, if_pos hlt]
            · rfl
          rw [hHt_div] at hfr
          by_cases hdiv : p ∣ n
          · simp only [hdiv, ↓reduceIte] at hfr ⊢
            have hlt : n / p < n := Nat.div_lt_self (by omega) hp.one_lt
            have hfer := fermat_pInt hp (ih (n / p) hlt (by omega))
            have hrew : (coeff (n / p) H - coeff n (Htrunc ^ p)) / (p : ℚ) =
                -((coeff (n / p) H ^ p - coeff (n / p) H) / (p : ℚ)) -
                ((coeff n (Htrunc ^ p) - coeff (n / p) H ^ p) / (p : ℚ)) := by
              ring
            rw [hrew]
            exact isPInt_sub hp (isPInt_neg hfer) hfr
          · simp only [hdiv, ↓reduceIte, sub_zero] at hfr ⊢
            have hrew : (0 - coeff n (Htrunc ^ p)) / (p : ℚ) =
                -(coeff n (Htrunc ^ p) / (p : ℚ)) := by ring
            rw [hrew]
            exact isPInt_neg hfr
        · -- Second term: `∑_{k < n} coeff k (Htrunc ^ p) * (coeff (n - k) E / p)`
          refine isPInt_sum hp _ _ fun k hk => ?_
          have hkl : k < n := Finset.mem_range.mp hk
          exact isPInt_mul hp (hHt_pow_pInt p k) (hEp (n - k) (by omega) (by omega))

/-! ### Part 5: Binomial lifting in `PowerSeries ℤ` & Dwork criterion for `∑ f_n(X)^n X^n / n` -/

/-! ### Part 6: Shared Binomial & Multichoose p-adic Dwork Lemmas -/

private lemma pow_prime_pow_sub_dvd {R : Type*} [CommRing R] {p : ℕ}
    {a b : R} (h : (p : R) ∣ (a - b)) :
    ∀ r : ℕ, ((p ^ (r + 1) : ℕ) : R) ∣ (a ^ (p ^ r) - b ^ (p ^ r)) := by
  intro r
  induction r with
  | zero => simpa using h
  | succ r ih =>
      have hp1 : (p : R) ∣ (a ^ (p ^ r) - b ^ (p ^ r)) := by
        obtain ⟨c, hc⟩ := ih
        refine ⟨((p ^ r : ℕ) : R) * c, ?_⟩
        rw [hc, pow_succ', Nat.cast_mul, mul_assoc]
      have hfac : a ^ (p ^ (r + 1)) - b ^ (p ^ (r + 1)) =
          (a ^ (p ^ r) - b ^ (p ^ r)) *
            ∑ i ∈ Finset.range p, (a ^ (p ^ r)) ^ i * (b ^ (p ^ r)) ^ (p - 1 - i) := by
        rw [pow_succ, pow_mul, pow_mul]
        simpa [mul_comm] using (geom_sum₂_mul (a ^ (p ^ r)) (b ^ (p ^ r)) p).symm
      have hsum_dvd : (p : R) ∣
          ∑ i ∈ Finset.range p, (a ^ (p ^ r)) ^ i * (b ^ (p ^ r)) ^ (p - 1 - i) := by
        have hterm : ∀ i ∈ Finset.range p,
            (p : R) ∣ ((a ^ (p ^ r)) ^ i * (b ^ (p ^ r)) ^ (p - 1 - i) - (b ^ (p ^ r)) ^ (p - 1)) := by
          intro i hi
          have hip : i ≤ p - 1 := by have := Finset.mem_range.mp hi; omega
          have hpow : (b ^ (p ^ r)) ^ (p - 1) = (b ^ (p ^ r)) ^ i * (b ^ (p ^ r)) ^ (p - 1 - i) := by
            rw [← pow_add, Nat.add_sub_of_le hip]
          rw [hpow, ← sub_mul]
          exact dvd_mul_of_dvd_left (dvd_trans hp1 (sub_dvd_pow_sub_pow _ _ i)) _
        have hdiff : (p : R) ∣
            ∑ i ∈ Finset.range p, ((a ^ (p ^ r)) ^ i * (b ^ (p ^ r)) ^ (p - 1 - i) - (b ^ (p ^ r)) ^ (p - 1)) :=
          Finset.dvd_sum hterm
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hdiff
        obtain ⟨d, hd⟩ := hdiff
        refine ⟨(b ^ (p ^ r)) ^ (p - 1) + d, ?_⟩
        linear_combination hd
      rw [hfac, pow_succ, Nat.cast_mul]
      exact mul_dvd_mul ih hsum_dvd

private lemma choose_prime_pow_sub_dvd {p : ℕ} (hp : p.Prime) (r u v : ℕ) :
    ((p ^ (r + 1) : ℕ) : ℤ) ∣
      ((Nat.choose (p ^ (r + 1) * u) (p ^ (r + 1) * v) : ℤ) -
        (Nat.choose (p ^ r * u) (p ^ r * v) : ℤ)) := by
  have hbase : ((p : ℕ) : Polynomial ℤ) ∣
      ((1 + Polynomial.X : Polynomial ℤ) ^ p - (1 + Polynomial.X ^ p)) := by
    rw [add_comm (1 : Polynomial ℤ) Polynomial.X, add_pow, Finset.sum_range_succ]
    have hp_eq : p = (p - 1) + 1 := by have := hp.two_le; omega
    have hsplit : ∑ i ∈ Finset.range p,
        Polynomial.X ^ i * (1 : Polynomial ℤ) ^ (p - i) * ((Nat.choose p i : ℕ) : Polynomial ℤ) =
        1 + ∑ i ∈ Finset.range (p - 1),
          Polynomial.X ^ (i + 1) * ((Nat.choose p (i + 1) : ℕ) : Polynomial ℤ) := by
      conv_lhs => rw [hp_eq, Finset.sum_range_succ']
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
      rw [add_comm, ← hp_eq]
    rw [hsplit]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
    have hsub : 1 + (∑ i ∈ Finset.range (p - 1),
        Polynomial.X ^ (i + 1) * ((Nat.choose p (i + 1) : ℕ) : Polynomial ℤ)) + Polynomial.X ^ p -
        (1 + Polynomial.X ^ p) =
        ∑ i ∈ Finset.range (p - 1),
          Polynomial.X ^ (i + 1) * ((Nat.choose p (i + 1) : ℕ) : Polynomial ℤ) := by ring
    rw [hsub]
    refine Finset.dvd_sum fun i hi => ?_
    have hi1 : i + 1 ≠ 0 := by omega
    have hip : i + 1 < p := by have := Finset.mem_range.mp hi; have := hp.two_le; omega
    obtain ⟨c, hc⟩ := hp.dvd_choose_self hi1 hip
    refine ⟨Polynomial.X ^ (i + 1) * (c : Polynomial ℤ), ?_⟩
    rw [hc, Nat.cast_mul]; ring
  have hlift := pow_prime_pow_sub_dvd hbase r
  have hu : ((p ^ (r + 1) : ℕ) : Polynomial ℤ) ∣
      ((((1 + Polynomial.X : Polynomial ℤ) ^ p) ^ (p ^ r)) ^ u -
        ((1 + Polynomial.X ^ p : Polynomial ℤ) ^ (p ^ r)) ^ u) :=
    dvd_trans hlift (sub_dvd_pow_sub_pow _ _ u)
  obtain ⟨Q, hQ⟩ := hu
  have hQ' : (1 + Polynomial.X : Polynomial ℤ) ^ (p ^ (r + 1) * u) -
      (1 + Polynomial.X ^ p : Polynomial ℤ) ^ (p ^ r * u) =
      Polynomial.C ((p ^ (r + 1) : ℕ) : ℤ) * Q := by
    have h1 : (((1 + Polynomial.X : Polynomial ℤ) ^ p) ^ (p ^ r)) ^ u =
        (1 + Polynomial.X : Polynomial ℤ) ^ (p ^ (r + 1) * u) := by
      rw [← pow_mul, ← pow_mul, pow_succ', mul_assoc]
    have h2 : ((1 + Polynomial.X ^ p : Polynomial ℤ) ^ (p ^ r)) ^ u =
        (1 + Polynomial.X ^ p : Polynomial ℤ) ^ (p ^ r * u) := by
      rw [← pow_mul]
    rw [← h1, ← h2]
    simpa [Polynomial.C_eq_natCast] using hQ
  have hcoeff := congrArg (Polynomial.coeff · (p ^ (r + 1) * v)) hQ'
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hcoeff
  have hlhs : Polynomial.coeff ((1 + Polynomial.X : Polynomial ℤ) ^ (p ^ (r + 1) * u)) (p ^ (r + 1) * v) =
      (Nat.choose (p ^ (r + 1) * u) (p ^ (r + 1) * v) : ℤ) := by
    rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
    simp only [one_pow, one_mul, ← Polynomial.C_eq_natCast, mul_comm (Polynomial.X ^ _),
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · simp only [Finset.mem_range, not_lt] at hmem
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hrhs : Polynomial.coeff ((1 + Polynomial.X ^ p : Polynomial ℤ) ^ (p ^ r * u)) (p ^ (r + 1) * v) =
      (Nat.choose (p ^ r * u) (p ^ r * v) : ℤ) := by
    rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
    simp only [one_pow, one_mul, ← pow_mul, ← Polynomial.C_eq_natCast, mul_comm (Polynomial.X ^ _),
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    have hidx : ∀ x, (p ^ (r + 1) * v = p * x) ↔ (x = p ^ r * v) := by
      intro x; rw [pow_succ', mul_assoc]; constructor
      · intro h; exact (Nat.mul_left_cancel hp.pos h).symm
      · intro h; rw [h]
    simp_rw [hidx]
    rw [Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · simp only [Finset.mem_range, not_lt] at hmem
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  rw [hlhs, hrhs] at hcoeff
  exact ⟨Q.coeff (p ^ (r + 1) * v), hcoeff⟩

private lemma pow_succ_prime_sub_dvd {p : ℕ} (hp : p.Prime) {r j a b : ℕ}
    (hj : p ^ r ∣ j) (hab : ((p ^ (r + 1) : ℕ) : ℤ) ∣ ((a : ℤ) - (b : ℤ))) :
    ((p ^ (r + 1) : ℕ) : ℤ) ∣ ((a : ℤ) ^ (p * j + 1) - (b : ℤ) ^ (j + 1)) := by
  have h1 : ((p ^ (r + 1) : ℕ) : ℤ) ∣ ((a : ℤ) ^ (p * j + 1) - (b : ℤ) ^ (p * j + 1)) :=
    dvd_trans hab (sub_dvd_pow_sub_pow (a : ℤ) (b : ℤ) (p * j + 1))
  have h2 : ((p ^ (r + 1) : ℕ) : ℤ) ∣ ((b : ℤ) ^ (p * j + 1) - (b : ℤ) ^ (j + 1)) := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · by_cases hpb : p ∣ b
      · have hjge : p ^ r ≤ j := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hj
        have hpr : r + 1 ≤ p ^ r + 1 := by
          have h2r : r < 2 ^ r := Nat.lt_two_pow_self
          have h2p : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp.two_le r
          omega
        have hle1 : r + 1 ≤ j + 1 := by omega
        have hle2 : r + 1 ≤ p * j + 1 := by have := hp.two_le; nlinarith
        have hd1 : p ^ (r + 1) ∣ b ^ (j + 1) :=
          dvd_trans (Nat.pow_dvd_pow p hle1) (pow_dvd_pow_of_dvd hpb (j + 1))
        have hd2 : p ^ (r + 1) ∣ b ^ (p * j + 1) :=
          dvd_trans (Nat.pow_dvd_pow p hle2) (pow_dvd_pow_of_dvd hpb (p * j + 1))
        exact dvd_sub (by exact_mod_cast hd2) (by exact_mod_cast hd1)
      · have hcop : Nat.Coprime b (p ^ (r + 1)) :=
          (hp.coprime_iff_not_dvd.mpr hpb).symm.pow_right (r + 1)
        have heul : b ^ (p ^ r * (p - 1)) ≡ 1 [MOD p ^ (r + 1)] := by
          have htot : Nat.totient (p ^ (r + 1)) = p ^ r * (p - 1) := by
            simpa using Nat.totient_prime_pow hp (Nat.succ_pos r)
          rw [← htot]
          exact Nat.ModEq.pow_totient hcop
        obtain ⟨v, hv⟩ := hj
        have hexp : p * j + 1 = (j + 1) + (p ^ r * (p - 1)) * v := by
          have := hp.two_le
          zify [hp.one_le]
          rw [hv]; push_cast; ring
        have hmod : b ^ (p * j + 1) ≡ b ^ (j + 1) [MOD p ^ (r + 1)] := by
          have hstep : b ^ (p * j + 1) = b ^ (j + 1) * (b ^ (p ^ r * (p - 1))) ^ v := by
            rw [hexp, pow_add, pow_mul]
          rw [hstep]
          simpa using (heul.pow v).mul_left (b ^ (j + 1))
        exact Int.ModEq.dvd (by exact_mod_cast hmod.symm)
  have hsum := dvd_add h1 h2
  rwa [sub_add_sub_cancel] at hsum

private lemma choose_nondiv_pow_dvd {p : ℕ} (hp : p.Prime) {r n k : ℕ}
    (hn : p ^ r ∣ n) (hk0 : k ≠ 0) (hk : ¬ p ^ r ∣ k) :
    p ^ (r + 1) ∣ (Nat.choose n k) ^ (k + 1) := by
  by_cases hch0 : Nat.choose n k = 0
  · rw [hch0, zero_pow (by omega)]; exact dvd_zero _
  · have hn0 : n ≠ 0 := by
      intro h; subst h; rw [Nat.choose_eq_zero_of_lt (by omega : 0 < k)] at hch0
      exact hch0 rfl
    set s := k.factorization p
    have hsr : s < r := by
      by_contra hge
      push Not at hge
      exact hk (dvd_trans (Nat.pow_dvd_pow p hge) (Nat.ordProj_dvd k p))
    have hmul : k * Nat.choose n k = n * Nat.choose (n - 1) (k - 1) := by
      have h1 := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      have hn1 : n - 1 + 1 = n := by omega
      have hk1 : k - 1 + 1 = k := by omega
      rw [hn1, hk1] at h1
      linarith
    have hch_pos : Nat.choose (n - 1) (k - 1) ≠ 0 := by
      intro h; rw [h, mul_zero] at hmul; exact mul_ne_zero hk0 hch0 hmul
    have hfac := congrArg (fun x => x.factorization p) hmul
    rw [Nat.factorization_mul hk0 hch0, Nat.factorization_mul hn0 hch_pos,
        Finsupp.add_apply, Finsupp.add_apply] at hfac
    have hnr : r ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hn
    have hch_val : r - s ≤ (Nat.choose n k).factorization p := by omega
    have hch_dvd : p ^ (r - s) ∣ Nat.choose n k :=
      (hp.pow_dvd_iff_le_factorization hch0).mpr hch_val
    have hpow_dvd : p ^ ((r - s) * (k + 1)) ∣ (Nat.choose n k) ^ (k + 1) := by
      rw [pow_mul]; exact pow_dvd_pow_of_dvd hch_dvd (k + 1)
    have hk_ge : p ^ s ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.ordProj_dvd k p)
    have hs_lt : s < p ^ s := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le s)
    have hineq : r + 1 ≤ (r - s) * (k + 1) := by
      have hd1 : 1 ≤ r - s := by omega
      have hk2 : s + 2 ≤ k + 1 := by omega
      have hrs : s + (r - s) = r := Nat.add_sub_of_le (le_of_lt hsr)
      nlinarith
    exact dvd_trans (Nat.pow_dvd_pow p hineq) hpow_dvd

private lemma isPInt_of_prime_pow_dvd {p r : ℕ} (hp : p.Prime) {n : ℕ} {z : ℤ}
    (hn : n ≠ 0) (hnr : n.factorization p = r) (hdvd : ((p ^ (r + 1) : ℕ) : ℤ) ∣ z) :
    isPInt p ((z : ℚ) / (n : ℚ) / (p : ℚ)) := by
  obtain ⟨c, hc⟩ := hdvd
  have hpr_dvd : p ^ r ∣ n := by rw [← hnr]; exact Nat.ordProj_dvd n p
  obtain ⟨u, hu⟩ := hpr_dvd
  have hu0 : u ≠ 0 := by intro h; subst h; simp at hu; exact hn hu
  have hpu : ¬ p ∣ u := by
    intro hpu
    have h1 : p ^ (r + 1) ∣ n := by
      obtain ⟨w, hw⟩ := hpu
      exact ⟨w, by rw [hu, hw, pow_succ]; ring⟩
    have h2 : r + 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp h1
    omega
  have heq : (z : ℚ) / (n : ℚ) / (p : ℚ) = (c : ℚ) / (u : ℚ) := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hpr0 : ((p ^ r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero r hp.ne_zero)
    have hu0' : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
    rw [hc, hu]
    push_cast [pow_succ]
    field_simp
  rw [heq]
  exact ⟨c, u, hpu, by simp⟩

/-! ### Part 7: Application to OEIS A181080 -/

private lemma coeff_logSeriesTrunc_eq (N m : ℕ) (hmN : m ≤ N) :
    coeff m (logSeriesTrunc N) =
      ∑ n ∈ Finset.Icc 1 m,
        if m ≤ 2 * n then (((Nat.choose n (2 * n - m) : ℕ) : ℚ) ^ (2 * n - m + 1)) / (n : ℚ) else 0 := by
  simp only [logSeriesTrunc, map_sum, coeff_C_mul]
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      (1 : ℚ) / (n : ℚ) *
        coeff m
          ((∑ k ∈ Finset.range (n + 1),
              PowerSeries.C (((Nat.choose n k : ℕ) : ℚ) ^ (n - k + 1)) * PowerSeries.X ^ k) *
            PowerSeries.X ^ n) =
      if n ≤ m ∧ m ≤ 2 * n then (((Nat.choose n (2 * n - m) : ℕ) : ℚ) ^ (2 * n - m + 1)) / (n : ℚ) else 0 := by
    intro n _
    rw [mul_comm (∑ k ∈ Finset.range (n + 1), _), coeff_X_pow_mul']
    by_cases hnm : n ≤ m
    · rw [if_pos hnm, map_sum]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      by_cases h2 : m ≤ 2 * n
      · rw [if_pos (Finset.mem_range.mpr (by omega)), if_pos ⟨hnm, h2⟩]
        have hsub : n - (m - n) = 2 * n - m := by omega
        rw [← Nat.choose_symm (by omega : m - n ≤ n), hsub]; ring
      · rw [if_neg (by simp only [Finset.mem_range]; omega), if_neg (by omega), mul_zero]
    · rw [if_neg hnm, if_neg (by omega), mul_zero]
  rw [Finset.sum_congr rfl hterm]
  have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hmN
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hnm : n ≤ m := (Finset.mem_Icc.mp hn).2
    simp [hnm]
  · intro n hn hnot
    simp only [Finset.mem_Icc] at hn hnot
    rw [if_neg (by omega)]

private lemma coeff_logSeriesTrunc_congr (N₁ N₂ m : ℕ) (h1 : m ≤ N₁) (h2 : m ≤ N₂) :
    coeff m (logSeriesTrunc N₁) = coeff m (logSeriesTrunc N₂) := by
  rw [coeff_logSeriesTrunc_eq N₁ m h1, coeff_logSeriesTrunc_eq N₂ m h2]

private lemma a181080_eq_expCoeffs (N : ℕ) :
    ∀ k ≤ N, a181080 k = expCoeffs (logSeriesTrunc N) k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [a181080, expCoeffs]
    | succ k' =>
        rw [a181080, expCoeffs, one_div_mul_eq_div]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hjlt : j.val < k' + 1 := j.isLt
        rw [ih (k' - j.val) (by omega) (by omega),
            coeff_logSeriesTrunc_congr (k' + 1) N (j.val + 1) (by omega) (by omega)]

theorem main_proof : ∀ n : ℕ, ∃ z : ℤ, a181080 n = (z : ℚ) := by
  intro N
  rw [a181080_eq_expCoeffs N N (le_refl N)]
  refine isInt_of_forall_prime_isPInt fun p hp => ?_
  have hG0 : coeff 0 (logSeriesTrunc N) = 0 := by
    rw [coeff_logSeriesTrunc_eq N 0 (Nat.zero_le N), Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hDwork : ∀ m, 1 ≤ m → m ≤ N →
      isPInt p (coeff m (substPow p (logSeriesTrunc N) -
        PowerSeries.C (p : ℚ) * logSeriesTrunc N) / (p : ℚ)) := by
    intro m hm1 hmN
    rw [map_sub, coeff_C_mul, coeff_substPow, coeff_logSeriesTrunc_eq N m hmN]
    by_cases hpm : p ∣ m
    · rw [if_pos hpm]
      obtain ⟨q, rfl⟩ := hpm
      have hq1 : 1 ≤ q := by nlinarith [hp.pos]
      have hqN : q ≤ N := by nlinarith [hp.two_le]
      rw [Nat.mul_div_cancel_left q hp.pos, coeff_logSeriesTrunc_eq N q hqN]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p * q)) (fun n => p ∣ n)]
      have hmul_sum :
          (∑ n ∈ Finset.Icc 1 q,
            if q ≤ 2 * n then (((Nat.choose n (2 * n - q) : ℕ) : ℚ) ^ (2 * n - q + 1)) / (n : ℚ) else 0) -
          (p : ℚ) * ((∑ n ∈ (Finset.Icc 1 (p * q)).filter (fun n => p ∣ n),
            if p * q ≤ 2 * n then (((Nat.choose n (2 * n - p * q) : ℕ) : ℚ) ^ (2 * n - p * q + 1)) / (n : ℚ) else 0) +
          (∑ n ∈ (Finset.Icc 1 (p * q)).filter (fun n => ¬ p ∣ n),
            if p * q ≤ 2 * n then (((Nat.choose n (2 * n - p * q) : ℕ) : ℚ) ^ (2 * n - p * q + 1)) / (n : ℚ) else 0)) =
          ((∑ n ∈ Finset.Icc 1 q,
            if q ≤ 2 * n then (((Nat.choose n (2 * n - q) : ℕ) : ℚ) ^ (2 * n - q + 1)) / (n : ℚ) else 0) -
          (p : ℚ) * (∑ n ∈ (Finset.Icc 1 (p * q)).filter (fun n => p ∣ n),
            if p * q ≤ 2 * n then (((Nat.choose n (2 * n - p * q) : ℕ) : ℚ) ^ (2 * n - p * q + 1)) / (n : ℚ) else 0)) -
          (p : ℚ) * (∑ n ∈ (Finset.Icc 1 (p * q)).filter (fun n => ¬ p ∣ n),
            if p * q ≤ 2 * n then (((Nat.choose n (2 * n - p * q) : ℕ) : ℚ) ^ (2 * n - p * q + 1)) / (n : ℚ) else 0) := by
        ring
      rw [hmul_sum, sub_div]
      refine isPInt_sub hp ?_ ?_
      · have hbij : (p : ℚ) * (∑ n ∈ (Finset.Icc 1 (p * q)).filter (fun n => p ∣ n),
            if p * q ≤ 2 * n then (((Nat.choose n (2 * n - p * q) : ℕ) : ℚ) ^ (2 * n - p * q + 1)) / (n : ℚ) else 0) =
            ∑ n ∈ Finset.Icc 1 q,
              if q ≤ 2 * n then (((Nat.choose (p * n) (p * (2 * n - q)) : ℕ) : ℚ) ^ (p * (2 * n - q) + 1)) / (n : ℚ) else 0 := by
          rw [Finset.mul_sum]
          symm
          refine Finset.sum_nbij (fun n => p * n) ?_ ?_ ?_ ?_
          · intro n hn
            simp only [Finset.mem_Icc, Finset.mem_filter] at hn ⊢
            exact ⟨⟨by nlinarith [hp.pos], by nlinarith [hp.pos]⟩, dvd_mul_right p n⟩
          · intro a _ b _ hab; exact Nat.mul_left_cancel hp.pos hab
          · intro m hm
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
            obtain ⟨c, rfl⟩ := hm.2
            refine ⟨c, Finset.mem_Icc.mpr ⟨by nlinarith [hp.pos], by nlinarith [hp.pos]⟩, rfl⟩
          · intro n hn
            simp only [Finset.mem_Icc] at hn
            have hcond : (q ≤ 2 * n) ↔ (p * q ≤ 2 * (p * n)) := by
              constructor <;> intro h <;> nlinarith [hp.pos]
            have hsub : 2 * (p * n) - p * q = p * (2 * n - q) := by
              rw [show 2 * (p * n) = p * (2 * n) by ring, ← Nat.mul_sub_left_distrib]
            by_cases h2 : q ≤ 2 * n
            · rw [if_pos h2, if_pos (hcond.mp h2), hsub]
              have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
              have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              push_cast; field_simp
            · rw [if_neg h2, if_neg (mt hcond.mpr h2), mul_zero]
        rw [hbij, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine isPInt_sum hp _ _ fun n hn => ?_
        simp only [Finset.mem_Icc] at hn
        by_cases h2 : q ≤ 2 * n
        · rw [if_pos h2, if_pos h2, ← sub_div]
          set j := 2 * n - q
          set r := n.factorization p
          have hn0 : n ≠ 0 := by omega
          have hpr_n : p ^ r ∣ n := Nat.ordProj_dvd n p
          have hdiff_dvd : ((p ^ (r + 1) : ℕ) : ℤ) ∣
              ((Nat.choose n j : ℤ) ^ (j + 1) - (Nat.choose (p * n) (p * j) : ℤ) ^ (p * j + 1)) := by
            by_cases hj : p ^ r ∣ j
            · obtain ⟨u, hu⟩ := hpr_n
              obtain ⟨v, hv⟩ := hj
              have hch := choose_prime_pow_sub_dvd hp r u v
              rw [show p ^ (r + 1) * u = p * n by rw [hu, pow_succ', mul_assoc],
                  show p ^ (r + 1) * v = p * j by rw [hv, pow_succ', mul_assoc],
                  ← hu, ← hv] at hch
              have hpow := pow_succ_prime_sub_dvd hp (r := r) (j := j) ⟨v, hv⟩ hch
              rw [← neg_sub]; exact dvd_neg.mpr hpow
            · have hj0 : j ≠ 0 := fun h => hj (by rw [h]; exact dvd_zero _)
              have h1 := choose_nondiv_pow_dvd hp hpr_n hj0 hj
              have h2' := choose_nondiv_pow_dvd hp
                (show p ^ (r + 1) ∣ p * n by
                  obtain ⟨u, hu⟩ := hpr_n; exact ⟨u, by rw [hu, pow_succ']; ring⟩)
                (mul_ne_zero hp.ne_zero hj0)
                (fun h => hj (by
                  obtain ⟨w, hw⟩ := h
                  rw [pow_succ', mul_assoc] at hw
                  exact ⟨w, Nat.mul_left_cancel hp.pos hw⟩))
              have h2'' : p ^ (r + 1) ∣ (Nat.choose (p * n) (p * j)) ^ (p * j + 1) :=
                dvd_trans (Nat.pow_dvd_pow p (by omega)) h2'
              exact dvd_sub (by exact_mod_cast h1) (by exact_mod_cast h2'')
          have hcast : (((Nat.choose n j : ℕ) : ℚ) ^ (j + 1) -
              ((Nat.choose (p * n) (p * j) : ℕ) : ℚ) ^ (p * j + 1)) =
              (((Nat.choose n j : ℤ) ^ (j + 1) - (Nat.choose (p * n) (p * j) : ℤ) ^ (p * j + 1) : ℤ) : ℚ) := by
            push_cast; rfl
          rw [hcast]
          exact isPInt_of_prime_pow_dvd hp hn0 rfl hdiff_dvd
        · rw [if_neg h2, if_neg h2, sub_self, zero_div]; exact isPInt_zero hp
      · rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
        refine isPInt_sum hp _ _ fun n hn => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        split_ifs
        · exact ⟨((Nat.choose n (2 * n - p * q) : ℕ) : ℤ) ^ (2 * n - p * q + 1), n,
            hn.2, by push_cast; rfl⟩
        · exact isPInt_zero hp
    · rw [if_neg hpm, zero_sub, neg_div]
      refine isPInt_neg ?_
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) (fun n => p ∣ n),
          mul_add, add_div]
      refine isPInt_add hp ?_ ?_
      · rw [Finset.mul_sum, Finset.sum_div]
        refine isPInt_sum hp _ _ fun n hn => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        by_cases h2 : m ≤ 2 * n
        · rw [if_pos h2, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
          set r := n.factorization p
          have hn0 : n ≠ 0 := by omega
          have hpr_n : p ^ r ∣ n := Nat.ordProj_dvd n p
          have hr1 : 1 ≤ r := (hp.pow_dvd_iff_le_factorization hn0).mp (by simpa only [pow_one] using hn.2)
          have hndiv : ¬ p ∣ (2 * n - m) := by
            intro h
            have h2n : p ∣ 2 * n := dvd_mul_of_dvd_right hn.2 2
            have hm_eq : m + (2 * n - m) = 2 * n := Nat.add_sub_of_le h2
            exact hpm ((Nat.dvd_add_left h).mp (hm_eq.symm ▸ h2n))
          have hmn0 : 2 * n - m ≠ 0 := fun h => hndiv (by rw [h]; exact dvd_zero _)
          have hndiv_r : ¬ p ^ r ∣ (2 * n - m) := fun h =>
            hndiv (dvd_trans (dvd_pow_self p (by omega)) h)
          have hdvd := choose_nondiv_pow_dvd hp hpr_n hmn0 hndiv_r
          have hmul_p := isPInt_of_prime_pow_dvd hp hn0 rfl
            (by exact_mod_cast hdvd : ((p ^ (r + 1) : ℕ) : ℤ) ∣ ((Nat.choose n (2 * n - m) ^ (2 * n - m + 1) : ℕ) : ℤ))
          have heq : (((Nat.choose n (2 * n - m) : ℕ) : ℚ) ^ (2 * n - m + 1)) / (n : ℚ) =
              (p : ℚ) * ((((Nat.choose n (2 * n - m) ^ (2 * n - m + 1) : ℕ) : ℤ) : ℚ) / (n : ℚ) / (p : ℚ)) := by
            have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            push_cast; field_simp
          rw [heq]
          exact isPInt_mul hp (isPInt_int hp p) hmul_p
        · rw [if_neg h2, mul_zero, zero_div]; exact isPInt_zero hp
      · rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
        refine isPInt_sum hp _ _ fun n hn => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        split_ifs
        · exact ⟨((Nat.choose n (2 * n - m) : ℕ) : ℤ) ^ (2 * n - m + 1), n,
            hn.2, by push_cast; rfl⟩
        · exact isPInt_zero hp
  have hres := dwork_lemma hp hG0 hDwork N (le_refl N)
  rw [expSeries, coeff_mk] at hres
  exact hres

end OMA.S_oeis_a181080

theorem OMA.solution : type_of% @OMA.S_oeis_a181080.main :=
  OMA.S_oeis_a181080.main_proof
