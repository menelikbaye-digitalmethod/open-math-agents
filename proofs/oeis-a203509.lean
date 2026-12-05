import OMAStatements.S_oeis_a203509

open Finset PowerSeries
open scoped PowerSeries

namespace QuarticFactorial

noncomputable def geom (c : ℚ) : ℚ⟦X⟧ := PowerSeries.mk (fun n => c^n)

lemma geom_mul (c : ℚ) : geom c * (1 - C c * X) = 1 := by
  ext n
  rw [mul_sub, mul_one, ← mul_assoc]
  cases n with
  | zero => simp [geom]
  | succ j => simp [coeff_succ_mul_X, geom, pow_succ]

lemma geom_deriv (c : ℚ) : derivative ℚ (geom c) = C c * geom c * geom c := by
  have h := congrArg (derivative ℚ) (geom_mul c)
  simp [Derivation.leibniz, smul_eq_mul] at h
  calc
    derivative ℚ (geom c) = (derivative ℚ (geom c) * (1 - C c * X)) * geom c := by
      rw [mul_assoc, mul_comm (1 - C c * X), geom_mul, mul_one]
    _ = _ := by linear_combination geom c * h

noncomputable def values (Q : ℕ → Polynomial ℚ) (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (Q n).eval k

noncomputable def moments (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ i ∈ Icc 1 k, ((i : ℚ)^4)^(n+1)

lemma values_step (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^4 * (Q n).eval (i : ℚ)) (k : ℕ) :
    values Q (k+1) = values Q k * geom (((k+1 : ℕ) : ℚ)^4) := by
  let c : ℚ := ((k+1 : ℕ) : ℚ)^4
  have h : values Q (k+1) * (1 - C c * X) = values Q k := by
    ext n
    rw [mul_sub, mul_one, ← mul_assoc]
    cases n with
    | zero => simp [values, h0]
    | succ j =>
      simp only [map_sub, coeff_succ_mul_X, coeff_mul_C, values, coeff_mk]
      rw [hQ, hQ, sum_Icc_succ_top (by omega : 1 ≤ k+1)]
      dsimp [c]; ring
  change _ = _ * geom c
  rw [← h, mul_assoc, mul_comm (1 - C c * X), geom_mul, mul_one]

lemma moments_step (k : ℕ) :
    moments (k+1) = moments k + C (((k+1 : ℕ) : ℚ)^4) * geom (((k+1 : ℕ) : ℚ)^4) := by
  ext n
  simp only [map_add, coeff_C_mul, moments, geom, coeff_mk]
  rw [sum_Icc_succ_top (by omega : 1 ≤ k+1), pow_succ]; ring

theorem newton_series (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^4 * (Q n).eval (i : ℚ)) (k : ℕ) :
    derivative ℚ (values Q k) = values Q k * moments k := by
  induction k with
  | zero =>
    have h : values Q 0 = 1 := by
      ext n
      cases n with
      | zero => simp [values, h0]
      | succ j => simpa [values] using hQ j 0
    have hm : moments 0 = 0 := by ext; simp [moments]
    rw [h, hm, mul_zero, derivative_one]
  | succ k ih =>
    rw [values_step Q h0 hQ, moments_step, Derivation.leibniz, ih, geom_deriv]
    simp only [smul_eq_mul]
    ring

noncomputable def powerSum (e : ℕ) : Polynomial ℚ :=
  ∑ i ∈ range (e+1), Polynomial.C (bernoulli' i * (e+1).choose i / (e+1)) *
    Polynomial.X^(e+1-i)

lemma eval_powerSum (k e : ℕ) : (powerSum e).eval (k : ℚ) = ∑ i ∈ Icc 1 k, (i : ℚ)^e := by
  have hset : Icc 1 k = Ico 1 (k+1) := by ext i; simp
  rw [hset, sum_Ico_pow]
  simp only [powerSum, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  apply sum_congr rfl; intro i hi; ring

theorem newton_poly (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^4 * (Q n).eval (i : ℚ)) (n : ℕ) :
    Q (n+1) * Polynomial.C (n+1 : ℚ) =
      ∑ ab ∈ antidiagonal n, Q ab.1 * powerSum (4*(ab.2+1)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨k, rfl⟩
  have h := congrArg (PowerSeries.coeff n) (newton_series Q h0 hQ k)
  rw [coeff_derivative, coeff_mul] at h
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, eval_powerSum]
  simpa only [values, moments, coeff_mk, ← pow_mul] using h

/-- The denominator of each Bernoulli number contains any fixed prime at most once. -/
lemma integral_prime_bernoulli (p : ℕ) [Fact p.Prime] (j : ℕ) :
    (p : ℚ) * bernoulli' j ∈ (Rat.padicValuation p).integer := by
  let A := (Rat.padicValuation p).integer
  change _ ∈ A
  rcases Nat.even_or_odd j with ⟨k,hk⟩ | hodd
  · rw [show j = 2*k by omega, bernoulli'_eq_bernoulli]
    simp only [pow_mul, neg_one_sq, one_pow, one_mul]
    obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
    set I := (range (2*k+2)).filter (fun q => q.Prime ∧ (q-1) ∣ 2*k) with hI
    have he : bernoulli (2*k) = (z : ℚ) - ∑ q ∈ I, (1 : ℚ) / q := by
      rw [eq_sub_iff_add_eq]; exact hz.symm
    rw [he, mul_sub, mul_sum]
    apply A.sub_mem (A.mul_mem (natCast_mem A _) (intCast_mem A _))
    apply A.sum_mem; intro q hq
    have hp : p.Prime := Fact.out
    have hqp := (Finset.mem_filter.mp hq).2.1
    by_cases h : p = q
    · subst q
      have hne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      simp [hne]
    · apply A.mul_mem (natCast_mem A _)
      apply Rat.padicValuation_le_one_iff.mpr
      rw [one_div, Rat.inv_natCast_den, if_neg hqp.ne_zero]
      exact fun hd => h ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hd)
  · by_cases h1 : j = 1
    · subst j; rw [bernoulli'_one]
      by_cases h : p = 2
      · subst p; norm_num
      · apply A.mul_mem (natCast_mem A _)
        apply Rat.padicValuation_le_one_iff.mpr
        norm_num
        exact fun hd => h ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd)
    · rw [bernoulli'_eq_zero_of_odd hodd (by rcases hodd with ⟨k,hk⟩; omega), mul_zero]
      exact A.zero_mem

noncomputable def localPolys (p : ℕ) [Fact p.Prime] : Subring (Polynomial ℚ) :=
  (Polynomial.mapRingHom (Rat.padicValuation p).integer.subtype).range

lemma constant_local (p : ℕ) [Fact p.Prime] (a : ℚ)
    (ha : a ∈ (Rat.padicValuation p).integer) : Polynomial.C a ∈ localPolys p :=
  ⟨Polynomial.C ⟨a,ha⟩, by simp⟩

lemma x_local (p : ℕ) [Fact p.Prime] : Polynomial.X ∈ localPolys p :=
  ⟨Polynomial.X, by simp⟩

lemma local_coeff (p : ℕ) [Fact p.Prime] {P : Polynomial ℚ} (hP : P ∈ localPolys p) (i : ℕ) :
    P.coeff i ∈ (Rat.padicValuation p).integer := by
  obtain ⟨P, rfl⟩ := hP
  simp

noncomputable def coeffDen (P : Polynomial ℚ) : ℕ :=
  (Finset.range (P.natDegree+1)).lcm (fun j => (P.coeff j).den)

lemma coeffDen_ne_zero (P : Polynomial ℚ) : coeffDen P ≠ 0 :=
  Finset.lcm_ne_zero_iff.mpr (fun _ _ => Rat.den_nz _)

lemma coeffDen_bound (p : ℕ) [Fact p.Prime] (P : Polynomial ℚ) (D : ℕ) (hD : D ≠ 0)
    (hP : Polynomial.C (D : ℚ) * P ∈ localPolys p) :
    (coeffDen P).factorization p ≤ D.factorization p := by
  rw [coeffDen, Finset.factorization_lcm (fun _ _ => Rat.den_nz _)]
  apply Finset.sup_le; intro i hi
  have hlocal := local_coeff p hP i
  rw [Polynomial.coeff_C_mul] at hlocal
  let c := P.coeff i
  have hunit : ¬ p ∣ ((D : ℚ) * c).den := Rat.padicValuation_le_one_iff.mp hlocal
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have he : ((D : ℚ) * c) * (D : ℚ)⁻¹ = c := by field_simp
  have hd := Rat.mul_den_dvd ((D : ℚ) * c) (D : ℚ)⁻¹
  rw [he, Rat.inv_natCast_den, if_neg hD] at hd
  have hf := (Nat.factorization_le_iff_dvd (Rat.den_nz c) (Nat.mul_ne_zero (Rat.den_nz _) hD)).mpr hd p
  simpa [Nat.factorization_mul (Rat.den_nz _) hD, Nat.factorization_eq_zero_of_not_dvd hunit] using hf

lemma inv_local (p q : ℕ) [Fact p.Prime] (hq : ¬p ∣ q) :
    (q : ℚ)⁻¹ ∈ (Rat.padicValuation p).integer := by
  apply Rat.padicValuation_le_one_iff.mpr
  have h0 : q ≠ 0 := by rintro rfl; simp at hq
  rwa [Rat.inv_natCast_den, if_neg h0]

lemma good_bernoulli (p i : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (hi : ¬(p-1) ∣ i) :
    bernoulli' i ∈ (Rat.padicValuation p).integer := by
  let A := (Rat.padicValuation p).integer
  change _ ∈ A
  rcases Nat.even_or_odd i with ⟨k,hk⟩ | ho
  · have hik : i = 2*k := by omega
    rw [hik] at hi ⊢
    rw [bernoulli'_eq_bernoulli]
    simp only [pow_mul, neg_one_sq, one_pow, one_mul]
    obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
    set I := (range (2*k+2)).filter (fun q => q.Prime ∧ (q-1) ∣ 2*k)
    have he : bernoulli (2*k) = (z : ℚ) - ∑ q ∈ I, (1 : ℚ) / q := by
      rw [eq_sub_iff_add_eq]; exact hz.symm
    rw [he]
    apply A.sub_mem (intCast_mem A _); apply A.sum_mem; intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨hq',hq''⟩
    rw [one_div]
    apply inv_local
    intro hd
    have h := (Nat.prime_dvd_prime_iff_eq Fact.out hq').mp hd
    exact hi (h ▸ hq'')
  · by_cases h : i = 1
    · subst i; rw [bernoulli'_one, one_div]
      exact inv_local p 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    · rw [bernoulli'_eq_zero_of_odd ho (by rcases ho with ⟨a,ha⟩; omega)]
      exact A.zero_mem

lemma clear_small_divisor (p u n : ℕ) [Fact p.Prime] (hn : 0<n) (hsize : n<p^(u+1)) :
    ((p : ℚ)^u / n) ∈ (Rat.padicValuation p).integer := by
  have hp : p.Prime := Fact.out
  obtain ⟨e,m,hpm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hmp : 0 < m := by apply Nat.pos_of_ne_zero; rintro rfl; exact hpm (dvd_zero p)
  have heu : e≤u := by
    have hle : p^e ≤ n := he ▸ Nat.le_mul_of_pos_right _ hmp
    have := (pow_lt_pow_iff_right₀ hp.one_lt).mp (lt_of_le_of_lt hle hsize)
    omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le heu
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hmp.ne'
  have hrewrite : ((p : ℚ)^(e+v)/n) = p^v * (m : ℚ)⁻¹ := by
    rw [he, Nat.cast_mul, Nat.cast_pow, pow_add]; field_simp
  rw [hrewrite]
  exact Subring.mul_mem _ (Subring.pow_mem _ (natCast_mem _ p) _) (inv_local p m hpm)

noncomputable def scaledBlock (p k j : ℕ) : Polynomial ℚ :=
  Polynomial.C ((p : ℚ)^k / j) * powerSum (4*j)

lemma scaled_block_of_terms (p k j : ℕ) [Fact p.Prime]
    (h : ∀ i < 4*j+1, (p : ℚ)^k / (j * (4*j+1)) *
      (bernoulli' i * (↑((4*j+1).choose i) : ℚ)) ∈ (Rat.padicValuation p).integer) :
    scaledBlock p k j ∈ localPolys p := by
  rw [scaledBlock, powerSum, Finset.mul_sum]
  apply (localPolys p).sum_mem; intro i hi
  rw [← mul_assoc, ← map_mul]
  apply (localPolys p).mul_mem _ ((localPolys p).pow_mem (x_local p) _)
  apply constant_local
  convert h i (Finset.mem_range.mp hi) using 1
  push_cast; simp only [div_eq_mul_inv, mul_inv_rev]; ring

lemma crude_block (p k j : ℕ) [Fact p.Prime] (hj : 0<j)
    (hb : (p : ℚ)^k / (j * (4*j+1)) ∈ (Rat.padicValuation p).integer) :
    scaledBlock p (k+1) j ∈ localPolys p := by
  apply scaled_block_of_terms; intro i hi
  have h := Subring.mul_mem _ (Subring.mul_mem _ hb (integral_prime_bernoulli p i))
    (natCast_mem (Rat.padicValuation p).integer ((4*j+1).choose i))
  convert h using 1; rw [pow_succ]; ring

lemma bernoulli_mul_choose (p N i : ℕ) [Fact p.Prime] (hp : 3≤p)
    (hbad : i ≠ 0 → (p-1) ∣ i → p ∣ N.choose i) :
    bernoulli' i * (N.choose i : ℚ) ∈ (Rat.padicValuation p).integer := by
  by_cases h0 : i=0
  · subst i; simp [bernoulli'_zero]
  by_cases h : (p-1) ∣ i
  · obtain ⟨t,ht⟩ := hbad h0 h
    rw [ht,Nat.cast_mul,←mul_assoc,mul_comm (bernoulli' _)]
    exact Subring.mul_mem _ (integral_prime_bernoulli p i) (natCast_mem _ _)
  · exact Subring.mul_mem _ (good_bernoulli p i hp h) (natCast_mem _ _)

lemma block_of_small_factors (p k j : ℕ) [Fact p.Prime] (hj : 0<j)
    (hjlt : j<p^(k+1)) (hNlt : 4*j+1<p^(k+1)) :
    scaledBlock p (k+1) j ∈ localPolys p := by
  apply crude_block p k j hj
  have he : ((4*j+1 : ℕ) : ℚ) = 4*(j : ℚ)+1 := by push_cast; ring
  by_cases hd : p ∣ j
  · have hN : ¬p ∣ 4*j+1 := by
      rw [Nat.dvd_add_right (dvd_mul_of_dvd_right hd 4)]
      exact (Fact.out : p.Prime).not_dvd_one
    rw [← he, div_mul_eq_div_div, div_eq_mul_inv _ (↑(4*j+1) : ℚ)]
    exact Subring.mul_mem _ (clear_small_divisor p k j hj hjlt) (inv_local p _ hN)
  · rw [← he, mul_comm (j:ℚ), div_mul_eq_div_div, div_eq_mul_inv _ (j:ℚ)]
    exact Subring.mul_mem _ (clear_small_divisor p k _ (by omega) hNlt) (inv_local p j hd)


lemma double_index_unit (p j : ℕ) [Fact p.Prime] (h : p ∣ j) :
    ¬ p ∣ 4*j+1 := by
  rw [Nat.dvd_add_right (dvd_mul_of_dvd_right h 4)]
  exact (Fact.out : p.Prime).not_dvd_one

lemma unscaled_factor (p j : ℕ) [Fact p.Prime] (hj : ¬p ∣ j) (hN : ¬p ∣ 4*j+1) :
    (p : ℚ)^0 / (j*(4*j+1)) ∈ (Rat.padicValuation p).integer := by
  have he : (p : ℚ)^0 / (j*(4*j+1)) = (j : ℚ)⁻¹ * ((4*j+1 : ℕ) : ℚ)⁻¹ := by
    push_cast
    simp [mul_comm]
  rw [he]
  exact Subring.mul_mem _ (inv_local p j hj) (inv_local p _ hN)

lemma quartic_first_block (p d : ℕ) [Fact p.Prime] (hp : 3≤p) (hd : 4*d+1=p) :
    scaledBlock p 1 d ∈ localPolys p := by
  have hden : (p : ℚ)^1 / (d*(4*d+1)) ∈ (Rat.padicValuation p).integer := by
    have he : 4*(d : ℚ)+1 = p := by exact_mod_cast hd
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [he,pow_one,div_mul_eq_div_div_swap,div_self hpq,one_div]
    exact inv_local p d (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  apply scaled_block_of_terms
  intro i hi
  apply Subring.mul_mem _ hden
  apply bernoulli_mul_choose p _ i hp
  rw [hd] at hi ⊢
  intro hi0 _
  exact (Fact.out : p.Prime).dvd_choose_self hi0 hi

lemma odd_quartic_exp_bound (p k : ℕ) (hp : 3≤p) (hk : 2≤k) : (k+1)*p ≤ p^k := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_two]; exact Nat.mul_le_mul_right p hp
  | succ k hk ih =>
    rw [pow_succ]
    calc
      (k+1+1)*p ≤ ((k+1)*p)*2 := by nlinarith
      _ ≤ _ := Nat.mul_le_mul ih (by omega)

theorem odd_quartic_block (p d j : ℕ) [Fact p.Prime] (hp : 3≤p) (hd : 4*d+1=p) (hj : 0<j) :
    scaledBlock p (j/d) j ∈ localPolys p := by
  have hd0 : 0<d := by omega
  have hm := Nat.mod_add_div j d
  have hr := Nat.mod_lt j hd0
  generalize hk : j/d = k
  rw [hk] at hm
  rcases k with _|k
  · have hjd : j<d := by simp at hm; omega
    have hN : 4*j+1<p := by omega
    have hden := unscaled_factor p j (Nat.not_dvd_of_pos_of_lt hj (by omega))
      (Nat.not_dvd_of_pos_of_lt (by omega) hN)
    apply scaled_block_of_terms
    intro i hi
    apply Subring.mul_mem _ hden
    apply bernoulli_mul_choose p _ i hp
    intro hi0 h
    exact False.elim (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi0) (by omega : i<p-1) h)
  · cases k with
    | zero =>
      change scaledBlock p 1 j ∈ _
      by_cases he : j=d
      · subst j; exact quartic_first_block p d hp hd
      have hjlt : j<p := by simp at hm; omega
      have hNlt : 4*j+1 < 2*p := by simp at hm; omega
      have hNu : ¬p ∣ 4*j+1 := by
        rintro ⟨b,hb⟩
        have hb2 : b<2 := by by_contra! h; have hm := Nat.mul_le_mul_left p h; omega
        interval_cases b <;> simp_all <;> omega
      exact crude_block p 0 j hj
        (unscaled_factor p j (Nat.not_dvd_of_pos_of_lt hj hjlt) hNu)
    | succ k =>
      have hb : j < (k+3)*d := by
        calc
          j = j%d + (k+2)*d := by simpa [Nat.mul_comm] using hm.symm
          _ < d + (k+2)*d := Nat.add_lt_add_right hr _
          _ = _ := by ring
      have hbound : 4*j+1 < p^(k+2) := by
        apply lt_of_lt_of_le _ (odd_quartic_exp_bound p (k+2) hp (by omega))
        rw [show k+2+1=k+3 by omega]
        have h : (k+3)*p = 4*((k+3)*d)+(k+3) := by rw [←hd]; ring
        omega
      exact block_of_small_factors p (k+1) j hj (lt_trans (by omega : j<4*j+1) hbound) hbound

lemma dyadic_quartic_local (j : ℕ) (hj : 0<j) : scaledBlock 2 j j ∈ localPolys 2 := by
  have hpow : j<2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ]
      omega
  have he : j-1+1=j := by omega
  have hn : ¬2 ∣ 4*j+1 := by omega
  have hden :
      (2 : ℚ)^(j-1)/(j*(4*j+1)) ∈ (Rat.padicValuation 2).integer := by
    have he' : ((4*j+1 : ℕ):ℚ) = 4*(j:ℚ)+1 := by push_cast; ring
    rw [←he',div_mul_eq_div_div,div_eq_mul_inv _ (↑(4*j+1) : ℚ)]
    exact Subring.mul_mem _ (clear_small_divisor 2 (j-1) j hj (he ▸ hpow)) (inv_local 2 _ hn)
  simpa [he] using crude_block 2 (j-1) j hj hden

/-- Below twice the first pole index, the only quartic blocks that can have a
pole at a prime congruent to three modulo four occur at the two given indices. -/
theorem quartic_early_cancellation (p d e j : ℕ) [Fact p.Prime]
    (hp : 7≤p) (hp4 : p%4=3) (hd : 2*d+1=p) (he : 4*e+1=3*p)
    (hj : j<2*d) (hjd : j≠d) (hje : j≠e) :
    (¬p ∣ 4*j+1) ∧
      ∀ i < 4*j+1, i≠0 → (p-1) ∣ i → p ∣ (4*j+1).choose i := by
  have hpform : p=4*(p/4)+3 := by omega
  constructor
  · rintro ⟨b,hb⟩
    have hb4 : b<4 := by
      by_contra! h
      have hm := Nat.mul_le_mul_left p h
      omega
    interval_cases b <;> norm_num at hb <;> omega
  · intro i hi hi0 hbad
    obtain ⟨a,rfl⟩ := hbad
    have ha : a≤3 := by
      by_contra! h
      have hm := Nat.mul_le_mul_left (p-1) h
      omega
    have ha0 : a≠0 := by intro h; simp [h] at hi0
    have hn : p≤4*j+1 := by
      by_contra! h
      have hlow : p-1 ≤ (p-1)*a := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hrem : (4*j+1)%p ≤ p-4 := by
      by_cases h2 : 4*j+1<2*p
      · have hrepr : 4*j+1=p+(4*j+1-p) := by omega
        conv_lhs => rw [hrepr]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      by_cases h3 : 4*j+1<3*p
      · have hrepr : 4*j+1=p+(p+(4*j+1-2*p)) := by omega
        conv_lhs => rw [hrepr]
        rw [Nat.add_mod_left,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
        omega
      · have hrepr : 4*j+1=p+(p+(p+(4*j+1-3*p))) := by omega
        conv_lhs => rw [hrepr]
        rw [Nat.add_mod_left,Nat.add_mod_left,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
        omega
    have hiRem : p-4 < ((p-1)*a)%p := by
      interval_cases a
      · exact False.elim (ha0 rfl)
      · simp [Nat.mod_eq_of_lt (by omega : p-1<p)]; omega
      · have hre : (p-1)*2 = p+(p-2) := by omega
        rw [hre,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
        omega
      · have hre : (p-1)*3 = p+(p+(p-3)) := by omega
        rw [hre,Nat.add_mod_left,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
        omega
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=4*j+1) (k:=(p-1)*a) (p:=p)
    rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt hrem hiRem),zero_mul] at hl
    exact Nat.modEq_zero_iff_dvd.mp hl


/-- Any early quartic block away from the two exceptional indices is integral. -/
lemma early_odd_quartic_local (p d e j : ℕ) [Fact p.Prime]
    (hp : 7≤p) (hp4 : p%4=3) (hd : 2*d+1=p) (he : 4*e+1=3*p)
    (hj0 : 0<j) (hj : j<2*d) (hjd : j≠d) (hje : j≠e) :
    scaledBlock p 0 j ∈ localPolys p := by
  obtain ⟨hN,hchoose⟩ := quartic_early_cancellation p d e j hp hp4 hd he hj hjd hje
  have hden := unscaled_factor p j (Nat.not_dvd_of_pos_of_lt hj0 (by omega)) hN
  apply scaled_block_of_terms
  intro i hi
  exact Subring.mul_mem _ hden (bernoulli_mul_choose p _ i (by omega) (hchoose i hi))

lemma quartic_exception_one_local (p d : ℕ) [Fact p.Prime] (hp : 7≤p) (hd : 2*d+1=p) :
    scaledBlock p 1 d ∈ localPolys p := by
  apply crude_block p 0 d (by omega)
  apply unscaled_factor p d (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  rintro ⟨a,ha⟩
  have ha2 : a≤1 := by
    by_contra! h
    have hm := Nat.mul_le_mul_left p h
    omega
  interval_cases a <;> norm_num at ha <;> omega

lemma quartic_exception_two_local (p e : ℕ) [Fact p.Prime] (hp : 7≤p) (he : 4*e+1=3*p) :
    scaledBlock p 1 e ∈ localPolys p := by
  have hden : (p : ℚ)^1 / (e*(4*e+1)) ∈ (Rat.padicValuation p).integer := by
    have h : 4*(e : ℚ)+1=3*p := by exact_mod_cast he
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have heq : (e : ℚ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
    have hre : (p : ℚ)^1/(e*(4*e+1)) = ((3*e : ℕ):ℚ)⁻¹ := by rw [h]; push_cast; field_simp
    rw [hre]
    apply inv_local
    intro hdiv
    rcases (Fact.out : p.Prime).dvd_mul.mp hdiv with h3|hE
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3<p) h3
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega : e<p) hE
  apply scaled_block_of_terms
  intro i hi
  apply Subring.mul_mem _ hden
  apply bernoulli_mul_choose p _ i (by omega)
  intro hi0 hbad
  obtain ⟨a,rfl⟩ := hbad
  have ha : a≤3 := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (p-1) h
    omega
  have hiR : 0 < ((p-1)*a)%p := by
    interval_cases a
    · simp at hi0
    · simp [Nat.mod_eq_of_lt (by omega : p-1<p)]; omega
    · have h : (p-1)*2=p+(p-2) := by omega
      rw [h,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]; omega
    · have h : (p-1)*3=p+(p+(p-3)) := by omega
      rw [h,Nat.add_mod_left,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]; omega
  have hN : (4*e+1)%p=0 := by simp [he]
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=4*e+1) (k:=(p-1)*a) (p:=p)
  rw [hN,Nat.choose_eq_zero_of_lt hiR,zero_mul] at hl
  exact Nat.modEq_zero_iff_dvd.mp hl

lemma quartic_double_area (p d j : ℕ) [Fact p.Prime] (hp : 7≤p) (hp4 : p%4=3)
    (hd : 2*d+1=p) (hlo : 2*d≤j) (hhi : j<3*d) :
    scaledBlock p 1 j ∈ localPolys p := by
  have hpform : p=4*(p/4)+3 := by omega
  have hj : 0<j := by omega
  have hN : ¬p∣4*j+1 := by
    rintro ⟨a,ha⟩
    have ha6 : a<6 := by
      by_contra! h
      have hm := Nat.mul_le_mul_left p h
      omega
    interval_cases a <;> norm_num at ha <;> omega
  by_cases hje : j=p
  · subst j
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hden : (p:ℚ)^1/(p*(4*p+1)) ∈ (Rat.padicValuation p).integer := by
      have hre : (p:ℚ)^1/(p*(4*p+1))=((4*p+1 : ℕ):ℚ)⁻¹ := by push_cast; field_simp
      rw [hre]
      exact inv_local p _ hN
    apply scaled_block_of_terms
    intro i hi
    apply Subring.mul_mem _ hden
    apply bernoulli_mul_choose p _ i (by omega)
    intro hi0 hbad
    obtain ⟨a,rfl⟩ := hbad
    have ha : a≤4 := by
      by_contra! h
      have hm := Nat.mul_le_mul_left (p-1) h
      omega
    have hiR : 1 < ((p-1)*a)%p := by
      interval_cases a
      · simp at hi0
      · simp [Nat.mod_eq_of_lt (by omega : p-1<p)]; omega
      · have h : (p-1)*2=p+(p-2) := by omega
        rw [h,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]; omega
      · have h : (p-1)*3=p+(p+(p-3)) := by omega
        rw [h,Nat.add_mod_left,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]; omega
      · have h : (p-1)*4=p+(p+(p+(p-4))) := by omega
        rw [h,Nat.add_mod_left,Nat.add_mod_left,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]; omega
    have hNmod : (4*p+1)%p=1 := by simp [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1<p)]
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=4*p+1) (k:=(p-1)*a) (p:=p)
    rw [hNmod,Nat.choose_eq_zero_of_lt hiR,zero_mul] at hl
    exact Nat.modEq_zero_iff_dvd.mp hl
  · apply crude_block p 0 j hj
    apply unscaled_factor p j _ hN
    rintro ⟨a,ha⟩
    have ha2 : a≤1 := by
      by_contra! h
      have hm := Nat.mul_le_mul_left p h
      omega
    interval_cases a <;> norm_num at ha <;> omega

lemma quartic_large_odd_index (p d k : ℕ) (hp : 7≤p) (hd : 2*d+1=p) (hk : 3≤k) :
    4*(k+1)*d-3 < p^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num
    have hsq := Nat.mul_le_mul_left p (show 7≤p by omega)
    have hgap : 16*d-3=8*p-11 := by omega
    rw [hgap,pow_two]
    by_cases h : p=7
    · rw [h]; decide
    by_cases h : p=8
    · rw [h]; decide
    · have h9 : 9≤p := by omega
      have h9p := Nat.mul_le_mul_right p h9
      omega
  | succ k hk ih =>
    rw [show k+1-1=(k-1)+1 by omega,pow_succ]
    have hmono : (4*(k+1)*d-3)*2 < p^(k-1)*2 := Nat.mul_lt_mul_of_pos_right ih (by decide)
    have h := Nat.mul_le_mul_left (p^(k-1)) (show 2≤p by omega)
    refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hmono h)
    have hc : 4*(k+1+1)*d = 4*(k+1)*d+4*d := by ring
    have hb : 4*d+3 ≤ 4*(k+1)*d := by
      have ha := Nat.mul_le_mul_right d (show 8≤4*(k+1) by omega)
      omega
    omega

def residueExponent (d e j : ℕ) : ℕ :=
  if j=d ∨ j=e then 1 else if j<2*d then 0 else j/d-1

theorem quartic_residue_blocks (p d e j : ℕ) [Fact p.Prime]
    (hp : 7≤p) (hp4 : p%4=3) (hd : 2*d+1=p) (he : 4*e+1=3*p) (hj : 0<j) :
    scaledBlock p (residueExponent d e j) j ∈ localPolys p := by
  unfold residueExponent
  by_cases h : j=d ∨ j=e
  · rw [if_pos h]
    rcases h with hjd|hje
    · rw [hjd]; exact quartic_exception_one_local p d hp hd
    · rw [hje]; exact quartic_exception_two_local p e hp he
  rw [if_neg h]
  by_cases hsmall : j<2*d
  · rw [if_pos hsmall]
    exact early_odd_quartic_local p d e j hp hp4 hd he hj hsmall
      (fun hjd => h (.inl hjd)) (fun hje => h (.inr hje))
  rw [if_neg hsmall]
  by_cases hmid : j < 3*d
  · have hdiv : j/d=2 := by
      apply (Nat.div_eq_iff (by omega : 0<d)).2
      constructor <;> omega
    rw [hdiv]
    exact quartic_double_area p d j hp hp4 hd (by omega) hmid
  have hd0 : 0<d := by omega
  let k := j/d
  have hk : 3≤k := (Nat.le_div_iff_mul_le hd0).2 (by omega)
  have hweight : j < (k+1)*d := by
    have hm := Nat.mod_add_div j d
    have hr := Nat.mod_lt j hd0
    change j%d + d*k=j at hm
    rw [Nat.add_mul,one_mul,Nat.mul_comm k d]
    omega
  have hn : 4*j+1 < p^(k-1) := by
    apply lt_of_le_of_lt _ (quartic_large_odd_index p d k hp hd hk)
    rw [mul_assoc]
    omega
  have he' : k-2+1=k-1 := by omega
  have hn' : 4*j+1 < p^(k-2+1) := by rwa [he']
  change scaledBlock p (k-1) j ∈ _
  rw [←he']
  exact block_of_small_factors p (k-2) j hj (lt_trans (by omega : j<4*j+1) hn') hn'


end QuarticFactorial
open PowerSeries Finset
open scoped PowerSeries

namespace QuarticFactorial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

noncomputable def expFactor (j : ℕ) (b : R) : R⟦X⟧ :=
  (rescale b (exp R)).subst ((X : R⟦X⟧)^j)

theorem coeff_expFactor {j : ℕ} (hj : j ≠ 0) (b : R) (k : ℕ) :
    coeff k (expFactor j b) = if j ∣ k then
      b^(k/j) * algebraMap ℚ R (1 / (k/j).factorial) else 0 := by
  simp [expFactor, coeff_subst_X_pow hj, coeff_rescale]

lemma deriv_rescale_exp (b : R) :
    derivative R (rescale b (exp R)) = rescale b (exp R) * C b := by
  ext n
  have h := congrArg (coeff n) (derivative_exp R)
  rw [coeff_derivative] at h
  rw [coeff_derivative, coeff_mul_C, coeff_rescale, coeff_rescale, pow_succ]
  linear_combination (b ^ n * b) * h

lemma deriv_expFactor {j : ℕ} (hj : j≠0) (b : R) :
    derivative R (expFactor j b) = expFactor j b * (C ((j : R)*b) * X^(j-1)) := by
  have hg : HasSubst ((X : R⟦X⟧)^j) := .X_pow hj
  rw [expFactor, derivative_subst hg, deriv_rescale_exp, subst_mul hg, show (C b).subst (X^j : R⟦X⟧) = C b from subst_C b]
  simp [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_mul]
  ring

theorem deriv_expProduct (s : Finset ℕ) (b : ℕ → R) (hs : 0 ∉ s) :
    derivative R (∏ j ∈ s, expFactor j (b j)) =
      (∏ j ∈ s, expFactor j (b j)) *
        ∑ j ∈ s, C ((j : R)*b j) * X^(j-1) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    have hne : j≠0 := by rintro rfl; simp at hs
    have hs' : 0 ∉ s := fun h => hs (Finset.mem_insert_of_mem h)
    rw [prod_insert hj, sum_insert hj, Derivation.leibniz, deriv_expFactor hne, ih hs']
    simp only [smul_eq_mul]; ring

omit [Algebra ℚ R] in
lemma coeff_log_poly (a : ℕ → R) {k N : ℕ} (hk : k<N) :
    coeff k (∑ j ∈ Icc 1 N, C (a j) * X^(j-1)) = a (k+1) := by
  rw [map_sum, Finset.sum_eq_single (k+1)]
  · simp [coeff_C_mul]
  · intro j hj hne
    have hj' := (Finset.mem_Icc.mp hj).1
    rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  · simp [show k+1 ≤ N by omega]

/-- A Newton recurrence determines the coefficients through the chosen truncation order. -/
theorem coeff_product_of_newton [IsDomain R] [CharZero R] (a b : ℕ → R)
    (h0 : a 0=1)
    (hrec : ∀ k, a (k+1) * (k+1 : R) =
      ∑ ij ∈ antidiagonal k, a ij.1 * ((ij.2+1 : ℕ) * b (ij.2+1)))
    (N k : ℕ) (hk : k≤N) :
    coeff k (∏ j ∈ Icc 1 N, expFactor j (b j)) = a k := by
  let P := ∏ j ∈ Icc 1 N, expFactor j (b j)
  change coeff k P = a k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [h0, coeff_zero_eq_constantCoeff, show P = _ by rfl, map_prod]
      apply Finset.prod_eq_one; intro j hj
      have hj' := (Finset.mem_Icc.mp hj).1
      rw [← coeff_zero_eq_constantCoeff, coeff_expFactor (by omega)]
      simp
    | succ k =>
      apply mul_right_cancel₀ (show (k : R)+1≠0 by exact_mod_cast (Nat.succ_ne_zero k))
      rw [← coeff_derivative, hrec]
      have h := deriv_expProduct (Icc 1 N) b (by simp)
      change derivative R P = P * _ at h
      rw [h, coeff_mul]
      apply Finset.sum_congr rfl; intro ij hij
      have he : ij.1+ij.2=k := by simpa using hij
      rw [ih _ (by omega) (by omega), coeff_log_poly (fun j => (j : R)*b j) (by omega)]
      
theorem expansion_of_newton [IsDomain R] [CharZero R] (a b : ℕ → R)
    (h0 : a 0=1)
    (hrec : ∀ k, a (k+1) * (k+1 : R) =
      ∑ ij ∈ antidiagonal k, a ij.1 * ((ij.2+1 : ℕ) * b (ij.2+1)))
    (n : ℕ) :
    a n = ∑ l ∈ (Icc 1 n).finsuppAntidiag n, ∏ j ∈ Icc 1 n,
      if j ∣ l j then b j^(l j / j) * algebraMap ℚ R (1/(l j / j).factorial) else 0 := by
  rw [← coeff_product_of_newton a b h0 hrec n n le_rfl, PowerSeries.coeff_prod]
  apply Finset.sum_congr rfl; intro l hl
  apply Finset.prod_congr rfl; intro j hj
  exact coeff_expFactor (by have := (Finset.mem_Icc.mp hj).1; omega) _ _

omit [CommRing R] [Algebra ℚ R] in
theorem factorial_budget (p d s t q : ℕ) [Fact p.Prime]
    (hd : d ≤ p-1) (hs : s ≤ q) (ht : t < d*(q-s+1)) :
    s + padicValNat p s.factorial + padicValNat p t.factorial ≤
    q + padicValNat p q.factorial := by
  have hs' : padicValNat p s.factorial ≤ padicValNat p q.factorial := by
    rw [← Nat.factorization_def _ Fact.out, ← Nat.factorization_def _ Fact.out]
    exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
      (Nat.factorial_dvd_factorial hs) p
  have ht' : padicValNat p t.factorial ≤ q-s := by
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp
    · have hl := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p htpos.ne'
      have hb := Nat.mul_le_mul_right (q-s+1) hd
      by_contra! hh
      have hm := Nat.mul_le_mul_left (p-1) hh
      change (p-1)*(q-s+1) ≤ (p-1)*padicValNat p t.factorial at hm
      exact (not_lt_of_ge hm) (lt_of_lt_of_le (lt_trans hl ht) hb)
  omega

/-- Predicted odd-prime pole order at total weight n. -/
def poleBudget (p d n : ℕ) : ℕ :=
  n/d + padicValNat p (n/d).factorial

theorem factorial_valuation_mono (p : ℕ) [Fact p.Prime] {a b : ℕ} (h : a≤b) :
    padicValNat p a.factorial ≤ padicValNat p b.factorial := by
  rw [← Nat.factorization_def _ Fact.out, ← Nat.factorization_def _ Fact.out]
  exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
    (Nat.factorial_dvd_factorial h) p

theorem poleBudget_add (p d a b : ℕ) [Fact p.Prime] :
    poleBudget p d a + poleBudget p d b ≤ poleBudget p d (a+b) := by
  have hq : a/d+b/d ≤ (a+b)/d := Nat.div_add_div_le_add_div
  have hprod : (a/d).factorial * (b/d).factorial ∣ ((a+b)/d).factorial :=
    (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial hq)
  have hval := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _)).mpr hprod p
  simp only [Nat.factorization_def _ (Fact.out : p.Prime), padicValNat.mul (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)] at hval
  unfold poleBudget; omega

theorem multiplicity_budget (p d j m : ℕ) [Fact p.Prime] (hd : 0<d) (hsmall : d ≤ p-1)
    (hj : 0<j) :
    (j/d)*m + padicValNat p m.factorial ≤ poleBudget p d (j*m) := by
  let q := (j*m)/d
  have hq : (j/d)*m ≤ q := by
    apply (Nat.le_div_iff_mul_le hd).2
    calc
      j / d * m * d = (j / d * d) * m := by ring
      _ ≤ j*m := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  by_cases h : j<d
  · rw [Nat.div_eq_of_lt h, zero_mul, zero_add]
    have ht : m < d*(q-0+1) := by
      simp only [Nat.sub_zero, Nat.mul_add, Nat.mul_one]
      have he := Nat.mod_add_div (j*m) d
      have hr := Nat.mod_lt (j*m) hd
      have hm : m ≤ j*m := Nat.le_mul_of_pos_left _ hj
      dsimp [q]; omega
    simpa [poleBudget,q] using factorial_budget p d 0 m q hsmall (Nat.zero_le _) ht
  · have hk : 1 ≤ j/d := (Nat.le_div_iff_mul_le hd).2 (by omega)
    have hm : m ≤ q := (Nat.le_mul_of_pos_left _ hk).trans hq
    exact Nat.add_le_add hq (factorial_valuation_mono p hm)

theorem partition_budget {ι : Type*} (p d : ℕ) [Fact p.Prime] (hd : 0<d) (hsmall : d≤p-1)
    (s : Finset ι) (j m : ι → ℕ) (hj : ∀ i ∈ s, 0<j i) :
    (∑ i ∈ s, (((j i)/d)*(m i) + padicValNat p (m i).factorial)) ≤
      poleBudget p d (∑ i ∈ s, j i*m i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (Nat.add_le_add (multiplicity_budget p d _ _ hd hsmall (hj _ (mem_insert_self _ _)))
      (ih fun t ht => hj t (mem_insert_of_mem ht))).trans (poleBudget_add p d _ _)

lemma factorialVal_add_le (p a b : ℕ) [Fact p.Prime] :
    padicValNat p a.factorial + padicValNat p b.factorial ≤ padicValNat p (a+b).factorial := by
  have h := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _)).mpr (Nat.factorial_mul_factorial_dvd_factorial_add a b) p
  simpa only [Nat.factorization_def _ (Fact.out : p.Prime), padicValNat.mul (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)] using h

theorem replacement_factorial_bound {ι : Type*} (p : ℕ) [Fact p.Prime] (u : Finset ι)
    (m s t : ι → ℕ) (h : ∀ i ∈ u, m i ≤ s i ∨ m i ≤ t i) :
    (∑ i ∈ u, padicValNat p (m i).factorial) ≤
      padicValNat p (∑ i ∈ u, s i).factorial + padicValNat p (∑ i ∈ u, t i).factorial := by
  classical
  induction u using Finset.induction with
  | empty => simp
  | insert i u hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi]
    have hprev := ih (fun a ha => h a (mem_insert_of_mem ha))
    have hs := factorialVal_add_le p (s i) (∑ a ∈ u, s a)
    have ht := factorialVal_add_le p (t i) (∑ a ∈ u, t a)
    rcases h i (mem_insert_self i u) with h | h
    · have := factorial_valuation_mono p h; omega
    · have := factorial_valuation_mono p h; omega

lemma replaced_count {j d : ℕ} (hj : 0<j) (hd : 2≤d) :
    1 ≤ j/d+j%d ∧ (j/d+j%d=1 ↔ j=1 ∨ j=d) := by
  have he := Nat.mod_add_div j d
  constructor
  · by_cases h : j<d
    · rw [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,zero_add]; omega
    · have hq : 1≤j/d := (Nat.le_div_iff_mul_le (by omega : 0<d)).2 (by omega)
      exact hq.trans (Nat.le_add_right _ _)
  · constructor
    · intro h
      rcases Nat.eq_zero_or_pos (j/d) with z | hp
      · rw [z, mul_zero, add_zero] at he
        omega
      · have hq : j/d=1 := by omega
        have hr : j%d=0 := by omega
        rw [hq,hr,mul_one,zero_add] at he
        exact Or.inr he.symm
    · rintro (rfl|rfl)
      · rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      · simp [Nat.div_self (by omega : 0<j)]

end QuarticFactorial


namespace QuarticFactorial

noncomputable def blockWeight (j : ℕ) : Polynomial ℚ :=
    Polynomial.C (j : ℚ)⁻¹ * powerSum (4*j)

theorem quarticExpansion (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ j k : ℕ, (Q (j+1)).eval (k : ℚ) =
      ∑ i ∈ Finset.Icc 1 k, (i : ℚ)^4 * (Q j).eval (i : ℚ)) (n : ℕ) :
    Q n = ∑ l ∈ (Finset.Icc 1 n).finsuppAntidiag n, ∏ j ∈ Finset.Icc 1 n,
      if j ∣ l j then blockWeight j^(l j / j) *
        algebraMap ℚ (Polynomial ℚ) (1/(l j/j).factorial) else 0 := by
  apply expansion_of_newton Q blockWeight h0
  intro k
  convert newton_poly Q h0 hQ k using 1
  · simp [map_add, Polynomial.C_eq_natCast]
  · apply Finset.sum_congr rfl; intro ij hij
    have he : (↑(ij.2+1) : Polynomial ℚ) * blockWeight (ij.2+1) =
        powerSum (4*(ij.2+1)) := by
      unfold blockWeight
      rw [← mul_assoc, ← Polynomial.C_eq_natCast, ← map_mul]
      rw [mul_inv_cancel₀ (by positivity), map_one, one_mul]
    rw [he]
end QuarticFactorial


namespace QuarticFactorial

lemma primePow_local (p k : ℕ) [Fact p.Prime] :
    (p : Polynomial ℚ)^k ∈ localPolys p :=
  (localPolys p).pow_mem (natCast_mem _ p) _

lemma valuation_clear (p n : ℕ) [Fact p.Prime] (hn : n≠0) :
    (p : ℚ)^(padicValNat p n) / n ∈ (Rat.padicValuation p).integer := by
  have hp : p.Prime := Fact.out
  have he : (p : ℚ)^padicValNat p n * (Nat.divMaxPow n p : ℚ) = n := by
    exact_mod_cast Nat.pow_padicValNat_mul_divMaxPow p n
  have hu := inv_local p _ (Nat.not_dvd_divMaxPow hp.one_lt hn)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [←he, div_mul_eq_div_div, div_self (pow_ne_zero _ hp0), one_div]
  exact hu

lemma scaledBlock_eq (p k j : ℕ) :
    scaledBlock p k j = (p : Polynomial ℚ)^k * blockWeight j := by
  unfold scaledBlock blockWeight
  rw [←mul_assoc, ←Polynomial.C_eq_natCast, ←map_pow, ←map_mul, div_eq_mul_inv]

lemma scaledBlock_mono (p j a b : ℕ) [Fact p.Prime] (hab : a≤b)
    (h : scaledBlock p a j ∈ localPolys p) : scaledBlock p b j ∈ localPolys p := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [scaledBlock_eq] at h ⊢
  rw [Nat.add_comm, pow_add, mul_assoc]
  exact (localPolys p).mul_mem (primePow_local p t) h

lemma multiplicity_local (p d j m : ℕ) [Fact p.Prime]
    (h : scaledBlock p (j/d) j ∈ localPolys p) :
    (p : Polynomial ℚ)^((j/d)*m+padicValNat p m.factorial) *
      (blockWeight j^m * algebraMap ℚ (Polynomial ℚ) (1/m.factorial)) ∈ localPolys p := by
  have ha := (localPolys p).pow_mem h m
  rw [scaledBlock_eq, mul_pow, ←pow_mul] at ha
  have hb := constant_local p _ (valuation_clear p m.factorial (Nat.factorial_ne_zero _))
  rw [div_eq_mul_inv, map_mul, map_pow, Polynomial.C_eq_natCast] at hb
  have hab := (localPolys p).mul_mem ha hb
  rw [pow_add, Polynomial.algebraMap_eq, one_div]
  convert hab using 1 <;> ring

lemma partition_local (p d n : ℕ) [Fact p.Prime] (hd : 0<d) (hdp : d≤p-1)
    (hb : ∀ j, 0<j → scaledBlock p (j/d) j ∈ localPolys p)
    (l : ℕ →₀ ℕ) (hl : l ∈ (Icc 1 n).finsuppAntidiag n) :
    (p : Polynomial ℚ)^(poleBudget p d n) * (∏ j ∈ Icc 1 n, if j ∣ l j then
      blockWeight j^(l j/j) * algebraMap ℚ (Polynomial ℚ) (1/(l j/j).factorial) else 0)
      ∈ localPolys p := by
  classical
  by_cases h : ∀ j ∈ Icc 1 n, j ∣ l j
  · let m := fun j => l j/j
    let e := fun j => (j/d)*m j + padicValNat p (m j).factorial
    have hsum : (∑ j ∈ Icc 1 n, j*m j) = n := by
      convert (mem_finsuppAntidiag.mp hl).1 using 1
      exact sum_congr rfl fun j hj => Nat.mul_div_cancel' (h j hj)
    have he := partition_budget p d hd hdp (Icc 1 n) id m (fun j hj => (mem_Icc.mp hj).1)
    change (∑ j ∈ Icc 1 n, e j) ≤ poleBudget p d (∑ j ∈ Icc 1 n, j*m j) at he
    rw [hsum] at he
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le he
    rw [ht, Nat.add_comm, pow_add, mul_assoc]
    apply (localPolys p).mul_mem (primePow_local p t)
    rw [←prod_pow_eq_pow_sum, ←prod_mul_distrib]
    apply (localPolys p).prod_mem
    intro j hj
    rw [if_pos (h j hj)]
    exact multiplicity_local p d j _ (hb _ (mem_Icc.mp hj).1)
  · push_neg at h
    obtain ⟨j,hj,hbad⟩ := h
    rw [prod_eq_zero hj (if_neg hbad), mul_zero]
    exact (localPolys p).zero_mem


end QuarticFactorial


namespace QuarticFactorial

abbrev pIntegers (p : ℕ) [Fact p.Prime] := (Rat.padicValuation p).integer

local instance pIntegersLocal (p : ℕ) [Fact p.Prime] : IsLocalRing (pIntegers p) :=
  inferInstanceAs (IsLocalRing (Rat.padicValuation p).valuationSubring)

abbrev residueK (p : ℕ) [Fact p.Prime] := IsLocalRing.ResidueField (pIntegers p)

noncomputable def liftEquiv (p : ℕ) [Fact p.Prime] :
    Polynomial (pIntegers p) ≃+* localPolys p := by
  let f := Polynomial.mapRingHom (pIntegers p).subtype
  apply RingEquiv.ofBijective f.rangeRestrict
  constructor
  · intro a b h
    exact Polynomial.map_injective _ Subtype.val_injective (congrArg Subtype.val h)
  · rintro ⟨x,u,hu⟩
    exact ⟨u, Subtype.ext hu⟩

noncomputable def reducePoly (p : ℕ) [Fact p.Prime] :
    localPolys p →+* Polynomial (residueK p) :=
  (Polynomial.mapRingHom (IsLocalRing.residue (pIntegers p))).comp (liftEquiv p).symm.toRingHom

lemma reducePoly_coeff (p : ℕ) [Fact p.Prime] (P : localPolys p) (i : ℕ) :
    (reducePoly p P).coeff i = IsLocalRing.residue _ ⟨P.val.coeff i,local_coeff p P.property i⟩ := by
  obtain ⟨A,rfl⟩ := (liftEquiv p).surjective P
  simp only [reducePoly, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
  change (A.map _).coeff i = _
  rw [Polynomial.coeff_map]
  congr 1
  apply Subtype.ext
  change (A.coeff i : ℚ) = (A.map (pIntegers p).subtype).coeff i
  simp

lemma residue_prime_zero (p : ℕ) [Fact p.Prime] : (p : residueK p) = 0 := by
  rw [←map_natCast (IsLocalRing.residue (pIntegers p))]
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  apply Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr
  exact (Int.padicValuation_lt_one_iff (p:=p) (x:=(p : ℤ))).mpr (dvd_refl _)

lemma reducePoly_prime_mul (p : ℕ) [Fact p.Prime] (P : localPolys p) :
    reducePoly p ((p : localPolys p)*P) = 0 := by
  rw [map_mul, map_natCast, ← Polynomial.C_eq_natCast, residue_prime_zero, map_zero, zero_mul]

lemma denom_scaled_local (p : ℕ) [Fact p.Prime] (P : Polynomial ℚ) :
    Polynomial.C (coeffDen P : ℚ) * P ∈ localPolys p := by
  let D := coeffDen P
  change Polynomial.C (D : ℚ) * P ∈ _
  rw [P.as_sum_range_C_mul_X_pow, Finset.mul_sum]
  apply (localPolys p).sum_mem
  intro i hi
  rw [←mul_assoc, ←map_mul]
  apply (localPolys p).mul_mem _ ((localPolys p).pow_mem (x_local p) _)
  apply constant_local
  set a := P.coeff i
  have hd : a.den ∣ D := Finset.dvd_lcm hi
  obtain ⟨u,hu⟩ := hd
  have ha : (a.den : ℚ)*a = a.num := by
    have h := a.num_div_den
    exact (mul_comm _ _).trans ((eq_div_iff (by exact_mod_cast a.den_ne_zero)).mp h.symm)
  rw [hu,Nat.cast_mul,mul_right_comm,ha]
  exact Subring.mul_mem _ (intCast_mem _ _) (natCast_mem _ _)

lemma minimal_scaled_local (p : ℕ) [Fact p.Prime] (P : Polynomial ℚ) :
    (p : Polynomial ℚ)^((coeffDen P).factorization p) * P ∈ localPolys p := by
  let D := coeffDen P
  have hz : (D : ℚ) ≠ 0 := by exact_mod_cast coeffDen_ne_zero P
  have hu := constant_local p _ (valuation_clear p D (coeffDen_ne_zero P))
  have h := (localPolys p).mul_mem hu (denom_scaled_local p P)
  rw [←mul_assoc, ←map_mul] at h
  change Polynomial.C ((p : ℚ)^padicValNat p D/D * D) * P ∈ _ at h
  rwa [div_mul_cancel₀ _ hz, map_pow, Polynomial.C_eq_natCast, ←Nat.factorization_def _ (Fact.out : p.Prime)] at h

theorem exact_denom_of_nonzero_reduction (p k : ℕ) [Fact p.Prime] (P : Polynomial ℚ)
    (h : (p : Polynomial ℚ)^k * P ∈ localPolys p)
    (hne : reducePoly p ⟨_,h⟩ ≠ 0) : (coeffDen P).factorization p = k := by
  let v := (coeffDen P).factorization p
  have hupper : v≤k := by
    have h' := coeffDen_bound p P (p^k) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    rw [Nat.factorization_pow_self (Fact.out : p.Prime)] at h'
    apply h'; simpa using h
  by_contra! hbad
  have hv : v+1≤k := by dsimp [v] at *; omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hv
  let A : localPolys p := ⟨_,minimal_scaled_local p P⟩
  have he : (⟨_,h⟩ : localPolys p) = (p : localPolys p)*(p^t*A) := by
    apply Subtype.ext
    change (p : Polynomial ℚ)^k * P = p*(p^t*(p^v*P))
    rw [ht,pow_add,pow_succ]; ring
  exact hne (he ▸ reducePoly_prime_mul p _)

lemma reducePoly_X (p : ℕ) [Fact p.Prime] :
    reducePoly p ⟨Polynomial.X,x_local p⟩ = Polynomial.X := by
  have he : (liftEquiv p) Polynomial.X = ⟨Polynomial.X,x_local p⟩ := by
    apply Subtype.ext
    change Polynomial.map (pIntegers p).subtype Polynomial.X = _
    simp
  rw [←he]
  simp [reducePoly]


end QuarticFactorial


namespace QuarticFactorial

open Polynomial in
lemma powerSum_degree_bound (e : ℕ) : (powerSum e).natDegree ≤ e+1 := by
  unfold powerSum
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.sub_le _ _))

lemma powerSum_top (e : ℕ) : (powerSum e).coeff (e+1) = 1/(e+1) := by
  unfold powerSum
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single 0]
  · simp [bernoulli'_zero]
  · intro i hi hi0
    have hne : e+1-i ≠ e+1 := by omega
    simp [hne, Ne.symm hne]
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))

lemma block_degree_bound (j : ℕ) : (blockWeight j).natDegree ≤ 4*j+1 :=
  (Polynomial.natDegree_C_mul_le _ _).trans (powerSum_degree_bound _)

lemma block_top (j : ℕ) :
    (blockWeight j).coeff (4*j+1) = ((j : ℚ)*(4*j+1))⁻¹ := by
  rw [blockWeight, Polynomial.coeff_C_mul, powerSum_top]
  push_cast
  simp [one_div,mul_comm]

noncomputable def partitionWeight (u : Finset ℕ) (m : ℕ → ℕ) : Polynomial ℚ :=
  ∏ j ∈ u, blockWeight j^(m j) * Polynomial.C ((m j).factorial : ℚ)⁻¹

lemma partitionWeight_degree_bound (u : Finset ℕ) (m : ℕ → ℕ) :
    (partitionWeight u m).natDegree ≤ (∑ j ∈ u, (4*(j*m j)+m j)) := by
  unfold partitionWeight
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [mul_comm]
  refine (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_pow_le_of_le (m j) (block_degree_bound j)).trans ?_)
  exact le_of_eq (by ring)

lemma replacement_weight (u : Finset ℕ) (d : ℕ) (m : ℕ → ℕ) :
    d*(∑ j ∈ u, (j/d)*m j) + (∑ j ∈ u, (j%d)*m j) = ∑ j ∈ u, j*m j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←mul_assoc, ←add_mul, add_comm, Nat.mod_add_div]

lemma replacement_amount (u : Finset ℕ) (d : ℕ) (m : ℕ → ℕ)
    (hd : 2≤d) (hu : ∀ j∈u, 0<j) :
    (∑ j∈u, m j) ≤ (∑ j∈u, (j/d)*m j) + (∑ j∈u, (j%d)*m j) := by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  rw [←add_mul]
  exact Nat.le_mul_of_pos_left _ (replaced_count (hu j hj) hd).1

lemma replacement_amount_strict (u : Finset ℕ) (d : ℕ) (m : ℕ → ℕ)
    (hd : 2≤d) (hu : ∀ j∈u, 0<j)
    (h : ∃ j : ℕ, j ∈ u ∧ 0 < m j ∧ j≠1 ∧ j≠d) :
    (∑ j∈u, m j) < (∑ j∈u, (j/d)*m j) + (∑ j∈u, (j%d)*m j) := by
  obtain ⟨j,hj,hm,h1,hdd⟩ := h
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro i hi
    rw [←add_mul]
    exact Nat.le_mul_of_pos_left _ (replaced_count (hu i hi) hd).1
  · refine ⟨j,hj,?_⟩
    rw [←add_mul]
    have hc := replaced_count (hu j hj) hd
    have hne : j/d+j%d≠1 := fun he => (hc.2.mp he).elim h1 hdd
    simpa using Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hc.1 hne.symm) hm

def partitionPole (p : ℕ) (u : Finset ℕ) (k m : ℕ → ℕ) : ℕ :=
  ∑ j ∈ u, (k j*m j + padicValNat p (m j).factorial)

lemma replacement_pole (p d : ℕ) [Fact p.Prime] (u : Finset ℕ) (m : ℕ → ℕ)
    (hu : ∀ j∈u, 0<j) :
    let s := ∑ j∈u, (j/d)*m j
    let t := ∑ j∈u, (j%d)*m j
    partitionPole p u (fun j => j/d) m ≤ s + padicValNat p s.factorial + padicValNat p t.factorial := by
  dsimp [partitionPole]
  rw [Finset.sum_add_distrib, add_assoc]
  apply Nat.add_le_add_left
  apply replacement_factorial_bound
  intro j hj
  by_cases hd : j<d
  · exact Or.inr (Nat.le_mul_of_pos_left _ (by rw [Nat.mod_eq_of_lt hd]; exact hu j hj))
  · rcases Nat.eq_zero_or_pos d with rfl|hd0
    · exact Or.inr (by simpa using Nat.le_mul_of_pos_left (m j) (hu j hj))
    · exact Or.inl (Nat.le_mul_of_pos_left _ ((Nat.le_div_iff_mul_le hd0).2 (by omega)))

lemma replacement_pole_tight (p d n : ℕ) [Fact p.Prime]
    (hd : 0<d) (hdp : d≤p-1) (u : Finset ℕ) (m : ℕ → ℕ)
    (hu : ∀ j∈u, 0<j) (hn : ∑ j∈u, j*m j = n)
    (he : partitionPole p u (fun j => j/d) m = poleBudget p d n) :
    let s := ∑ j∈u, (j/d)*m j
    let t := ∑ j∈u, (j%d)*m j
    s + padicValNat p s.factorial + padicValNat p t.factorial = poleBudget p d n := by
  dsimp
  have hw := replacement_weight u d m
  rw [hn] at hw
  let s := ∑ j∈u, (j/d)*m j
  let t := ∑ j∈u, (j%d)*m j
  change d*s+t=n at hw
  change s + padicValNat p s.factorial + padicValNat p t.factorial = _
  have hlo := replacement_pole p d u m hu
  rw [he] at hlo
  refine le_antisymm ?_ hlo
  have hs : s≤n/d := (Nat.le_div_iff_mul_le hd).2 (by rw [Nat.mul_comm, ←hw]; omega)
  have hq := Nat.mod_add_div n d
  have hr := Nat.mod_lt n hd
  have hdsub : d*(n/d-s)=d*(n/d)-d*s := Nat.mul_sub ..
  have ht : t<d*(n/d-s+1) := by
    rw [Nat.mul_add, mul_one,hdsub]
    omega
  exact factorial_budget p d s t (n/d) hdp hs ht

end QuarticFactorial


namespace QuarticFactorial

noncomputable def normalizedFactorial (p m : ℕ) [Fact p.Prime] : localPolys p :=
  ⟨_,constant_local p _ (valuation_clear p m.factorial (Nat.factorial_ne_zero _))⟩

noncomputable def normalizedPartition (p : ℕ) [Fact p.Prime] (u : Finset ℕ)
    (k m : ℕ → ℕ) (hb : ∀ j∈u, scaledBlock p (k j) j ∈ localPolys p) : localPolys p :=
  u.attach.prod fun j =>
    (⟨_,hb j j.property⟩ : localPolys p)^(m j) * normalizedFactorial p (m j)

lemma normalizedFactorial_eq (p m : ℕ) [Fact p.Prime] :
    (normalizedFactorial p m : Polynomial ℚ) =
      Polynomial.C ((Nat.divMaxPow m.factorial p : ℚ)⁻¹) := by
  have hp : p.Prime := Fact.out
  have he : (p : ℚ)^padicValNat p m.factorial * (Nat.divMaxPow m.factorial p : ℚ) = m.factorial := by
    exact_mod_cast Nat.pow_padicValNat_mul_divMaxPow p m.factorial
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  change Polynomial.C ((p : ℚ)^padicValNat p m.factorial / m.factorial) = _
  rw [←he, div_mul_eq_div_div, div_self (pow_ne_zero _ hp0), one_div]

lemma normalizedPartition_eq (p : ℕ) [Fact p.Prime] (u : Finset ℕ)
    (k m : ℕ → ℕ) (hb : ∀ j∈u, scaledBlock p (k j) j ∈ localPolys p) :
    (normalizedPartition p u k m hb : Polynomial ℚ) =
      (p : Polynomial ℚ)^(partitionPole p u k m) * partitionWeight u m := by
  change ((localPolys p).subtype (normalizedPartition p u k m hb)) = _
  unfold normalizedPartition partitionPole partitionWeight
  rw [map_prod]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  rw [← Finset.prod_attach u]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [map_mul,map_pow]
  change (scaledBlock p (k j) j)^(m j) * Polynomial.C ((p : ℚ)^padicValNat p (m j).factorial /
    (m j).factorial) = _
  rw [scaledBlock_eq, mul_pow, ←pow_mul, div_eq_mul_inv, map_mul,map_pow,
    Polynomial.C_eq_natCast, pow_add]
  ring

lemma residue_from_pole (p : ℕ) [Fact p.Prime] (u : Finset ℕ) (k m : ℕ → ℕ)
    (hb : ∀ j∈u, scaledBlock p (k j) j ∈ localPolys p)
    (e : ℕ) (he : partitionPole p u k m ≤ e) :
    ∃ h : (p : Polynomial ℚ)^e * partitionWeight u m ∈ localPolys p,
      reducePoly p ⟨_,h⟩ =
        if e = partitionPole p u k m then reducePoly p (normalizedPartition p u k m hb) else 0 := by
  classical
  have hv := normalizedPartition_eq p u k m hb
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le he
  let A := normalizedPartition p u k m hb
  let B := (p : localPolys p)^t*A
  have heq : (B : Polynomial ℚ) = (p : Polynomial ℚ)^e*partitionWeight u m := by
    change (p : Polynomial ℚ)^t * (A : Polynomial ℚ) = _
    rw [hv, ht, pow_add]; ring
  refine ⟨heq ▸ B.property,?_⟩
  have hB : (⟨_,heq ▸ B.property⟩ : localPolys p)=B := Subtype.ext heq.symm
  rw [hB]
  cases t with
  | zero => simp [B,A,ht]
  | succ t =>
    have hne : e ≠ partitionPole p u k m := by omega
    rw [if_neg hne]
    change reducePoly p ((p : localPolys p)^(t+1)*A) = 0
    rw [pow_succ', mul_assoc, reducePoly_prime_mul]

lemma reducePoly_degree_bound (p : ℕ) [Fact p.Prime] (P : localPolys p) :
    (reducePoly p P).natDegree ≤ P.val.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [reducePoly_coeff]
  have hz : (⟨P.val.coeff i,local_coeff p P.property i⟩ : pIntegers p) = 0 :=
    Subtype.ext (Polynomial.coeff_eq_zero_of_natDegree_lt hi)
  rw [hz,map_zero]

lemma scalar_inverse_residue_nonzero (p n : ℕ) [Fact p.Prime] (hn : ¬p ∣ n)
    (h : (n : ℚ)⁻¹ ∈ pIntegers p) :
    IsLocalRing.residue (pIntegers p) ⟨(n : ℚ)⁻¹,h⟩ ≠ 0 := by
  intro hz
  have hval := Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp
    ((IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp hz))
  have hu : Rat.padicValuation p (n : ℚ) = 1 := by
    exact (Int.padicValuation_eq_one_iff (p:=p) (x:=(n : ℤ))).mpr (by exact_mod_cast hn)
  change Rat.padicValuation p ((n : ℚ)⁻¹) < 1 at hval
  rw [map_inv₀,hu,inv_one] at hval
  exact (lt_irrefl 1) hval

end QuarticFactorial


namespace QuarticFactorial

def twoPart (i j a b k : ℕ) : ℕ := if k=i then a else if k=j then b else 0

lemma twoPart_prod {M : Type*} [CommMonoid M] (u : Finset ℕ) (i j a b : ℕ)
    (hij : i≠j) (hi : a≠0 → i∈u) (hj : b≠0 → j∈u)
    (f : ℕ → ℕ → M) (hf : ∀ k, f k 0 = 1) :
    (∏ k ∈ u, f k (twoPart i j a b k)) = f i a * f j b := by
  classical
  calc
    (∏ k ∈ u, f k (twoPart i j a b k)) =
        ∏ k∈u, ((if k=i then f i a else 1) * (if k=j then f j b else 1)) := by
      apply Finset.prod_congr rfl
      intro k hk
      by_cases hki : k=i
      · subst k; simp [twoPart,hij]
      by_cases hkj : k=j
      · subst k; simp [twoPart,hij.symm]
      · simp [twoPart,hki,hkj,hf]
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.prod_ite_eq']
      split_ifs with h₁ h₂ h₂ <;> simp_all

lemma twoPart_sum {M : Type*} [AddCommMonoid M] (u : Finset ℕ) (i j a b : ℕ)
    (hij : i≠j) (hi : a≠0 → i∈u) (hj : b≠0 → j∈u)
    (f : ℕ → ℕ → M) (hf : ∀ k, f k 0 = 0) :
    (∑ k ∈ u, f k (twoPart i j a b k)) = f i a + f j b :=
  twoPart_prod (M:=Multiplicative M) u i j a b hij hi hj f hf

lemma pure_replacement (u : Finset ℕ) (d : ℕ) (m : ℕ → ℕ)
    (hd : 2≤d) (hsupport : ∀ j, j∉u → m j=0)
    (hpure : ∀ j∈u, j≠1 → j≠d → m j=0) :
    m = twoPart d 1 (∑ j∈u, (j/d)*m j) (∑ j∈u, (j%d)*m j) := by
  have hf : m = twoPart d 1 (m d) (m 1) := by
    funext j
    by_cases hjd : j=d
    · subst j; simp [twoPart]
    by_cases hj1 : j=1
    · subst j; simp [twoPart,show 1≠d by omega]
    · by_cases hj : j∈u
      · simp [twoPart,hjd,hj1,hpure j hj hj1 hjd]
      · simp [twoPart,hjd,hj1,hsupport j hj]
  have hdu : m d ≠ 0 → d∈u := fun h => not_not.mp (mt (hsupport d) h)
  have h1u : m 1 ≠ 0 → 1∈u := fun h => not_not.mp (mt (hsupport 1) h)
  have ha : (∑ j∈u, (j/d)*m j)=m d := by
    conv_lhs => arg 2; intro j; rw [congrFun hf j]
    rw [twoPart_sum u d 1 (m d) (m 1) (by omega) hdu h1u (fun j x => j/d*x) (by simp)]
    simp [Nat.div_self (by omega : 0<d),Nat.div_eq_of_lt (by omega : 1<d)]
  have hb : (∑ j∈u, (j%d)*m j)=m 1 := by
    conv_lhs => arg 2; intro j; rw [congrFun hf j]
    rw [twoPart_sum u d 1 (m d) (m 1) (by omega) hdu h1u (fun j x => j%d*x) (by simp)]
    simp [Nat.mod_eq_of_lt (by omega : 1<d)]
  rwa [ha,hb]

lemma tight_twoPart_exists (p d n : ℕ) [Fact p.Prime] (hd : 0<d) (hdp : d≤p-1) :
    ∃ s≤n/d, s + padicValNat p s.factorial + padicValNat p (n-d*s).factorial = poleBudget p d n := by
  refine ⟨n/d,le_rfl,?_⟩
  have he : n-d*(n/d) = n%d := by
    have hm := Nat.mod_add_div n d
    omega
  have hp : p.Prime := Fact.out
  have hunit : ¬p ∣ (n%d).factorial :=
    fun h => (not_le.mpr (by have := Nat.mod_lt n hd; omega)) (hp.dvd_factorial.mp h)
  rw [he, padicValNat.eq_zero_of_not_dvd hunit, add_zero, poleBudget]

lemma large_prime_degree_isolation (p d n : ℕ) [Fact p.Prime]
    (hd : 2≤d) (hdp : d≤p-1)
    (u : Finset ℕ) (m : ℕ → ℕ) (hsupport : ∀ j, j∉u → m j=0)
    (hpos : ∀ j∈u, 0<j) (hn : ∑ j∈u, j*m j=n)
    (he : partitionPole p u (fun j=>j/d) m = poleBudget p d n) :
    let s := Nat.find (tight_twoPart_exists p d n (by omega) hdp)
    m = twoPart d 1 s (n-d*s) ∨
      (partitionWeight u m).natDegree < 4*n+s+(n-d*s) := by
  dsimp only
  let s := Nat.find (tight_twoPart_exists p d n (by omega) hdp)
  let a := ∑ j∈u, (j/d)*m j
  let b := ∑ j∈u, (j%d)*m j
  change m = twoPart d 1 s (n-d*s) ∨
    (partitionWeight u m).natDegree < 4*n+s+(n-d*s)
  have hwt : d*a+b=n := by simpa [a,b,hn] using replacement_weight u d m
  have hat : a≤n/d := (Nat.le_div_iff_mul_le (by omega : 0<d)).2 (by rw [mul_comm,←hwt]; omega)
  have hb : b=n-d*a := by omega
  have hav := replacement_pole_tight p d n (by omega) hdp u m hpos hn he
  change a + padicValNat p a.factorial + padicValNat p b.factorial = _ at hav
  have hsa : s≤a := by
    apply Nat.find_min'
    exact ⟨hat,hb ▸ hav⟩
  have hsum : (partitionWeight u m).natDegree ≤ 4*n+(∑ j∈u,m j) := by
    simpa only [Finset.sum_add_distrib, ←Finset.mul_sum, hn] using partitionWeight_degree_bound u m
  have hcount : (∑ j∈u,m j) ≤ a+b := replacement_amount u d m hd hpos
  have hsd : d*s ≤ n := by
    have h := Nat.mul_le_mul_left d hsa
    omega
  by_cases hlt : s<a
  · have hdiff : a-s<d*(a-s) :=
      lt_mul_of_one_lt_left (by omega) (by omega)
    rw [Nat.mul_sub] at hdiff
    exact Or.inr (by omega)
  have hsa' : a=s := by omega
  have heqwt : d*a=d*s := congrArg (d*·) hsa'
  by_cases h : ∃ j : ℕ, j ∈ u ∧ 0 < m j ∧ j≠1 ∧ j≠d
  · have hc : (∑ j∈u,m j) < a+b := replacement_amount_strict u d m hd hpos h
    exact Or.inr (by omega)
  · have hz : ∀ j∈u, j≠1 → j≠d → m j=0 := by
      intro j hj h1 h2
      by_contra! hn
      exact h ⟨j,hj,by omega,h1,h2⟩
    have heq := pure_replacement u d m hd hsupport hz
    change m=twoPart d 1 a b at heq
    rw [heq,hb,hsa']
    exact Or.inl rfl

end QuarticFactorial


namespace QuarticFactorial

lemma local_powerScalar_mul (p e : ℕ) [Fact p.Prime] (P : Polynomial ℚ) :
    ((p : Polynomial ℚ)^e * P).natDegree ≤ P.natDegree := by
  rw [←Polynomial.C_eq_natCast,←map_pow]
  exact Polynomial.natDegree_C_mul_le _ _

lemma scaledBlock_top (p e j : ℕ) :
    (scaledBlock p e j).coeff (4*j+1) = (p : ℚ)^e * ((j : ℚ)*(4*j+1))⁻¹ := by
  rw [scaledBlock_eq,←Polynomial.C_eq_natCast,←map_pow, Polynomial.coeff_C_mul,block_top]

lemma scaledBlock_degree_bound (p e j : ℕ) [Fact p.Prime]
    (hb : scaledBlock p e j ∈ localPolys p) :
    (reducePoly p ⟨_,hb⟩).natDegree ≤ 4*j+1 := by
  refine (reducePoly_degree_bound p ⟨_,hb⟩).trans ?_
  change (scaledBlock p e j).natDegree ≤ _
  rw [scaledBlock_eq]
  exact (local_powerScalar_mul p e _).trans (block_degree_bound j)

lemma scaledBlock_degree_exact (p e j n : ℕ) [Fact p.Prime]
    (hb : scaledBlock p e j ∈ localPolys p)
    (hn : ¬p ∣ n) (ht : (p : ℚ)^e * ((j : ℚ)*(4*j+1))⁻¹ = (n : ℚ)⁻¹) :
    (reducePoly p ⟨_,hb⟩).natDegree = 4*j+1 := by
  refine le_antisymm (scaledBlock_degree_bound p e j hb) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [reducePoly_coeff]
  have h := scalar_inverse_residue_nonzero p n hn (inv_local p n hn)
  convert h using 2
  apply Subtype.ext
  exact (scaledBlock_top p e j).trans ht

lemma residue_normalizedFactorial (p m : ℕ) [Fact p.Prime] :
    ∃ a : residueK p, a≠0 ∧ reducePoly p (normalizedFactorial p m) = Polynomial.C a := by
  let n := Nat.divMaxPow m.factorial p
  have hn : ¬p ∣ n := Nat.not_dvd_divMaxPow (Fact.out : p.Prime).one_lt (Nat.factorial_ne_zero _)
  let a : pIntegers p := ⟨_,inv_local p n hn⟩
  have he : (normalizedFactorial p m) = liftEquiv p (Polynomial.C a) := by
    apply Subtype.ext
    rw [normalizedFactorial_eq]
    change Polynomial.C ((n : ℚ)⁻¹) = (Polynomial.C a).map (pIntegers p).subtype
    simp [a]
  refine ⟨IsLocalRing.residue _ a,scalar_inverse_residue_nonzero p n hn _,?_⟩
  rw [he]
  simp [reducePoly]

lemma reduce_normalizedPartition (p : ℕ) [Fact p.Prime] (u : Finset ℕ)
    (k m : ℕ → ℕ) (hb : ∀ j, scaledBlock p (k j) j ∈ localPolys p) :
    reducePoly p (normalizedPartition p u k m (fun j _ => hb j)) =
      ∏ j ∈ u, (reducePoly p ⟨_,hb j⟩)^(m j) * reducePoly p (normalizedFactorial p (m j)) := by
  unfold normalizedPartition
  rw [map_prod,← Finset.prod_attach u (fun j : ℕ =>
    (reducePoly p ⟨_,hb j⟩)^(m j) * reducePoly p (normalizedFactorial p (m j)))]
  simp only [map_mul,map_pow]

lemma scaledBlock_zero_index (p e : ℕ) [Fact p.Prime] :
    scaledBlock p e 0 ∈ localPolys p := by
  simp [scaledBlock]

lemma twoPart_residue_degree (p : ℕ) [Fact p.Prime] (u : Finset ℕ) (k : ℕ → ℕ)
    (hb : ∀ j, scaledBlock p (k j) j ∈ localPolys p)
    (i j a b : ℕ) (hij : i≠j) (hi : a≠0 → i∈u) (hj : b≠0 → j∈u)
    (hni : reducePoly p ⟨_,hb i⟩≠0) (hnj : reducePoly p ⟨_,hb j⟩≠0) :
    let R := reducePoly p (normalizedPartition p u k (twoPart i j a b) (fun l _ => hb l))
    R ≠ 0 ∧ R.natDegree =
      a*(reducePoly p ⟨_,hb i⟩).natDegree + b*(reducePoly p ⟨_,hb j⟩).natDegree := by
  dsimp only
  rw [reduce_normalizedPartition, twoPart_prod u i j a b hij hi hj
    (fun l c => (reducePoly p ⟨_,hb l⟩)^c * reducePoly p (normalizedFactorial p c))]
  · obtain ⟨c,hc,hC⟩ := residue_normalizedFactorial p a
    obtain ⟨d,hd,hD⟩ := residue_normalizedFactorial p b
    rw [hC,hD]
    constructor
    · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hni) (Polynomial.C_ne_zero.mpr hc))
        (mul_ne_zero (pow_ne_zero _ hnj) (Polynomial.C_ne_zero.mpr hd))
    · rw [Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero _ hni) (Polynomial.C_ne_zero.mpr hc))
        (mul_ne_zero (pow_ne_zero _ hnj) (Polynomial.C_ne_zero.mpr hd))]
      rw [Polynomial.natDegree_mul_C_of_isUnit (isUnit_iff_ne_zero.mpr hc),
        Polynomial.natDegree_mul_C_of_isUnit (isUnit_iff_ne_zero.mpr hd)]
      simp only [Polynomial.natDegree_pow]
  · intro l
    have h : normalizedFactorial p 0 = 1 := by
      apply Subtype.ext
      simp [normalizedFactorial]
    simp only [pow_zero, h, map_one, mul_one]

end QuarticFactorial


namespace QuarticFactorial

end QuarticFactorial

namespace QuarticFactorial

noncomputable def quarticPartition (n : ℕ) (l : ℕ →₀ ℕ) : Polynomial ℚ :=
  ∏ j ∈ Icc 1 n, if j ∣ l j then blockWeight j^(l j/j) *
    algebraMap ℚ (Polynomial ℚ) (1/(l j/j).factorial) else 0

lemma quarticPartition_eq (n : ℕ) (l : ℕ →₀ ℕ) (h : ∀ j∈Icc 1 n, j∣l j) :
    quarticPartition n l = partitionWeight (Icc 1 n) (fun j => l j/j) := by
  unfold quarticPartition partitionWeight
  apply Finset.prod_congr rfl
  intro j hj
  simp [h j hj, Polynomial.algebraMap_eq, one_div]

lemma quarticPartition_zero (n : ℕ) (l : ℕ →₀ ℕ) (h : ¬∀ j∈Icc 1 n, j∣l j) :
    quarticPartition n l = 0 := by
  push Not at h
  obtain ⟨j,hj,h⟩ := h
  exact Finset.prod_eq_zero hj (if_neg h)

lemma quarticPartition_multiplicities (n : ℕ) (l : ℕ →₀ ℕ)
    (hl : l ∈ (Icc 1 n).finsuppAntidiag n) (h : ∀ j∈Icc 1 n, j∣l j) :
    (∑ j∈Icc 1 n, j*(l j/j)) = n ∧ ∀ j, j∉Icc 1 n → l j/j=0 := by
  have hsum := (Finset.mem_finsuppAntidiag.mp hl).1
  refine ⟨?_,?_⟩
  · convert hsum using 1
    exact Finset.sum_congr rfl fun j hj => Nat.mul_div_cancel' (h j hj)
  · intro j hj
    have hz : l j=0 := Finsupp.notMem_support_iff.mp fun hmem =>
      hj ((Finset.mem_finsuppAntidiag.mp hl).2 hmem)
    simp [hz]

lemma quarticPartition_inj (n : ℕ) (a b : ℕ →₀ ℕ)
    (ha : a ∈ (Icc 1 n).finsuppAntidiag n) (hb : b ∈ (Icc 1 n).finsuppAntidiag n)
    (had : ∀ j∈Icc 1 n, j∣a j) (hbd : ∀ j∈Icc 1 n, j∣b j)
    (he : (fun j => a j/j) = fun j => b j/j) : a=b := by
  ext j
  by_cases hj : j∈Icc 1 n
  · calc
      a j = j*(a j/j) := (Nat.mul_div_cancel' (had j hj)).symm
      _ = j*(b j/j) := congrArg (j*·) (congrFun he j)
      _ = b j := Nat.mul_div_cancel' (hbd j hj)
  · have hz (l : ℕ →₀ ℕ) (hl : l ∈ (Icc 1 n).finsuppAntidiag n) : l j=0 :=
      Finsupp.notMem_support_iff.mp fun hm => hj ((Finset.mem_finsuppAntidiag.mp hl).2 hm)
    rw [hz a ha,hz b hb]

lemma twoPart_mem (d n a b : ℕ) (hd : 2≤d) (hw : d*a+b=n) :
    (a≠0 → d ∈ Icc 1 n) ∧ (b≠0 → 1 ∈ Icc 1 n) := by
  constructor
  · intro ha
    have hl := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero ha)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro hb
    exact mem_Icc.mpr ⟨le_rfl,by omega⟩

lemma realize_twoPart (d n a b : ℕ) (hd : 2≤d) (hw : d*a+b=n) :
    ∃ l ∈ (Icc 1 n).finsuppAntidiag n,
      (∀ j∈Icc 1 n, j∣l j) ∧ (fun j => l j/j) = twoPart d 1 a b := by
  classical
  obtain ⟨ha,hb⟩ := twoPart_mem d n a b hd hw
  let m := twoPart d 1 a b
  have hs : ∀ j, j*m j≠0 → j∈Icc 1 n := by
    intro j hj
    by_cases h : j=d
    · subst j; apply ha; intro h; simp [m,twoPart,h] at hj
    by_cases h1 : j=1
    · subst j; apply hb; intro hh; simp [m,twoPart,h,hh] at hj
    · simp [m,twoPart,h,h1] at hj
  refine ⟨Finsupp.onFinset (Icc 1 n) (fun j => j*m j) hs, ?_, ?_, ?_⟩
  · apply Finset.mem_finsuppAntidiag.mpr
    refine ⟨?_,Finsupp.support_onFinset_subset⟩
    change (∑ j∈Icc 1 n, j*(twoPart d 1 a b j)) = n
    rw [twoPart_sum (Icc 1 n) d 1 a b (by omega) ha hb (fun j c => j*c) (by simp),one_mul,hw]
  · intro j hj
    exact dvd_mul_right j (m j)
  · funext j
    change (j*m j)/j = m j
    rcases Nat.eq_zero_or_pos j with rfl|h
    · simp [m,twoPart,show 0≠d by omega]
    · rw [Nat.mul_div_cancel_left _ h]

lemma twoPart_pole (p d n a b : ℕ) (hd : 2≤d) (hw : d*a+b=n) :
    partitionPole p (Icc 1 n) (fun j => j/d) (twoPart d 1 a b) =
      a + padicValNat p a.factorial + padicValNat p b.factorial := by
  obtain ⟨ha,hb⟩ := twoPart_mem d n a b hd hw
  unfold partitionPole
  rw [twoPart_sum _ d 1 a b (by omega) ha hb
    (fun j c => (j/d)*c + padicValNat p c.factorial) (by simp)]
  simp [Nat.div_self (by omega : 0<d),Nat.div_eq_of_lt (by omega : 1<d)]

lemma normalized_upper_sum (p d n : ℕ) [Fact p.Prime]
    (hd : 0<d) (hdp : d≤p-1) (hb : ∀ j, 0<j → scaledBlock p (j/d) j ∈ localPolys p)
    (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j k : ℕ, (Q (j+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^4 * (Q j).eval (i : ℚ)) :
    ∃ h : (p : Polynomial ℚ)^(poleBudget p d n)*Q n ∈ localPolys p,
      reducePoly p ⟨_,h⟩ = ∑ l ∈ ((Icc 1 n).finsuppAntidiag n).attach,
        reducePoly p ⟨_,partition_local p d n hd hdp hb l l.property⟩ := by
  let A := ((Icc 1 n).finsuppAntidiag n).attach.sum fun l =>
      (⟨_,partition_local p d n hd hdp hb l l.property⟩ : localPolys p)
  have hA : (A : Polynomial ℚ) = (p : Polynomial ℚ)^(poleBudget p d n)*Q n := by
    change (localPolys p).subtype A = _
    unfold A
    rw [map_sum,quarticExpansion Q h0 hQ n,Finset.mul_sum]
    change (∑ l ∈ ((Icc 1 n).finsuppAntidiag n).attach,
      (p : Polynomial ℚ)^(poleBudget p d n)*quarticPartition n l.val) =
      ∑ l ∈ (Icc 1 n).finsuppAntidiag n,
      (p : Polynomial ℚ)^(poleBudget p d n)*quarticPartition n l
    exact Finset.sum_attach _ (fun l => (p : Polynomial ℚ)^(poleBudget p d n)*quarticPartition n l)
  refine ⟨hA ▸ A.property,?_⟩
  have he : (⟨_,hA ▸ A.property⟩ : localPolys p) = A := Subtype.ext hA.symm
  rw [he]
  exact map_sum _ _ _

end QuarticFactorial

namespace QuarticFactorial

lemma quarticPartition_scaled_residue (p d n : ℕ) [Fact p.Prime]
    (hd : 0<d) (hdp : d≤p-1)
    (hb : ∀ j, 0<j → scaledBlock p (j/d) j ∈ localPolys p)
    (k : ℕ → ℕ) (hk : ∀ j, scaledBlock p (k j) j ∈ localPolys p)
    (l : ℕ →₀ ℕ) (hl : l ∈ (Icc 1 n).finsuppAntidiag n)
    (hgood : ∀ j∈Icc 1 n, j∣l j)
    (hle : partitionPole p (Icc 1 n) k (fun j => l j/j) ≤ poleBudget p d n) :
    reducePoly p ⟨_,partition_local p d n hd hdp hb l hl⟩ =
      if poleBudget p d n = partitionPole p (Icc 1 n) k (fun j => l j/j)
      then reducePoly p (normalizedPartition p (Icc 1 n) k (fun j => l j/j) (fun j _ => hk j))
      else 0 := by
  obtain ⟨h,he⟩ := residue_from_pole p (Icc 1 n) k (fun j => l j/j)
    (fun j _ => hk j) (poleBudget p d n) hle
  have hc : (⟨_,partition_local p d n hd hdp hb l hl⟩ : localPolys p) =
      ⟨_,h⟩ := Subtype.ext (congrArg ((p : Polynomial ℚ)^(poleBudget p d n) * ·)
        (quarticPartition_eq n l hgood))
  exact hc.symm ▸ he

private lemma factorialVal_sum {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι) (w : ι → ℕ) :
    (∑ i∈s, padicValNat p (w i).factorial) ≤ padicValNat p (∑ i∈s,w i).factorial := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (Nat.add_le_add_left ih _).trans (factorialVal_add_le p _ _)

/-- For any partition containing a part of size at least two, its multiplicity factorials
have strictly smaller total binary valuation than the factorial of its weight. -/
theorem dyadic_nontrivial_partition (s : Finset ℕ) (m : ℕ → ℕ)
    (hs : ∀ j∈s, 0<j) (ht : ∃ j : ℕ, j∈s ∧ 2≤j ∧ 0 < m j) :
    (∑ j∈s, padicValNat 2 (m j).factorial) <
      padicValNat 2 (∑ j∈s, j*m j).factorial := by
  obtain ⟨j,hj,hj2,hm⟩ := ht
  refine lt_of_lt_of_le ?_ (factorialVal_sum 2 s (fun j => j*m j))
  apply Finset.sum_lt_sum
  · intro i hi
    exact factorial_valuation_mono 2 (Nat.le_mul_of_pos_left _ (hs i hi))
  · refine ⟨j,hj,?_⟩
    have hval := factorial_valuation_mono 2 (Nat.mul_le_mul_right (m j) hj2)
    rw [padicValNat_factorial_mul] at hval
    omega


end QuarticFactorial


namespace QuarticFactorial

local instance threePrimeWork : Fact (Nat.Prime 3) := ⟨by decide⟩

lemma quartic_denom_at_one_exact (p : ℕ) [Fact p.Prime] (k : ℕ → ℕ)
    (hk1 : k 1=1) (hb : ∀ j, 0<j → scaledBlock p j j ∈ localPolys p)
    (hk : ∀ j, scaledBlock p (k j) j ∈ localPolys p)
    (hunit : reducePoly p ⟨_,hk 1⟩ ≠ 0)
    (hbudget : ∀ (u : Finset ℕ) (m : ℕ → ℕ), (∀ j∈u,0<j) →
      partitionPole p u k m ≤ poleBudget p 1 (∑ j∈u,j*m j))
    (hstrict : ∀ (u : Finset ℕ) (m : ℕ → ℕ), (∀ j∈u,0<j) →
      (∃ j : ℕ, j∈u ∧ 2≤j ∧ 0 < m j) →
      partitionPole p u k m < poleBudget p 1 (∑ j∈u,j*m j))
    (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j n : ℕ, (Q (j+1)).eval (n : ℚ) =
      ∑ i∈Icc 1 n, (i : ℚ)^4*(Q j).eval (i : ℚ)) (n : ℕ) :
    (coeffDen (Q n)).factorization p = poleBudget p 1 n := by
  classical
  by_cases hn : n=0
  · subst n; simp [h0,coeffDen,poleBudget]
  have hs (j : ℕ) (hj : 0<j) : scaledBlock p (j/1) j ∈ localPolys p := by simpa using hb j hj
  have hd : 1≤p-1 := by have := (Fact.out : p.Prime).two_le; omega
  let u := Icc 1 n
  have h1 : 1∈u := mem_Icc.mpr ⟨le_rfl,by omega⟩
  let v : ℕ →₀ ℕ := Finsupp.single 1 n
  have hv : v ∈ u.finsuppAntidiag n := by
    apply Finset.mem_finsuppAntidiag.mpr
    constructor
    · change (∑ j ∈ u, v j) = _
      rw [Finset.sum_eq_single_of_mem 1 h1]
      · simp [v]
      · intro j hj hjn
        simp [v,Finsupp.single_eq_of_ne hjn]
    · intro j hj
      have hj1 : j=1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
      simpa [hj1] using h1
  have hvdiv : ∀ j∈u, j∣v j := by
    intro j hj
    by_cases h : j=1
    · subst j; simp
    · simp [v,Finsupp.single_eq_of_ne h]
  let V : {l // l ∈ u.finsuppAntidiag n} := ⟨v,hv⟩
  obtain ⟨hlocal,hsum⟩ := normalized_upper_sum p 1 n (by decide) hd hs Q h0 hQ
  apply exact_denom_of_nonzero_reduction p _ (Q n) hlocal
  rw [hsum]
  let R (l : {l // l ∈ u.finsuppAntidiag n}) :=
    reducePoly p ⟨_,partition_local p 1 n (by decide) hd hs l l.property⟩
  change (∑ l ∈ (u.finsuppAntidiag n).attach, R l) ≠ 0
  have hu (j : ℕ) (hj : j ∈ u) : 0<j := (mem_Icc.mp hj).1
  have hR (l : {l // l ∈ u.finsuppAntidiag n})
      (hgood : ∀ j ∈ u, j∣l.val j) :
      R l = if poleBudget p 1 n = partitionPole p u k (fun j => l.val j/j) then
        reducePoly p (normalizedPartition p u k (fun j => l.val j/j) (fun j _ => hk j)) else 0 := by
    have hwt := (quarticPartition_multiplicities n l l.property hgood).1
    apply quarticPartition_scaled_residue p 1 n (by decide) hd hs k hk l l.property hgood
    simpa only [u,hwt] using hbudget u (fun j => l.val j/j) hu
  have hpole : partitionPole p u k (fun j => v j/j) = poleBudget p 1 n := by
    unfold partitionPole
    rw [Finset.sum_eq_single_of_mem 1 h1]
    · simp [v,hk1,poleBudget]
    · intro j hj hj1
      simp [v,Finsupp.single_eq_of_ne hj1]
  rw [Finset.sum_eq_single_of_mem V (Finset.mem_attach _ _)]
  · have he := hR V hvdiv
    dsimp only [V] at he
    rw [if_pos hpole.symm] at he
    rw [he,reduce_normalizedPartition,Finset.prod_eq_single_of_mem 1 h1]
    · obtain ⟨z,hz,hC⟩ := residue_normalizedFactorial p n
      simpa [v,hC] using mul_ne_zero (pow_ne_zero n hunit) (Polynomial.C_ne_zero.mpr hz)
    · intro j hj hj1
      have hone : normalizedFactorial p 0=1 := by
        apply Subtype.ext
        simp [normalizedFactorial]
      simp [v,Finsupp.single_eq_of_ne hj1,hone]
  · intro l hl hne
    by_cases hgood : ∀ j∈u, j∣l.val j
    · rw [hR l hgood]
      have ⟨hwt,hsupp⟩ := quarticPartition_multiplicities n l l.property hgood
      have hbigger : ∃ j : ℕ, j∈u ∧ 2≤j ∧ 0 < l.val j/j := by
        by_contra! h
        have hz (j : ℕ) (hj : j∈u) (hj1 : j≠1) : l.val j/j=0 :=
          Nat.eq_zero_of_le_zero (h j hj (by have := hu j hj; omega))
        have hsingle : l.val 1/1=n := by
          change (∑ j ∈ u, j*(l.val j/j)) = n at hwt
          rw [Finset.sum_eq_single_of_mem 1 h1] at hwt
          · simpa using hwt
          · intro j hj hj1
            simp [hz j hj hj1]
        apply hne
        apply Subtype.ext
        apply quarticPartition_inj n l v l.property hv hgood hvdiv
        funext j
        by_cases hj1 : j=1
        · subst j; simpa [v] using hsingle
        · rw [show v j/j=0 by simp [v,Finsupp.single_eq_of_ne hj1]]
          by_cases hj : j∈u
          · exact hz j hj hj1
          · exact hsupp j hj
      have hlt := hstrict u (fun j => l.val j/j) hu hbigger
      change (∑ j ∈ u, j*(l.val j/j)) = n at hwt
      rw [hwt] at hlt
      rw [if_neg hlt.ne']
    · have hz : (⟨_,partition_local p 1 n (by decide) hd hs l l.property⟩ : localPolys p)=0 := by
        apply Subtype.ext
        change (p : Polynomial ℚ)^(poleBudget p 1 n)*quarticPartition n l=0
        rw [quarticPartition_zero n l hgood,mul_zero]
      change reducePoly p ⟨_,partition_local p 1 n (by decide) hd hs l l.property⟩ = 0
      rw [hz,map_zero]

end QuarticFactorial

namespace QuarticFactorial

lemma small_pole_bound (p : ℕ) [Fact p.Prime] (u : Finset ℕ) (k m : ℕ → ℕ)
    (hu : ∀ j∈u,0<j) (hk : ∀ j∈u,k j≤j) :
    partitionPole p u k m ≤ poleBudget p 1 (∑ j∈u,j*m j) := by
  have hp : p.Prime := Fact.out
  have htwo := hp.two_le
  have hle := partition_budget p 1 (by decide) (by omega) u id m hu
  simp only [id_eq,Nat.div_one] at hle
  apply le_trans _ hle
  exact Finset.sum_le_sum fun j hj =>
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (hk j hj)) _

lemma dyadic_quartic_nonzero :
    reducePoly 2 ⟨_,dyadic_quartic_local 1 (by decide)⟩ ≠ 0 := by
  let P : localPolys 2 := ⟨_,dyadic_quartic_local 1 (by decide)⟩
  have hc : (scaledBlock 2 1 1).coeff 4=1 := by
    norm_num [scaledBlock,powerSum,Finset.mul_sum,Finset.sum_range_succ,
      Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
      ←mul_assoc,bernoulli'_zero,bernoulli'_one,bernoulli'_two,Nat.choose]
  intro hz
  have he := congrArg (fun A : Polynomial (residueK 2) => A.coeff 4) hz
  change (reducePoly 2 P).coeff 4 = _ at he
  rw [reducePoly_coeff,Polynomial.coeff_zero] at he
  have hunit := scalar_inverse_residue_nonzero 2 1 (by decide) (inv_local 2 1 (by decide))
  apply hunit
  convert he using 2
  apply Subtype.ext
  simpa [P] using hc.symm

lemma dyadic_quartic_denom (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j n : ℕ, (Q (j+1)).eval (n : ℚ) =
      ∑ i∈Icc 1 n, (i : ℚ)^4*(Q j).eval (i : ℚ)) (n : ℕ) :
    (coeffDen (Q n)).factorization 2 = poleBudget 2 1 n := by
  have hb (j : ℕ) : scaledBlock 2 j j ∈ localPolys 2 := by
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · exact scaledBlock_zero_index _ _
    · exact dyadic_quartic_local j hj
  apply quartic_denom_at_one_exact 2 id rfl dyadic_quartic_local hb dyadic_quartic_nonzero
    (fun u m hu => small_pole_bound 2 u id m hu (by simp)) _ Q h0 hQ n
  intro u m hu hj
  simp only [partitionPole, id_eq, sum_add_distrib, poleBudget, Nat.div_one]
  exact Nat.add_lt_add_left (dyadic_nontrivial_partition u m hu hj) _


end QuarticFactorial

namespace QuarticFactorial

lemma scaledBlock_coeff (p k j i : ℕ) (hi : i<4*j+1) :
    (scaledBlock p k j).coeff (4*j+1-i) =
      (p:ℚ)^k / (j*(4*j+1)) * (bernoulli' i * ((4*j+1).choose i : ℚ)) := by
  unfold scaledBlock powerSum
  simp only [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp only [if_pos rfl, mul_one]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro a ha hai
    have h : 4*j+1-i ≠ 4*j+1-a := by have := mem_range.mp ha; omega
    simp [h,Ne.symm h]
  · exact fun h => False.elim (h (mem_range.mpr hi))

lemma bernoulli_first_pole (p d : ℕ) [Fact p.Prime] (hd : 2*d+1=p) :
    ∃ x : pIntegers p, bernoulli' (p-1) = (x : ℚ) - (p : ℚ)⁻¹ := by
  have hp : p.Prime := Fact.out
  have he : p-1 = 2*d := by omega
  rw [he, bernoulli'_eq_bernoulli]
  simp only [pow_mul, neg_one_sq, one_pow, one_mul]
  obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen d
  set I := (range (2*d+2)).filter (fun q => q.Prime ∧ (q-1) ∣ 2*d) with hI
  have hpI : p ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega),hp,he ▸ dvd_refl (2*d)⟩
  have hs : (∑ q ∈ I.erase p, (q:ℚ)⁻¹) ∈ pIntegers p := by
    apply Subring.sum_mem
    intro q hq
    apply inv_local
    intro h
    exact (mem_erase.mp hq).1 ((Nat.prime_dvd_prime_iff_eq hp
      (mem_filter.mp (mem_of_mem_erase hq)).2.1).mp h).symm
  refine ⟨⟨(z:ℚ)-∑ q ∈ I.erase p, (q:ℚ)⁻¹, Subring.sub_mem _ (intCast_mem _ _) hs⟩,?_⟩
  have hs' := Finset.sum_erase_add I (fun q : ℕ => (1:ℚ)/q) hpI
  change (z:ℚ) = bernoulli (2*d) + ∑ q ∈ I, (1:ℚ)/q at hz
  rw [←hs'] at hz
  simp only [one_div] at hz
  linarith

lemma quartic_exception_one_degree (p d : ℕ) [Fact p.Prime] (hp : 7≤p) (hd : 2*d+1=p) :
    (reducePoly p ⟨_,quartic_exception_one_local p d hp hd⟩).natDegree = p := by
  let A := pIntegers p
  let R := IsLocalRing.residue A
  let T : localPolys p := ⟨_,quartic_exception_one_local p d hp hd⟩
  have hn : ¬p ∣ d*(4*d+1) := by
    rw [(Fact.out : p.Prime).dvd_mul]
    intro h
    rcases h with h|h
    · exact Nat.not_dvd_of_pos_of_lt (by omega : 0<d) (by omega : d<p) h
    · obtain ⟨a,ha⟩ := h
      have ha2 : a≤1 := by
        by_contra! h
        have hm := Nat.mul_le_mul_left p h
        omega
      interval_cases a <;> norm_num at ha <;> omega
  let u : A := ⟨_,inv_local p (d*(4*d+1)) hn⟩
  have hu : R u ≠ 0 := scalar_inverse_residue_nonzero p _ hn _
  have hpR : R (p : A) = 0 := by
    change IsLocalRing.residue A (p : A)=0
    rw [map_natCast, residue_prime_zero]
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro a ha
    by_cases hbig : 4*d+1<a
    · rw [reducePoly_coeff]
      have hdeg := (local_powerScalar_mul p 1 (blockWeight d)).trans (block_degree_bound d)
      rw [←scaledBlock_eq] at hdeg
      have hz : (⟨T.val.coeff a,local_coeff p T.property a⟩ : A) = 0 :=
        Subtype.ext (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hbig))
      exact hz ▸ map_zero R
    let i := 4*d+1-a
    have hi : i < p-1 := by omega
    have hb : bernoulli' i ∈ A := by
      by_cases h : i=0
      · rw [h,bernoulli'_zero]; exact A.one_mem
      exact good_bernoulli p i (by omega) (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h) hi)
    let b : A := ⟨bernoulli' i,hb⟩
    have hc : T.val.coeff a = (((p:A)*u*b*((4*d+1).choose i : A) : A) : ℚ) := by
      rw [←show 4*d+1-i=a by omega]
      change (scaledBlock p 1 d).coeff (4*d+1-i) = _
      rw [scaledBlock_coeff p 1 d i (by omega)]
      simp only [Subring.coe_mul, Subring.coe_natCast, pow_one]
      dsimp [u,b]
      push_cast
      simp only [div_eq_mul_inv]
      ring
    rw [reducePoly_coeff]
    change R ⟨T.val.coeff a,_⟩ = 0
    rw [show (⟨T.val.coeff a,local_coeff p T.property a⟩ : A) =
      (p:A)*u*b*((4*d+1).choose i : A) from Subtype.ext hc]
    simp only [map_mul, hpR, zero_mul]
  · apply Polynomial.le_natDegree_of_ne_zero
    let i := p-1
    let c := (4*d+1).choose i
    obtain ⟨x,hx⟩ := bernoulli_first_pole p d hd
    have hchoose : c ≡ 1 [MOD p] := by
      have hN : 4*d+1 = p+(p-1) := by omega
      have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=4*d+1) (k:=i) (p:=p)
      have hmod : (4*d+1)%p=i := by rw [hN,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : p-1<p)]
      have hi : i < p := by dsimp [i]; omega
      simpa only [hmod,Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi,Nat.choose_self,Nat.choose_zero_right,one_mul] using hl
    have hcd : ¬p ∣ c := by
      intro h
      have he := Nat.modEq_zero_iff_dvd.mpr h
      exact (Fact.out : p.Prime).not_dvd_one (Nat.modEq_zero_iff_dvd.mp (hchoose.symm.trans he))
    have hcu : R (c : A) ≠ 0 := by
      intro hz
      have hval := Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp
        ((IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp hz))
      exact hcd ((Int.padicValuation_lt_one_iff (p:=p) (x:=(c : ℤ))).mp hval |> Int.natCast_dvd_natCast.mp)
    have hc : T.val.coeff p = ((u*((p:A)*x-1)*(c : A) : A) : ℚ) := by
      calc
        T.val.coeff p = T.val.coeff (4*d+1-i) := congrArg (fun n => T.val.coeff n) (by dsimp [i]; omega)
        _ = _ := ?_
      change (scaledBlock p 1 d).coeff (4*d+1-i) = _
      rw [scaledBlock_coeff p 1 d i (by dsimp [i]; omega)]
      change _ / _ * (bernoulli' (p-1) * (c : ℚ)) = _
      rw [hx]
      simp only [Subring.coe_mul, Subring.coe_one, Subring.coe_natCast, pow_one]
      change (p:ℚ)/(d*(4*d+1))*(((x:ℚ)-(p:ℚ)⁻¹)*(c:ℚ)) =
        (((d*(4*d+1):ℕ):ℚ)⁻¹)*((p:ℚ)*(x:ℚ)-1)*(c:ℚ)
      push_cast
      have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      field_simp
    rw [reducePoly_coeff]
    change R ⟨T.val.coeff p,_⟩ ≠ 0
    rw [show (⟨T.val.coeff p,local_coeff p T.property p⟩ : A) =
      u*((p:A)*x-1)*(c : A) from Subtype.ext hc]
    simp only [map_mul,map_sub,map_one,hpR,zero_mul,zero_sub]
    exact mul_ne_zero (mul_ne_zero hu (neg_ne_zero.mpr one_ne_zero)) hcu


end QuarticFactorial

namespace QuarticFactorial

lemma large_one_quartic_block_degrees (p d : ℕ) [Fact p.Prime] (hp : 7≤p) (hd : 4*d+1=p) :
    (reducePoly p ⟨_,odd_quartic_block p d 1 (by omega) hd (by decide)⟩).natDegree = 5 ∧
    (reducePoly p ⟨_,odd_quartic_block p d d (by omega) hd (by omega)⟩).natDegree = 4*d+1 := by
  have hd0 : 0<d := by omega
  constructor
  · have hdiv : 1/d=0 := Nat.div_eq_of_lt (by omega)
    simp only [hdiv]
    exact scaledBlock_degree_exact p 0 1 5 _
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) (by norm_num)
  · simp only [Nat.div_self hd0]
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    apply scaledBlock_degree_exact p 1 d d _ (Nat.not_dvd_of_pos_of_lt hd0 (by omega))
    rw [show 4*(d:ℚ)+1 = p by exact_mod_cast hd,pow_one]
    field_simp

lemma quartic_exception_two_degree (p e : ℕ) [Fact p.Prime] (hp : 7≤p) (he : 4*e+1=3*p) :
    (reducePoly p ⟨_,quartic_exception_two_local p e hp he⟩).natDegree = 3*p := by
  rw [←he]
  apply scaledBlock_degree_exact p 1 e (3*e) _
  · intro h
    rcases (Fact.out : p.Prime).dvd_mul.mp h with h3|hE
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3<p) h3
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega : e<p) hE
  · have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have heq : (e:ℚ) ≠ 0 := by exact_mod_cast (show e≠0 by omega)
    rw [show 4*(e:ℚ)+1=3*p by exact_mod_cast he,pow_one]
    push_cast
    field_simp

local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

def fiveExponent (j : ℕ) : ℕ := if 2≤j then j-1 else j

lemma fiveQuartic_block (j : ℕ) : scaledBlock 5 (fiveExponent j) j ∈ localPolys 5 := by
  unfold fiveExponent
  by_cases hj : 2≤j
  · rw [if_pos hj]
    by_cases h : j=2
    · subst j
      exact crude_block 5 0 2 (by decide) (unscaled_factor 5 2 (by decide) (by decide))
    have hN : 4*j+1 < 5^(j-1) := by
      have hj' : 3≤j := by omega
      induction j,hj' using Nat.le_induction with
      | base => decide
      | succ j hj ih =>
        rw [show j+1-1=(j-1)+1 by omega,pow_succ]
        omega
    have h : j-2+1=j-1 := by omega
    rw [←h]
    exact block_of_small_factors 5 (j-2) j (by omega)
      (by rw [h]; omega) (h ▸ hN)
  · rw [if_neg hj]
    interval_cases j
    · exact scaledBlock_zero_index _ _
    · exact quartic_first_block 5 1 (by decide) (by decide)

lemma five_quartic_denom (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j n : ℕ, (Q (j+1)).eval (n : ℚ) =
      ∑ i∈Icc 1 n, (i : ℚ)^4*(Q j).eval (i : ℚ)) (n : ℕ) :
    (coeffDen (Q n)).factorization 5 = poleBudget 5 1 n := by
  have hb (j : ℕ) (hj : 0<j) : scaledBlock 5 j j ∈ localPolys 5 := by
    simpa only [Nat.div_one] using odd_quartic_block 5 1 j (by decide) (by decide) hj
  have hk (j : ℕ) : fiveExponent j ≤ j := by unfold fiveExponent; split_ifs <;> omega
  have h1 : reducePoly 5 ⟨_,fiveQuartic_block 1⟩ ≠ 0 := by
    have h := scaledBlock_degree_exact 5 1 1 1 (fiveQuartic_block 1) (by decide) (by norm_num)
    intro hz
    change (reducePoly 5 ⟨_,fiveQuartic_block 1⟩).natDegree = 4*1+1 at h
    rw [hz] at h
    simp at h
  apply quartic_denom_at_one_exact 5 fiveExponent (by decide) hb fiveQuartic_block
    h1 (fun u m hu => small_pole_bound 5 u _ m hu (fun j _ => hk j)) _ Q h0 hQ n
  intro u m hu hj
  simp only [partitionPole,sum_add_distrib,poleBudget,Nat.div_one]
  have hs : (∑ j∈u, fiveExponent j*m j) < ∑ j∈u,j*m j := by
    obtain ⟨a,ha,ha2,hma⟩ := hj
    apply Finset.sum_lt_sum
    · intro j hj
      exact Nat.mul_le_mul_right _ (hk j)
    · refine ⟨a,ha,?_⟩
      rw [fiveExponent,if_pos ha2]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hma
  have hv : (∑ j∈u, padicValNat 5 (m j).factorial) ≤
      padicValNat 5 (∑ j∈u,j*m j).factorial := by
    apply le_trans _ (factorialVal_sum 5 u (fun j => j*m j))
    exact Finset.sum_le_sum fun j hj => factorial_valuation_mono 5 (Nat.le_mul_of_pos_left _ (hu j hj))
  exact Nat.add_lt_add_of_lt_of_le hs hv

end QuarticFactorial

namespace QuarticFactorial

local instance threePrimeQuartic : Fact (Nat.Prime 3) := ⟨by decide⟩

def threeExponent (j : ℕ) : ℕ := if 3≤j then j-1 else j

lemma threeQuartic_block (j : ℕ) : scaledBlock 3 (threeExponent j) j ∈ localPolys 3 := by
  unfold threeExponent
  by_cases hj : 3≤j
  · rw [if_pos hj]
    by_cases h : j=3
    · subst j
      apply crude_block 3 1 3 (by decide)
      norm_num
      simpa only [one_div,Nat.cast_ofNat] using inv_local 3 13 (by decide)
    have hN : 4*j+1 < 3^(j-1) := by
      have hj' : 4≤j := by omega
      induction j,hj' using Nat.le_induction with
      | base => decide
      | succ j hj ih =>
        rw [show j+1-1=(j-1)+1 by omega,pow_succ]
        omega
    have h : j-2+1=j-1 := by omega
    rw [←h]
    exact block_of_small_factors 3 (j-2) j (by omega)
      (by rw [h]; omega) (h ▸ hN)
  · rw [if_neg hj]
    interval_cases j
    · exact scaledBlock_zero_index _ _
    · exact crude_block 3 0 1 (by decide) (unscaled_factor 3 1 (by decide) (by decide))
    · apply scaled_block_of_terms
      intro i hi
      apply Subring.mul_mem _ (show (3 : ℚ)^2/(2*(4*2+1)) ∈ pIntegers 3 by
        convert inv_local 3 2 (by decide) using 1; norm_num)
      apply bernoulli_mul_choose 3 9 i (by decide)
      intro hi0 _
      interval_cases i
      · exact False.elim (hi0 rfl)
      all_goals decide

lemma three_block_one_degree : (reducePoly 3 ⟨_,threeQuartic_block 1⟩).natDegree = 3 := by
  let T : localPolys 3 := ⟨_,threeQuartic_block 1⟩
  have hformula : ∀ i < 5, T.val.coeff (5-i) =
      (3:ℚ)/5 * (bernoulli' i * ((5 : ℕ).choose i : ℚ)) := by
    intro i hi
    convert scaledBlock_coeff 3 1 1 i hi using 1 <;> norm_num [T,threeExponent]
  change (reducePoly 3 T).natDegree = 3
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases hn' : 5<n
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((scaledBlock_degree_bound 3 1 1 T.property).trans_lt hn')
    let i := 5-n
    have hi : i≤1 := by omega
    have hC (u : pIntegers 3) (h : T.val.coeff n=((3 : pIntegers 3)*u : pIntegers 3)) :
        (reducePoly 3 T).coeff n=0 := by
      rw [reducePoly_coeff]
      rw [show (⟨T.val.coeff n,local_coeff 3 T.property n⟩ : pIntegers 3) = (3 : pIntegers 3)*u from Subtype.ext h]
      rw [map_mul]
      change IsLocalRing.residue (pIntegers 3) ((3 : ℕ) : pIntegers 3) * IsLocalRing.residue _ u = 0
      rw [map_natCast,residue_prime_zero,zero_mul]
    interval_cases n
    · exact hC ⟨(2:ℚ)⁻¹,inv_local 3 2 (by decide)⟩ (by
        have h := hformula 1 (by decide)
        convert h using 1 <;> norm_num [bernoulli'_one, Nat.choose]
        change (3:ℚ)*(1/2)=3/2
        norm_num)
    · exact hC ⟨(5:ℚ)⁻¹,inv_local 3 5 (by decide)⟩ (by
        have h := hformula 0 (by decide)
        convert h using 1 <;> norm_num [bernoulli'_zero]
        change (3:ℚ)*(1/5)=3/5
        norm_num)
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [reducePoly_coeff]
    rw [show (⟨T.val.coeff 3,local_coeff 3 T.property 3⟩ : pIntegers 3) = 1 from Subtype.ext (by
      have h := hformula 2 (by decide)
      norm_num [bernoulli'_two,Nat.choose] at h
      exact h)]
    simp

lemma three_block_two_degree : (reducePoly 3 ⟨_,threeQuartic_block 2⟩).natDegree = 9 :=
  scaledBlock_degree_exact 3 2 2 2 (threeQuartic_block 2) (by decide) (by norm_num)

end QuarticFactorial

namespace QuarticFactorial

lemma realize_multiplicities (n : ℕ) (m : ℕ → ℕ)
    (hs : ∀ j, j∉Icc 1 n → m j=0) (hw : (∑ j∈Icc 1 n,j*m j)=n) :
    ∃ l ∈ (Icc 1 n).finsuppAntidiag n,
      (∀ j∈Icc 1 n, j∣l j) ∧ (fun j => l j/j) = m := by
  have hs' : ∀ j, j*m j≠0 → j∈Icc 1 n := by
    intro j hj
    by_contra h
    rw [hs j h,mul_zero] at hj
    exact hj rfl
  refine ⟨Finsupp.onFinset (Icc 1 n) (fun j => j*m j) hs', ?_, ?_, ?_⟩
  · exact Finset.mem_finsuppAntidiag.mpr ⟨hw,Finsupp.support_onFinset_subset⟩
  · intro j hj
    exact dvd_mul_right j (m j)
  · funext j
    change (j*m j)/j = m j
    rcases Nat.eq_zero_or_pos j with rfl|h
    · rw [hs 0 (by simp)]
    · rw [Nat.mul_div_cancel_left _ h]

lemma normalized_residue_degree_bound (p : ℕ) [Fact p.Prime] (u : Finset ℕ)
    (k m : ℕ → ℕ) (hk : ∀ j, scaledBlock p (k j) j ∈ localPolys p) :
    (reducePoly p (normalizedPartition p u k m (fun j _ => hk j))).natDegree ≤
      ∑ j∈u,m j*(reducePoly p ⟨_,hk j⟩).natDegree := by
  rw [reduce_normalizedPartition p u k m hk]
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨a,ha,hA⟩ := residue_normalizedFactorial p (m j)
  rw [hA,mul_comm]
  exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le_of_le _ le_rfl)

lemma normalized_residue_degree_exact (p : ℕ) [Fact p.Prime] (u : Finset ℕ)
    (k m : ℕ → ℕ) (hk : ∀ j, scaledBlock p (k j) j ∈ localPolys p)
    (h : ∀ j∈u, m j≠0 → reducePoly p ⟨_,hk j⟩ ≠ 0) :
    let P := reducePoly p (normalizedPartition p u k m (fun j _ => hk j))
    P≠0 ∧ P.natDegree = ∑ j∈u,m j*(reducePoly p ⟨_,hk j⟩).natDegree := by
  dsimp only
  rw [reduce_normalizedPartition p u k m hk]
  have hne (j : ℕ) (hj : j∈u) : (reducePoly p ⟨_,hk j⟩)^(m j) ≠ 0 := by
    rcases eq_or_ne (m j) 0 with hm|hm
    · simp [hm]
    · exact pow_ne_zero _ (h j hj hm)
  constructor
  · apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    obtain ⟨a,ha,hA⟩ := residue_normalizedFactorial p (m j)
    rw [hA]
    exact mul_ne_zero (hne j hj) (Polynomial.C_ne_zero.mpr ha)
  · rw [Polynomial.natDegree_prod _ _ (fun j hj => by
          obtain ⟨a,ha,hA⟩ := residue_normalizedFactorial p (m j)
          rw [hA]; exact mul_ne_zero (hne j hj) (Polynomial.C_ne_zero.mpr ha))]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨a,ha,hA⟩ := residue_normalizedFactorial p (m j)
    rw [hA,Polynomial.natDegree_mul (hne j hj) (Polynomial.C_ne_zero.mpr ha),
      Polynomial.natDegree_C,add_zero,Polynomial.natDegree_pow]

lemma quartic_exact_of_unique_top (p d n : ℕ) [Fact p.Prime]
    (hd : 0<d) (hdp : d≤p-1)
    (k m : ℕ → ℕ) (hk : ∀ j, scaledBlock p (k j) j ∈ localPolys p)
    (hkle : ∀ j, k j≤j/d)
    (hm : ∀ j, j∉Icc 1 n → m j=0) (hw : (∑ j∈Icc 1 n,j*m j)=n)
    (htight : partitionPole p (Icc 1 n) k m = poleBudget p d n)
    (hnz : ∀ j∈Icc 1 n, m j≠0 → reducePoly p ⟨_,hk j⟩ ≠ 0)
    (htop : ∀ a : ℕ → ℕ, (∀ j, j∉Icc 1 n → a j=0) → a≠m →
      (∑ j∈Icc 1 n,j*a j)=n → partitionPole p (Icc 1 n) k a = poleBudget p d n →
      (∑ j∈Icc 1 n,a j*(reducePoly p ⟨_,hk j⟩).natDegree) <
      ∑ j∈Icc 1 n,m j*(reducePoly p ⟨_,hk j⟩).natDegree)
    (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j l : ℕ, (Q (j+1)).eval (l : ℚ) =
      ∑ i ∈ Icc 1 l, (i : ℚ)^4 * (Q j).eval (i : ℚ)) :
    (coeffDen (Q n)).factorization p = poleBudget p d n := by
  classical
  have hb (j : ℕ) (_ : 0<j) := scaledBlock_mono p j (k j) (j/d) (hkle j) (hk j)
  obtain ⟨hQloc,hQsum⟩ := normalized_upper_sum p d n hd hdp hb Q h0 hQ
  apply exact_denom_of_nonzero_reduction p _ (Q n) hQloc
  rw [hQsum]
  let u := Icc 1 n
  let D := ∑ j∈u,m j*(reducePoly p ⟨_,hk j⟩).natDegree
  obtain ⟨v,hv,hvdiv,hvm⟩ := realize_multiplicities n m hm hw
  let V : {l // l ∈ u.finsuppAntidiag n} := ⟨v,hv⟩
  let R (l : {l // l ∈ u.finsuppAntidiag n}) :=
    reducePoly p ⟨_,partition_local p d n hd hdp hb l l.property⟩
  have hR (l : {l // l ∈ u.finsuppAntidiag n})
      (hgood : ∀ j∈u, j∣l.val j) :
      R l = if poleBudget p d n = partitionPole p u k (fun j => l.val j/j)
        then reducePoly p (normalizedPartition p u k (fun j => l.val j/j) (fun j _ => hk j))
        else 0 := by
    have hwt := (quarticPartition_multiplicities n l l.property hgood).1
    apply quarticPartition_scaled_residue p d n hd hdp hb k hk l l.property hgood
    unfold partitionPole
    apply le_trans _ (hwt ▸ partition_budget p d hd hdp u id (fun j => l.val j/j) (fun j hj => (mem_Icc.mp hj).1))
    exact Finset.sum_le_sum fun j hj => Nat.add_le_add_right (Nat.mul_le_mul_right _ (hkle j)) _
  have hV : (R V).coeff D ≠ 0 := by
    have h' := hR V hvdiv
    dsimp only [V] at h'
    rw [hvm,if_pos htight.symm] at h'
    obtain ⟨hne,hdeg⟩ := normalized_residue_degree_exact p u k m hk hnz
    change (R V).coeff (∑ j∈u,m j*(reducePoly p ⟨_,hk j⟩).natDegree) ≠ 0
    rw [h',←hdeg,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne
  suffices hcoeff : (∑ l∈u.finsuppAntidiag n |>.attach, R l).coeff D ≠ 0 by
    intro hz
    apply hcoeff
    simpa only [R,Polynomial.coeff_zero] using congrArg (fun P : Polynomial (residueK p) => P.coeff D) hz
  simp only [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem V (Finset.mem_attach _ _)]; exact hV
  intro l hl hne
  by_cases hgood : ∀ j∈u, j∣l.val j
  · rw [hR l hgood]
    split_ifs with he
    · have ⟨hwt,hs⟩ := quarticPartition_multiplicities n l l.property hgood
      have hne' : (fun j => l.val j/j) ≠ m := by
        intro h
        exact hne (Subtype.ext (quarticPartition_inj n l v l.property hv hgood hvdiv (h.trans hvm.symm)))
      exact Polynomial.coeff_eq_zero_of_natDegree_lt ((normalized_residue_degree_bound p u k _ hk).trans_lt
        (htop _ hs hne' hwt he.symm))
    · exact Polynomial.coeff_zero D
  · have hz : (⟨_,partition_local p d n hd hdp hb l l.property⟩ : localPolys p)=0 := by
      apply Subtype.ext
      change (p : Polynomial ℚ)^(poleBudget p d n)*quarticPartition n l=0
      rw [quarticPartition_zero n l hgood,mul_zero]
    change (reducePoly p ⟨_,partition_local p d n hd hdp hb l l.property⟩).coeff D = 0
    rw [hz,map_zero,Polynomial.coeff_zero]

end QuarticFactorial

namespace QuarticFactorial

theorem one_mod_four_quartic_denom (p d : ℕ) [Fact p.Prime] (hp : 7≤p)
    (hd : 4*d+1=p)
    (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j k : ℕ, (Q (j+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^4 * (Q j).eval (i : ℚ)) (n : ℕ) :
    (coeffDen (Q n)).factorization p = poleBudget p d n := by
  classical
  have hd2 : 2≤d := by omega
  have hd0 : 0<d := by omega
  have hdp : d≤p-1 := by omega
  have hb (j : ℕ) (hj : 0<j) := odd_quartic_block p d j (by omega) hd hj
  let k := fun j => j/d
  have hk (j : ℕ) : scaledBlock p (k j) j ∈ localPolys p := by
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · exact scaledBlock_zero_index _ _
    · exact hb j hj
  obtain ⟨hQloc,hQsum⟩ := normalized_upper_sum p d n hd0 hdp hb Q h0 hQ
  apply exact_denom_of_nonzero_reduction p _ (Q n) hQloc
  rw [hQsum]
  let s := Nat.find (tight_twoPart_exists p d n hd0 hdp)
  let t := n-d*s
  let D := 4*n+s+t
  have hspec : s≤n/d ∧ s + padicValNat p s.factorial + padicValNat p t.factorial =
      poleBudget p d n := Nat.find_spec (tight_twoPart_exists p d n hd0 hdp)
  have hwt : d*s+t=n := Nat.add_sub_of_le (by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hd0).mp hspec.1)
  obtain ⟨v,hv,hvdiv,hvm⟩ := realize_twoPart d n s t hd2 hwt
  let V : {l // l ∈ (Icc 1 n).finsuppAntidiag n} := ⟨v,hv⟩
  let R (l : {l // l ∈ (Icc 1 n).finsuppAntidiag n}) :=
    reducePoly p ⟨_,partition_local p d n hd0 hdp hb l l.property⟩
  have hR (l : {l // l ∈ (Icc 1 n).finsuppAntidiag n})
      (hgood : ∀ j∈Icc 1 n, j∣l.val j) :
      R l = if poleBudget p d n = partitionPole p (Icc 1 n) k (fun j => l.val j/j)
        then reducePoly p (normalizedPartition p (Icc 1 n) k (fun j => l.val j/j) (fun j _ => hk j))
        else 0 := by
    have hwt := (quarticPartition_multiplicities n l l.property hgood).1
    apply quarticPartition_scaled_residue p d n hd0 hdp hb k hk l l.property hgood
    simpa only [partitionPole,k,id_eq,hwt] using
      partition_budget p d hd0 hdp (Icc 1 n) id (fun j => l.val j/j) (fun j hj => (mem_Icc.mp hj).1)
  have htop : (R V).coeff D ≠ 0 := by
    have hspec' := (twoPart_pole p d n s t hd2 hwt).trans hspec.2
    have hRV := hR V hvdiv
    change R V = _ at hRV
    dsimp only [V] at hRV
    rw [hvm] at hRV
    change partitionPole p (Icc 1 n) k (twoPart d 1 s t) = poleBudget p d n at hspec'
    rw [if_pos hspec'.symm] at hRV
    obtain ⟨hs,ht⟩ := twoPart_mem d n s t hd2 hwt
    obtain ⟨h1,hdg⟩ := large_one_quartic_block_degrees p d hp hd
    change (reducePoly p ⟨_,hk 1⟩).natDegree = 5 at h1
    change (reducePoly p ⟨_,hk d⟩).natDegree = 4*d+1 at hdg
    have hn1 : reducePoly p ⟨_,hk 1⟩ ≠ 0 := by intro hz; simp [hz] at h1
    have hnd : reducePoly p ⟨_,hk d⟩ ≠ 0 := by intro hz; simp [hz] at hdg
    obtain ⟨hne,hdeg⟩ := twoPart_residue_degree p (Icc 1 n) k hk d 1 s t (by omega) hs ht hnd hn1
    rw [hdg,h1] at hdeg
    have hD : s*(4*d+1)+t*5 = D := by
      dsimp [D]
      rw [←hwt]
      ring
    rw [hD] at hdeg
    rw [hRV,←hdeg,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne
  suffices hcoeff : (∑ l ∈ ((Icc 1 n).finsuppAntidiag n).attach, R l).coeff D ≠ 0 by
    intro hz
    apply hcoeff
    simpa only [R,Polynomial.coeff_zero] using congrArg (fun P : Polynomial (residueK p) => P.coeff D) hz
  simp only [Polynomial.finsetSum_coeff]
  change (∑ l∈((Icc 1 n).finsuppAntidiag n).attach, (R l).coeff D) ≠ 0
  rw [Finset.sum_eq_single_of_mem V (Finset.mem_attach _ _)]; exact htop
  intro l hl hne
  by_cases hgood : ∀ j∈Icc 1 n, j∣l.val j
  · rw [hR l hgood]
    split_ifs with he
    · have ⟨hn,hsupp⟩ := quarticPartition_multiplicities n l l.property hgood
      rcases large_prime_degree_isolation p d n hd2 hdp (Icc 1 n) (fun j => l.val j/j)
          hsupp (fun j hj => (mem_Icc.mp hj).1) hn he.symm with hcanon | hlt
      · exact False.elim (hne (Subtype.ext (quarticPartition_inj n l v l.property hv hgood hvdiv (hcanon.trans hvm.symm))))
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine lt_of_le_of_lt ((reducePoly_degree_bound p _).trans ?_) hlt
        rw [normalizedPartition_eq]
        exact local_powerScalar_mul _ _ _
    · simp
  · have hr : (⟨_,partition_local p d n hd0 hdp hb l l.property⟩ : localPolys p)=0 := by
      apply Subtype.ext
      change (p : Polynomial ℚ)^(poleBudget p d n)*quarticPartition n l=0
      rw [quarticPartition_zero n l hgood,mul_zero]
    change (reducePoly p ⟨_,partition_local p d n hd0 hdp hb l l.property⟩).coeff D = 0
    rw [hr,map_zero,Polynomial.coeff_zero]

end QuarticFactorial

namespace QuarticFactorial

lemma tight_support_le (p d n : ℕ) [Fact p.Prime] (hd : 0<d) (hdp : d≤p-1)
    (u : Finset ℕ) (k m : ℕ → ℕ) (hpos : ∀ j∈u,0<j) (hk : ∀ j∈u,k j≤j/d)
    (hw : ∑ j∈u,j*m j=n) (ht : partitionPole p u k m=poleBudget p d n)
    {j : ℕ} (hj : j∈u) (hlt : k j<j/d) : m j=0 := by
  by_contra h
  have hsum : partitionPole p u k m < partitionPole p u (fun t=>t/d) m := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hk i hi)) _
    · exact ⟨j,hj,Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hlt (Nat.pos_of_ne_zero h)) _⟩
  have hle := partition_budget p d hd hdp u id m hpos
  change partitionPole p u (fun t=>t/d) m ≤ poleBudget p d (∑ j∈u,j*m j) at hle
  rw [hw] at hle
  omega

private lemma degree_of_two_supported (u : Finset ℕ) (a b : ℕ) (hab : a≠b)
    (m : ℕ → ℕ) (hm : ∀ j, j∉u → m j=0)
    (hz : ∀ j∈u, j≠a → j≠b → m j=0) : m = twoPart a b (m a) (m b) := by
  funext j
  unfold twoPart
  split_ifs with h1 h2
  · rw [h1]
  · rw [h2]
  · by_cases hj : j∈u
    · exact hz j hj h1 h2
    · exact hm j hj

local instance threePrimeExact : Fact (Nat.Prime 3) := ⟨by decide⟩

def tightTwos (n b : ℕ) : Prop :=
  b≤n/2 ∧ padicValNat 3 b.factorial+padicValNat 3 (n-2*b).factorial = padicValNat 3 n.factorial

lemma ternary_quartic_denom (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j k : ℕ, (Q (j+1)).eval (k : ℚ) =
      ∑ i∈Icc 1 k, (i : ℚ)^4*(Q j).eval (i : ℚ)) (n : ℕ) :
    (coeffDen (Q n)).factorization 3 = poleBudget 3 1 n := by
  classical
  have hzero : tightTwos n 0 := by simp [tightTwos]
  let b := Nat.findGreatest (tightTwos n) (n/2)
  let a := n-2*b
  have hb : tightTwos n b := Nat.findGreatest_spec (Nat.zero_le _) hzero
  have hwt : 2*b+a=n := by
    have h := (Nat.le_div_iff_mul_le (by decide : 0<2)).1 hb.1
    dsimp [a]; omega
  obtain ⟨hbmem,hamem⟩ := twoPart_mem 2 n b a (by decide) hwt
  let m := twoPart 2 1 b a
  let u := Icc 1 n
  have hm (j : ℕ) (hj : j∉u) : m j=0 := by
    by_cases h : j=2
    · subst j; simp [m,twoPart,show b=0 by by_contra h; exact hj (hbmem h)]
    by_cases h' : j=1
    · subst j; simp [m,twoPart,show a=0 by by_contra h; exact hj (hamem h)]
    · simp [m,twoPart,h,h']
  have hk (j : ℕ) : threeExponent j≤j/1 := by
    unfold threeExponent
    simp only [Nat.div_one]
    split_ifs <;> omega
  have hsum (D : ℕ → ℕ) (b' a' : ℕ) (hb' : b'≠0 → 2∈u) (ha' : a'≠0 → 1∈u) :
      ∑ j∈u,twoPart 2 1 b' a' j*D j = b'*D 2 + a'*D 1 :=
    twoPart_sum u 2 1 b' a' (by decide) hb' ha' (fun j c=>c*D j) (by simp)
  have hpole (b' a' : ℕ) (hb' : b'≠0 → 2∈u) (ha' : a'≠0 → 1∈u) :
      partitionPole 3 u threeExponent (twoPart 2 1 b' a') =
        (2*b'+a')+(padicValNat 3 b'.factorial+padicValNat 3 a'.factorial) := by
    unfold partitionPole
    rw [twoPart_sum _ 2 1 b' a' (by decide) hb' ha'
      (fun j c=>threeExponent j*c+padicValNat 3 c.factorial) (by simp)]
    norm_num [threeExponent]
    omega
  have hnz (j : ℕ) (hj : j∈u) (h : m j≠0) : reducePoly 3 ⟨_,threeQuartic_block j⟩ ≠ 0 := by
    by_cases h1 : j=1
    · subst j; intro hz; have h' := three_block_one_degree; rw [hz] at h'; simp at h'
    by_cases h2 : j=2
    · subst j; intro hz; have h' := three_block_two_degree; rw [hz] at h'; simp at h'
    · exact False.elim (h (by simp [m,twoPart,h1,h2]))
  refine quartic_exact_of_unique_top 3 1 n (by decide) (by decide) threeExponent m threeQuartic_block
    hk hm ?_ ?_ hnz ?_ Q h0 hQ
  · change ∑ j∈u,j*(twoPart 2 1 b a j)=n
    rw [twoPart_sum _ 2 1 b a (by decide) hbmem hamem (fun j c=>j*c) (by simp),one_mul,hwt]
  · change partitionPole 3 u threeExponent (twoPart 2 1 b a)=_
    have h := hb.2
    change padicValNat 3 b.factorial+padicValNat 3 a.factorial = padicValNat 3 n.factorial at h
    rw [hpole b a hbmem hamem,hwt,h,poleBudget,Nat.div_one]
  intro m' hm' hne hw' ht'
  have hz : ∀ j∈u, j≠2 → j≠1 → m' j=0 := by
    intro j hj h2 h1
    have hj3 : 3≤j := by have := (mem_Icc.mp hj).1; omega
    apply tight_support_le 3 1 n (by decide) (by decide) u threeExponent m'
      (fun j hj=> (mem_Icc.mp hj).1) (fun j _=>hk j) hw' ht' hj
    rw [Nat.div_one,threeExponent,if_pos hj3]
    omega
  let b' := m' 2
  let a' := m' 1
  have he : m'=twoPart 2 1 b' a' := degree_of_two_supported u 2 1 (by decide) m' hm' hz
  have hb' : b'≠0 → 2∈u := fun h => by by_contra hn; exact h (hm' _ hn)
  have ha' : a'≠0 → 1∈u := fun h => by by_contra hn; exact h (hm' _ hn)
  rw [he,twoPart_sum _ 2 1 b' a' (by decide) hb' ha' (fun j c=>j*c) (by simp),one_mul] at hw'
  rw [he,hpole b' a' hb' ha',hw',poleBudget,Nat.div_one] at ht'
  have ht'' : tightTwos n b' := ⟨(Nat.le_div_iff_mul_le (by decide : 0<2)).2 (by omega), by
    have he' : n-2*b'=a' := by omega
    rw [he']; omega⟩
  have hle : b'≤b := Nat.le_findGreatest ht''.1 ht''
  have hlt : b'<b := by
    by_contra! h
    have heq : b'=b := by omega
    have heq' : a'=a := by rw [heq] at hw'; omega
    apply hne
    rw [he,heq,heq']
  change (∑ j∈u,m' j*(reducePoly 3 ⟨_,threeQuartic_block j⟩).natDegree) <
    ∑ j∈u,twoPart 2 1 b a j*(reducePoly 3 ⟨_,threeQuartic_block j⟩).natDegree
  rw [he,hsum _ b' a' hb' ha',hsum _ b a hbmem hamem,three_block_one_degree,three_block_two_degree]
  omega

end QuarticFactorial

namespace QuarticFactorial

lemma residueExponent_le (d e j : ℕ) (hd : 0<d) (he : d≤e) : residueExponent d e j≤j/d := by
  unfold residueExponent
  split_ifs with h h'
  · rcases h with rfl|rfl
    · simp [Nat.div_self hd]
    · exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
  · exact Nat.zero_le _
  · exact Nat.sub_le _ _

lemma residueExponent_strict (d e j : ℕ) (hd : 0<d)
    (hj : d≤j) (hjd : j≠d) (hje : j≠e) : residueExponent d e j < j/d := by
  have hdiv : 0<j/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  unfold residueExponent
  rw [if_neg (by omega : ¬(j=d ∨ j=e))]
  split_ifs <;> omega

lemma tight_replacement_count (p d n : ℕ) [Fact p.Prime]
    (hd : 0<d) (hdp : 2*d≤p-1) (u : Finset ℕ) (m : ℕ → ℕ)
    (hpos : ∀ j∈u,0<j) (hn : ∑ j∈u,j*m j=n)
    (ht : partitionPole p u (fun j=>j/d) m=poleBudget p d n) :
    (∑ j∈u,(j/d)*m j)=n/d := by
  let a := ∑ j∈u,(j/d)*m j
  let b := ∑ j∈u,(j%d)*m j
  let q := n/d
  have hwt : d*a+b=n := by rw [←hn]; exact replacement_weight u d m
  have ha : a≤q := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
  have hfact := replacement_pole_tight p d n hd (by omega) u m hpos hn ht
  change a + padicValNat p a.factorial + padicValNat p b.factorial = q + padicValNat p q.factorial at hfact
  change a=q
  by_contra hne
  have hpos' : 0<q-a := by omega
  have hr := Nat.mod_add_div n d
  have hrlt := Nat.mod_lt n hd
  have hblt : b < (p-1)*(q-a) := by
    have hb : b=d*(q-a)+n%d := by
      rw [Nat.mul_sub]
      change n%d+d*q=n at hr
      have hm := Nat.mul_le_mul_left d ha
      omega
    have hbound := Nat.mul_le_mul_right (q-a) hdp
    have hmono := Nat.le_mul_of_pos_right d hpos'
    have htwice : 2*(d*(q-a)) ≤ (p-1)*(q-a) := by simpa only [mul_assoc] using hbound
    omega
  have hbval : padicValNat p b.factorial < q-a := by
    rcases Nat.eq_zero_or_pos b with hb0|hb'
    · rw [hb0,Nat.factorial_zero,padicValNat.one]; exact hpos'
    by_contra! h
    have hlow := Nat.mul_le_mul_left (p-1) h
    have hv := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hb'.ne'
    exact (not_lt_of_ge hlow) (lt_trans hv hblt)
  have hav := factorial_valuation_mono p ha
  omega

lemma sum_split_one (u : Finset ℕ) (m : ℕ → ℕ) (a : ℕ) (h : a∉u → m a=0)
    (f : ℕ → ℕ → ℕ) (hz : ∀ j,f j 0=0) :
    (∑ j∈u,f j (m j)) = f a (m a)+(∑ j∈u.erase a,f j (m j)) := by
  classical
  by_cases ha : a∈u
  · rw [add_comm,Finset.sum_erase_add _ _ ha]
  · simp [Finset.erase_eq_of_notMem ha,h ha,hz]

lemma sum_split_two (u : Finset ℕ) (m : ℕ → ℕ) (a b : ℕ) (hab : a≠b)
    (h : ∀ j, j∉u → m j=0) (f : ℕ → ℕ → ℕ) (hz : ∀ j,f j 0=0) :
    (∑ j∈u,f j (m j)) = f a (m a)+f b (m b)+(∑ j∈(u.erase a).erase b,f j (m j)) := by
  rw [sum_split_one u m a (h a) f hz,
    sum_split_one (u.erase a) m b (fun hb => h b (by simpa [Finset.mem_erase,Ne.symm hab] using hb)) f hz]
  omega

lemma exception_support (p d e n : ℕ) [Fact p.Prime] (hp : 7≤p)
    (hd : 2*d+1=p) (he : 4*e+1=3*p)
    (m : ℕ → ℕ) (hm : ∀ j, j∉Icc 1 n → m j=0)
    (hw : ∑ j∈Icc 1 n,j*m j=n)
    (ht : partitionPole p (Icc 1 n) (residueExponent d e) m=poleBudget p d n) :
    (∀ j, d≤j → j≠d → j≠e → m j=0) ∧ m d+m e=n/d := by
  let u := Icc 1 n
  let k := residueExponent d e
  have hk (j : ℕ) : k j≤j/d := residueExponent_le d e j (by omega) (by omega)
  have hz (j : ℕ) (hj : d≤j) (hjd : j≠d) (hje : j≠e) : m j=0 := by
    by_cases h : j∈u
    · exact tight_support_le p d n (by omega) (by omega) u k m
        (fun l hl => (mem_Icc.mp hl).1) (fun l _=>hk l) hw ht h
        (residueExponent_strict d e j (by omega) hj hjd hje)
    · exact hm j h
  refine ⟨hz,?_⟩
  have ht' : partitionPole p u (fun j=>j/d) m = poleBudget p d n := by
    rw [←ht]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hjd : j=d
    · subst j; simp [k,residueExponent,Nat.div_self (by omega : 0<d)]
    by_cases hje : j=e
    · subst j
      have hdiv : e/d=1 := (Nat.div_eq_iff (by omega : 0<d)).mpr (by constructor <;> omega)
      simp [k,residueExponent,hdiv]
    by_cases hsmall : j<d
    · simp [k,residueExponent,hjd,hje,show j<2*d by omega,Nat.div_eq_of_lt hsmall]
    · simp [hz j (by omega) hjd hje]
  have hc := tight_replacement_count p d n (by omega) (by omega) u m
    (fun j hj => (mem_Icc.mp hj).1) hw ht'
  rw [sum_split_two u m d e (by omega) hm (fun j c=>(j/d)*c) (by simp)] at hc
  have hs : (∑ j∈(u.erase d).erase e, (j/d)*m j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    by_cases h : j<d
    · simp [Nat.div_eq_of_lt h]
    · simp [hz j (by omega) (mem_erase.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1]
  have hdiv : e/d=1 := (Nat.div_eq_iff (by omega : 0<d)).mpr (by constructor <;> omega)
  simpa [hs,Nat.div_self (by omega : 0<d),hdiv] using hc

end QuarticFactorial

namespace QuarticFactorial

lemma exception_compress (p d e n : ℕ) [Fact p.Prime] (hp : 7≤p)
    (hd : 2*d+1=p) (he : 4*e+1=3*p)
    (m : ℕ → ℕ) (hm : ∀ j, j∉Icc 1 n → m j=0)
    (hw : ∑ j∈Icc 1 n,j*m j=n)
    (ht : partitionPole p (Icc 1 n) (residueExponent d e) m=poleBudget p d n) :
    let u := ((Icc 1 n).erase d).erase e
    let w := ∑ j∈u,j*m j
    m d+m e=n/d ∧ d*m d+e*m e+w=n ∧
      padicValNat p (m d).factorial+padicValNat p (m e).factorial=padicValNat p (n/d).factorial ∧
      ∀ j∈u, m j≠0 → j<d := by
  let u := ((Icc 1 n).erase d).erase e
  let w := ∑ j∈u,j*m j
  obtain ⟨hs,hcount⟩ := exception_support p d e n hp hd he m hm hw ht
  have hw' := (sum_split_two (Icc 1 n) m d e (by omega) hm (fun j c=>j*c) (by simp)).symm.trans hw
  change d*m d+e*m e+w=n at hw'
  have hsmall : ∀ j∈u, m j≠0 → j<d := by
    intro j hj hn
    by_contra! h
    exact hn (hs j h (mem_erase.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1)
  have hwlt : w<d := by
    have hdiv := Nat.mod_add_div n d
    have hr := Nat.mod_lt n (by omega : 0<d)
    rw [←hcount,mul_add] at hdiv
    have hm' := Nat.mul_le_mul_right (m e) (show d≤e by omega)
    omega
  have hv : (∑ j∈u, (residueExponent d e j*m j + padicValNat p (m j).factorial))=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hm0 : m j=0
    · simp [hm0]
    have hl := hsmall j hj hm0
    have hpos := (mem_Icc.mp (mem_of_mem_erase (mem_of_mem_erase hj))).1
    have hsummand : j*m j ≤ ∑ t∈u,t*m t := Finset.single_le_sum (f:=fun t=>t*m t) (fun _ _=>Nat.zero_le _) hj
    have hmle : m j≤w := (Nat.le_mul_of_pos_left _ hpos).trans hsummand
    have hval := padicValNat.eq_zero_of_not_dvd (fun h : p∣(m j).factorial =>
      (not_le.mpr (by omega : m j<p)) ((Fact.out : p.Prime).dvd_factorial.mp h))
    simp [residueExponent, show j≠d by omega, show j≠e by omega, show j<2*d by omega,hval]
  unfold partitionPole at ht
  rw [sum_split_two _ m d e (by omega) hm
    (fun j c=>residueExponent d e j*c + padicValNat p c.factorial) (by simp)] at ht
  change _ + _ + (∑ j∈u, (residueExponent d e j*m j + padicValNat p (m j).factorial)) = _ at ht
  have hkd : residueExponent d e d=1 := if_pos (Or.inl rfl)
  have hke : residueExponent d e e=1 := if_pos (Or.inr rfl)
  rw [hkd,hke,hv] at ht
  simp only [one_mul,add_zero,poleBudget] at ht
  refine ⟨hcount,hw',?_,hsmall⟩
  omega

def threePart (d e a b c j : ℕ) : ℕ :=
  if j=d then a else if j=e then b else if j=1 then c else 0

lemma threePart_support (d e a b c n : ℕ) (hd : 1<d) (he : d<e)
    (hw : d*a+e*b+c=n) : ∀ j, j∉Icc 1 n → threePart d e a b c j=0 := by
  intro j hj
  unfold threePart
  split_ifs with h1 h2 h3
  · by_contra ha
    have h := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero ha)
    exact hj (mem_Icc.mpr (by omega))
  · by_contra hb
    have h := Nat.le_mul_of_pos_right e (Nat.pos_of_ne_zero hb)
    exact hj (mem_Icc.mpr (by omega))
  · by_contra hc
    exact hj (mem_Icc.mpr (by omega))
  · rfl

lemma threePart_sum (d e a b c n : ℕ) (hd : 1<d) (he : d<e) (hw : d*a+e*b+c=n)
    (f : ℕ → ℕ → ℕ) (hz : ∀ j,f j 0=0) :
    (∑ j∈Icc 1 n,f j (threePart d e a b c j)) = f d a+f e b+f 1 c := by
  classical
  let u := Icc 1 n
  let m := threePart d e a b c
  have hm := threePart_support d e a b c n hd he hw
  rw [sum_split_two u m d e (by omega) hm f hz]
  have h1m : 1∉(u.erase d).erase e → m 1=0 := by
    intro h
    apply hm
    intro hh
    exact h (mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hh⟩⟩)
  rw [sum_split_one _ m 1 h1m f hz]
  have hzero : (∑ j∈((u.erase d).erase e).erase 1,f j (m j))=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have h1 := mem_erase.mp hj
    have h2 := mem_erase.mp h1.2
    have h3 := mem_erase.mp h2.2
    simp [m,threePart,h1.1,h2.1,h3.1,hz]
  rw [hzero,add_zero]
  simp [m,threePart,show e≠d by omega,show 1≠d by omega,show 1≠e by omega,add_assoc]

lemma exception_residual_degree (p d e n : ℕ) [Fact p.Prime] (hp : 7≤p) (hp4 : p%4=3)
    (hd : 2*d+1=p) (he : 4*e+1=3*p)
    (hk : ∀ j, scaledBlock p (residueExponent d e j) j ∈ localPolys p)
    (m : ℕ → ℕ) (hm : ∀ j, j∉Icc 1 n → m j=0)
    (hsmall : ∀ j∈((Icc 1 n).erase d).erase e, m j≠0 → j<d) :
    let u := ((Icc 1 n).erase d).erase e
    let w := ∑ j∈u,j*m j
    let D := fun j => (reducePoly p ⟨_,hk j⟩).natDegree
    (∑ j∈Icc 1 n,m j*D j) ≤ m d*p+m e*(3*p)+5*w ∧
      ((∃ j∈u, j≠1 ∧ m j≠0) → (∑ j∈Icc 1 n,m j*D j) < m d*p+m e*(3*p)+5*w) := by
  let u := ((Icc 1 n).erase d).erase e
  let w := ∑ j∈u,j*m j
  let D := fun j => (reducePoly p ⟨_,hk j⟩).natDegree
  have hd' : D d=p := by simpa [D,residueExponent] using quartic_exception_one_degree p d hp hd
  have he' : D e=3*p := by simpa [D,residueExponent] using quartic_exception_two_degree p e hp he
  have hs : (∑ j∈Icc 1 n,m j*D j)=m d*p+m e*(3*p)+(∑ j∈u,m j*D j) := by
    rw [sum_split_two _ m d e (by omega) hm (fun j c=>c*D j) (by simp),hd',he']
  have hb (j : ℕ) (hj : j∈u) : m j*D j≤5*(j*m j) := by
    have hp := (mem_Icc.mp (mem_of_mem_erase (mem_of_mem_erase hj))).1
    have ha := scaledBlock_degree_bound p (residueExponent d e j) j (hk j)
    change D j≤4*j+1 at ha
    rw [show 5*(j*m j)=m j*(5*j) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  change (∑ j∈Icc 1 n,m j*D j) ≤ _ ∧ _
  rw [hs]
  constructor
  · exact Nat.add_le_add_left (by simpa only [w,Finset.mul_sum] using Finset.sum_le_sum hb) _
  · intro ⟨j,hj,hj1,hmj⟩
    apply Nat.add_lt_add_left
    rw [show 5*w=∑ j∈u,5*(j*m j) by simp [w,Finset.mul_sum]]
    apply Finset.sum_lt_sum hb
    refine ⟨j,hj,?_⟩
    have hp := (mem_Icc.mp (mem_of_mem_erase (mem_of_mem_erase hj))).1
    have ha := scaledBlock_degree_bound p (residueExponent d e j) j (hk j)
    change D j≤4*j+1 at ha
    rw [show 5*(j*m j)=m j*(5*j) by ring]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pos_of_ne_zero hmj)

end QuarticFactorial

namespace QuarticFactorial

private lemma exception_weight_gap (d e q n b B w W : ℕ)
    (hd : 2*d+1 < 4*e+1) (he : 4*e+1=3*(2*d+1))
    (hb : b≤B) (hB : B≤q) (hw : d*(q-b)+e*b+w=n)
    (hW : d*(q-B)+e*B+W=n) :
    (q-b)*(2*d+1)+b*(3*(2*d+1))+5*w ≤
    (q-B)*(2*d+1)+B*(3*(2*d+1))+5*W := by
  have hbd : b≤q := hb.trans hB
  have hdiff : 5*e < 5*d+2*(2*d+1) := by omega
  have hdiff' := Nat.mul_le_mul_right (B-b) (Nat.le_of_lt hdiff)
  zify [hbd,hB,hb] at hw hW hdiff' ⊢
  nlinarith

private lemma exception_weight_gap_strict (d e q n b B w W : ℕ)
    (he : 4*e+1=3*(2*d+1)) (hb : b<B) (hB : B≤q)
    (hw : d*(q-b)+e*b+w=n) (hW : d*(q-B)+e*B+W=n) :
    (q-b)*(2*d+1)+b*(3*(2*d+1))+5*w <
    (q-B)*(2*d+1)+B*(3*(2*d+1))+5*W := by
  have hbd : b≤q := hb.le.trans hB
  have hdiff : 5*e < 5*d+2*(2*d+1) := by omega
  have hdiff' := Nat.mul_lt_mul_of_pos_right hdiff (show 0<B-b by omega)
  zify [hbd,hB,hb.le] at hw hW hdiff' ⊢
  nlinarith

lemma three_mod_four_quartic_denom (p d e : ℕ) [Fact p.Prime] (hp : 7≤p)
    (hp4 : p%4=3) (hd : 2*d+1=p) (he : 4*e+1=3*p)
    (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j k : ℕ, (Q (j+1)).eval (k : ℚ) =
      ∑ i∈Icc 1 k, (i : ℚ)^4*(Q j).eval (i : ℚ)) (n : ℕ) :
    (coeffDen (Q n)).factorization p = poleBudget p d n := by
  classical
  let u := Icc 1 n
  let k := residueExponent d e
  have hk (j : ℕ) : scaledBlock p (k j) j ∈ localPolys p := by
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · exact scaledBlock_zero_index _ _
    · exact quartic_residue_blocks p d e j hp hp4 hd he hj
  let D := fun j => (reducePoly p ⟨_,hk j⟩).natDegree
  have hD₁ : D 1=5 := by
    have hzero : k 1=0 := by dsimp [k,residueExponent]; rw [if_neg (by omega),if_pos (by omega)]
    have hloc : scaledBlock p 0 1 ∈ localPolys p := by simpa only [hzero] using hk 1
    have ht := scaledBlock_degree_exact p 0 1 5 hloc
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) (by norm_num)
    simpa only [D,hzero] using ht
  have hDd : D d=p := by simpa [D,k,residueExponent] using quartic_exception_one_degree p d hp hd
  have hDe : D e=3*p := by simpa [D,k,residueExponent] using quartic_exception_two_degree p e hp he
  have hk₁ : k 1=0 := by simp [k,residueExponent,show (1:ℕ)≠d by omega,show (1:ℕ)≠e by omega,show 1<2*d by omega]
  have hkd : k d=1 := by simp [k,residueExponent]
  have hke : k e=1 := by simp [k,residueExponent]
  let q := n/d
  let eligible := fun b => b≤q ∧ d*(q-b)+e*b≤n ∧
    padicValNat p (q-b).factorial+padicValNat p b.factorial=padicValNat p q.factorial
  have hzero : eligible 0 := by
    have h := Nat.div_mul_le_self n d
    simpa [eligible,q,Nat.mul_comm] using h
  let B := Nat.findGreatest eligible q
  have hB : eligible B := Nat.findGreatest_spec (Nat.zero_le _) hzero
  let A := q-B
  let W := n-(d*A+e*B)
  let m := threePart d e A B W
  have hW : d*A+e*B+W=n := Nat.add_sub_of_le hB.2.1
  have hm := threePart_support d e A B W n (by omega) (by omega) hW
  have hWL : W<d := by
    have hr := Nat.mod_add_div n d
    have hlt := Nat.mod_lt n (by omega : 0<d)
    change n%d+d*q=n at hr
    have hq : A+B=q := Nat.sub_add_cancel hB.1
    rw [←hq,mul_add] at hr
    have hle := Nat.mul_le_mul_right B (show d≤e by omega)
    omega
  have hV : padicValNat p W.factorial=0 := padicValNat.eq_zero_of_not_dvd (fun h =>
    (not_le.mpr (by omega : W<p)) ((Fact.out : p.Prime).dvd_factorial.mp h))
  refine quartic_exact_of_unique_top p d n (by omega) (by omega) k m hk
    (fun j=>residueExponent_le d e j (by omega) (by omega)) hm ?_ ?_ ?_ ?_ Q h0 hQ
  · change ∑ j∈u,j*m j=n
    rw [threePart_sum d e A B W n (by omega) (by omega) hW (fun j c=>j*c) (by simp),one_mul,hW]
  · unfold partitionPole
    rw [threePart_sum d e A B W n (by omega) (by omega) hW
      (fun j c=>k j*c+padicValNat p c.factorial) (by simp),hkd,hke,hk₁,hV]
    have hval := hB.2.2
    change padicValNat p A.factorial + padicValNat p B.factorial = padicValNat p q.factorial at hval
    change _ = q+padicValNat p q.factorial
    have hq : A+B=q := Nat.sub_add_cancel hB.1
    omega
  · intro j hj hmj
    have hpos : 0<D j := by
      by_cases hjd : j=d
      · rw [hjd,hDd]; omega
      by_cases hje : j=e
      · rw [hje,hDe]; omega
      by_cases hj₁ : j=1
      · rw [hj₁,hD₁]; omega
      · exact False.elim (hmj (by simp [m,threePart,hjd,hje,hj₁]))
    intro hz
    simp [D,hz] at hpos
  intro m' hm' hneq hw' ht'
  let v := (u.erase d).erase e
  let w := ∑ j∈v,j*m' j
  obtain ⟨hc,hw,hv,hs⟩ := exception_compress p d e n hp hd he m' hm' hw' ht'
  let b := m' e
  have hbc : m' d+b=q := hc
  have hble : b≤q := by omega
  have hda : m' d=q-b := by omega
  have helegible : eligible b := by
    refine ⟨hble,?_,?_⟩
    · have hw' : d*m' d+e*b+w=n := hw
      rw [hda] at hw'; omega
    · rw [←hda]; exact hv
  have hmax : b≤B := Nat.le_findGreatest hble helegible
  obtain ⟨hle,hstrict⟩ := exception_residual_degree p d e n hp hp4 hd he hk m' hm' hs
  change (∑ j∈u,m' j*D j) ≤ m' d*p+b*(3*p)+5*w at hle
  change (∑ j∈u,m' j*D j) < ∑ j∈u,m j*D j
  rw [threePart_sum d e A B W n (by omega) (by omega) hW (fun j c=>c*D j) (by simp),hDd,hDe,hD₁]
  rw [mul_comm W 5]
  have hw'' : d*(q-b)+e*b+w=n := hda ▸ hw
  by_cases hlt : b<B
  · apply lt_of_le_of_lt hle
    simpa only [hd,←hda] using exception_weight_gap_strict d e q n b B w W (by omega) hlt hB.1 hw'' hW
  have hb : b=B := by omega
  have hA : m' d=A := by rw [hda,hb]
  have hW' : w=W := by have hw' : d*m' d+e*b+w=n := hw; rw [hA,hb] at hw'; omega
  rw [←hW',←hA,←hb]
  apply hstrict
  by_contra! hn
  have hw1 := sum_split_one v m' 1 (fun h => hm' 1 (fun hh =>
    h (mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hh⟩⟩))) (fun j c=>j*c) (by simp)
  have hz : ∑ j∈v.erase 1,j*m' j=0 := Finset.sum_eq_zero fun j hj => by
    have hh := mem_erase.mp hj
    simp [hn j hh.2 hh.1]
  change w=1*m' 1+_ at hw1
  rw [hz,one_mul,add_zero] at hw1
  apply hneq
  funext j
  unfold m threePart
  split_ifs with hjd hje hj₁
  · rw [hjd,hA]
  · rw [hje]; exact hb
  · rw [hj₁,←hW',hw1]
  · by_cases hj : j∈u
    · exact hn j (mem_erase.mpr ⟨hje,mem_erase.mpr ⟨hjd,hj⟩⟩) hj₁
    · exact hm' j hj

end QuarticFactorial

namespace QuarticFactorial

def quarticPeriod (p : ℕ) : ℕ :=
  if p=2 then 1 else if p%4=1 then (p-1)/4 else (p-1)/2

theorem quartic_denom_exact (p : ℕ) [Fact p.Prime] (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j k : ℕ, (Q (j+1)).eval (k : ℚ) =
      ∑ i∈Icc 1 k, (i : ℚ)^4*(Q j).eval (i : ℚ)) (n : ℕ) :
    (coeffDen (Q n)).factorization p = poleBudget p (quarticPeriod p) n := by
  have hp : p.Prime := Fact.out
  rcases hp.eq_two_or_odd with h|ho
  · subst p; exact dyadic_quartic_denom Q h0 hQ n
  by_cases h3 : p=3
  · subst p; exact ternary_quartic_denom Q h0 hQ n
  by_cases h5 : p=5
  · subst p; exact five_quartic_denom Q h0 hQ n
  have h2 : p≠2 := by omega
  have hp7 : 7≤p := by
    have hp' := hp.two_le
    omega
  unfold quarticPeriod
  rw [if_neg h2]
  split_ifs with h4
  · exact one_mod_four_quartic_denom p ((p-1)/4) hp7 (by omega) Q h0 hQ n
  · have hm : p%4=3 := by omega
    exact three_mod_four_quartic_denom p ((p-1)/2) ((3*p-1)/4) hp7 hm
      (by omega) (by omega) Q h0 hQ n

abbrev QuarticQ (Q : ℕ → Polynomial ℚ) := Q 0=1 ∧
  ∀ j k : ℕ, (Q (j+1)).eval (k : ℚ) = ∑ i∈Icc 1 k, (i : ℚ)^4*(Q j).eval (i : ℚ)

lemma quarticDen_mul_dvd {Q : ℕ → Polynomial ℚ} (hQ : QuarticQ Q) (a b : ℕ) :
    coeffDen (Q a) * coeffDen (Q b) ∣ coeffDen (Q (a+b)) := by
  have hg (n : ℕ) : coeffDen (Q n) ≠ 0 := coeffDen_ne_zero _
  rw [←Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (hg a) (hg b)) (hg (a+b))]
  intro p
  rw [Nat.factorization_mul (hg a) (hg b),Finsupp.add_apply]
  by_cases hp : p.Prime
  · letI : Fact p.Prime := ⟨hp⟩
    simp only [quartic_denom_exact p Q hQ.1 hQ.2]
    exact poleBudget_add p (quarticPeriod p) a b
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

noncomputable def quarticC (Q : ℕ → Polynomial ℚ) (n m : ℕ) : ℚ :=
  (coeffDen (Q n) : ℚ) / ((coeffDen (Q m) : ℚ) * (coeffDen (Q (n-m)) : ℚ))

lemma quarticC_interior {Q : ℕ → Polynomial ℚ} (hQ : QuarticQ Q)
    {p d m : ℕ} (hp : p.Prime) (hd : d=quarticPeriod p) (hm : 0 < m) (hmd : m < d) :
    ∃ z : ℤ, quarticC Q d m = (p : ℚ)*z := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpden (n : ℕ) : (coeffDen (Q n)).factorization p = poleBudget p d n := by
    rw [hd]; exact quartic_denom_exact p Q hQ.1 hQ.2 n
  have hpd : p ∣ coeffDen (Q d) := by
    rw [hp.dvd_iff_one_le_factorization (coeffDen_ne_zero _),hpden,poleBudget,Nat.div_self (by omega)]
    simp
  have hprev (n : ℕ) (hn : n < d) : ¬ p ∣ coeffDen (Q n) := by
    rw [hp.dvd_iff_one_le_factorization (coeffDen_ne_zero _),hpden,poleBudget,Nat.div_eq_of_lt hn]
    simp
  obtain ⟨t,ht⟩ := quarticDen_mul_dvd hQ m (d-m)
  rw [Nat.add_sub_of_le hmd.le] at ht
  have hpt : p ∣ t := by
    rw [ht] at hpd
    rcases hp.dvd_mul.mp hpd with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · exact (hprev _ hmd h).elim
      · exact (hprev _ (by omega) h).elim
    · exact h
  obtain ⟨z,hz⟩ := hpt
  refine ⟨z,?_⟩
  rw [quarticC,ht,hz,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  have hm0 : (coeffDen (Q m) : ℚ) ≠ 0 := by exact_mod_cast coeffDen_ne_zero (Q m)
  have hd0 : (coeffDen (Q (d-m)) : ℚ) ≠ 0 := by exact_mod_cast coeffDen_ne_zero (Q (d-m))
  push_cast
  field_simp

lemma quarticC_binary {Q : ℕ → Polynomial ℚ} (hQ : QuarticQ Q) (n m : ℕ) (hm : m≤n) :
    padicValRat 2 (quarticC Q n m) = (padicValNat 2 (n.choose m) : ℤ) := by
  have hg (k : ℕ) : (coeffDen (Q k) : ℚ) ≠ 0 := by exact_mod_cast coeffDen_ne_zero (Q k)
  have hv (k : ℕ) : padicValNat 2 (coeffDen (Q k)) = k+padicValNat 2 k.factorial := by
    rw [←Nat.factorization_def _ Nat.prime_two,dyadic_quartic_denom Q hQ.1 hQ.2 k]
    simp [poleBudget]
  have hc := (Nat.choose_pos hm).ne'
  have hval := congrArg (padicValNat 2) (Nat.choose_mul_factorial_mul_factorial hm)
  rw [padicValNat.mul (Nat.mul_ne_zero hc (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
      padicValNat.mul hc (Nat.factorial_ne_zero _)] at hval
  rw [quarticC,padicValRat.div (hg n) (mul_ne_zero (hg m) (hg _)),padicValRat.mul (hg m) (hg _)]
  simp only [padicValRat.of_nat,hv]
  omega

end QuarticFactorial
namespace OMA.S_oeis_a203509

open QuarticFactorial

private lemma row_endpoints {Q : ℕ → Polynomial ℚ} (hQ : IsQ 4 Q) (d : ℕ) :
    C Q d 0=1 ∧ C Q d d=1 := by
  have h0 : gfact Q 0=1 := by simp [gfact,hQ.1]
  have hz : (gfact Q d : ℚ) ≠ 0 := by exact_mod_cast coeffDen_ne_zero (Q d)
  simp [C,h0,hz]

private lemma checked_row {Q : ℕ → Polynomial ℚ} (hQ : IsQ 4 Q)
    {p d : ℕ} (hp : p.Prime) (hd : d=quarticPeriod p) (hd0 : 0<d) :
    ∃ z : ℤ, rowSum Q d - 2 = (p : ℚ)*z := by
  classical
  let I := (Finset.range d).erase 0
  have hI (m : ℕ) (hm : m∈I) : ∃ z : ℤ, C Q d m = (p : ℚ)*z := by
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hm
    exact quarticC_interior hQ hp hd (by omega) (Finset.mem_range.mp hm)
  have h0 : 0 ∈ Finset.range d := Finset.mem_range.mpr hd0
  have hend := row_endpoints hQ d
  have hsum : rowSum Q d - 2 = ∑ m∈I, C Q d m := by
    unfold rowSum
    rw [Finset.sum_range_succ, ←Finset.sum_erase_add _ _ h0,hend.1,hend.2]
    change _ = ∑ m∈I, C Q d m
    ring
  let z (m : ℕ) : ℤ := if hm : m∈I then Classical.choose (hI m hm) else 0
  refine ⟨∑ m∈I, z m,?_⟩
  rw [hsum,Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [z,dif_pos hm]
  exact Classical.choose_spec (hI m hm)

lemma row_solution : ∀ (Q : ℕ → Polynomial ℚ), IsQ 4 Q → ∀ p : ℕ, p.Prime →
    (p % 4 = 1 → ∃ z : ℤ, rowSum Q ((p - 1) / 4) - 2 = (p : ℚ) * z) ∧
    (p % 4 = 3 → ∃ z : ℤ, rowSum Q ((p - 1) / 2) - 2 = (p : ℚ) * z) := by
  intro Q hQ p hp
  have hp2 := hp.two_le
  constructor
  · intro h
    exact checked_row hQ hp (by simp [quarticPeriod,show p≠2 by omega,h]) (by omega)
  · intro h
    exact checked_row hQ hp (by simp [quarticPeriod,show p≠2 by omega,show p%4≠1 by omega]) (by omega)

end OMA.S_oeis_a203509

theorem OMA.solution : type_of% @OMA.S_oeis_a203509.main := OMA.S_oeis_a203509.row_solution
