import OMAStatements.S_oeis_a202367

/-!
The square-power generalized factorial of Shevelev and Moses.
The Newton expansion gives a pole bound for each partition, and the
extremal coefficient in the residue field makes the bound exact.
-/
open Finset PowerSeries
open scoped PowerSeries

namespace SquareFactorial

noncomputable def q1 (c : ℚ) : ℚ⟦X⟧ := PowerSeries.mk (fun n => c^n)

lemma q2 (c : ℚ) : q1 c * (1 - C c * X) = 1 := by
  ext n
  rw [mul_sub, mul_one, ← mul_assoc]
  cases n with
  | zero => simp [q1]
  | succ j => simp [coeff_succ_mul_X, q1, pow_succ]

lemma q3 (c : ℚ) : derivative ℚ (q1 c) = C c * q1 c * q1 c := by
  have h := congrArg (derivative ℚ) (q2 c)
  simp [Derivation.leibniz, smul_eq_mul] at h
  calc
    derivative ℚ (q1 c) = (derivative ℚ (q1 c) * (1 - C c * X)) * q1 c := by
      rw [mul_assoc, mul_comm (1 - C c * X), q2, mul_one]
    _ = _ := by linear_combination q1 c * h

noncomputable def q4 (Q : ℕ → Polynomial ℚ) (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (Q n).eval k

noncomputable def q5 (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ i ∈ Icc 1 k, ((i : ℚ)^2)^(n+1)

lemma q6 (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^2 * (Q n).eval (i : ℚ)) (k : ℕ) :
    q4 Q (k+1) = q4 Q k * q1 (((k+1 : ℕ) : ℚ)^2) := by
  let c : ℚ := ((k+1 : ℕ) : ℚ)^2
  have h : q4 Q (k+1) * (1 - C c * X) = q4 Q k := by
    ext n
    rw [mul_sub, mul_one, ← mul_assoc]
    cases n with
    | zero => simp [q4, h0]
    | succ j =>
      simp only [map_sub, coeff_succ_mul_X, coeff_mul_C, q4, coeff_mk]
      rw [hQ, hQ, sum_Icc_succ_top (by omega : 1 ≤ k+1)]
      dsimp [c]; ring
  change _ = _ * q1 c
  rw [← h, mul_assoc, mul_comm (1 - C c * X), q2, mul_one]

lemma q7 (k : ℕ) :
    q5 (k+1) = q5 k + C (((k+1 : ℕ) : ℚ)^2) * q1 (((k+1 : ℕ) : ℚ)^2) := by
  ext n
  simp only [map_add, coeff_C_mul, q5, q1, coeff_mk]
  rw [sum_Icc_succ_top (by omega : 1 ≤ k+1), pow_succ]; ring

theorem q8 (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^2 * (Q n).eval (i : ℚ)) (k : ℕ) :
    derivative ℚ (q4 Q k) = q4 Q k * q5 k := by
  induction k with
  | zero =>
    have h : q4 Q 0 = 1 := by
      ext n
      cases n with
      | zero => simp [q4, h0]
      | succ j => simpa [q4] using hQ j 0
    have hm : q5 0 = 0 := by ext; simp [q5]
    rw [h, hm, mul_zero, derivative_one]
  | succ k ih =>
    rw [q6 Q h0 hQ, q7, Derivation.leibniz, ih, q3]
    simp only [smul_eq_mul]
    ring

noncomputable def q9 (e : ℕ) : Polynomial ℚ :=
  ∑ i ∈ range (e+1), Polynomial.C (bernoulli' i * (e+1).choose i / (e+1)) *
    Polynomial.X^(e+1-i)

lemma q10 (k e : ℕ) : (q9 e).eval (k : ℚ) = ∑ i ∈ Icc 1 k, (i : ℚ)^e := by
  have hset : Icc 1 k = Ico 1 (k+1) := by ext i; simp
  rw [hset, sum_Ico_pow]
  simp only [q9, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  apply sum_congr rfl; intro i hi; ring

theorem q11 (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^2 * (Q n).eval (i : ℚ)) (n : ℕ) :
    Q (n+1) * Polynomial.C (n+1 : ℚ) =
      ∑ ab ∈ antidiagonal n, Q ab.1 * q9 (2*(ab.2+1)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨k, rfl⟩
  have h := congrArg (PowerSeries.coeff n) (q8 Q h0 hQ k)
  rw [coeff_derivative, coeff_mul] at h
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, q10]
  simpa only [q4, q5, coeff_mk, ← pow_mul] using h

/-- The denominator of each Bernoulli number contains any fixed prime at most once. -/
lemma q12 (p : ℕ) [Fact p.Prime] (j : ℕ) :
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

noncomputable def q13 (p : ℕ) [Fact p.Prime] : Subring (Polynomial ℚ) :=
  (Polynomial.mapRingHom (Rat.padicValuation p).integer.subtype).range

lemma q14 (p : ℕ) [Fact p.Prime] (a : ℚ)
    (ha : a ∈ (Rat.padicValuation p).integer) : Polynomial.C a ∈ q13 p :=
  ⟨Polynomial.C ⟨a,ha⟩, by simp⟩

lemma q15 (p : ℕ) [Fact p.Prime] : Polynomial.X ∈ q13 p :=
  ⟨Polynomial.X, by simp⟩

lemma q16 (p : ℕ) [Fact p.Prime] {P : Polynomial ℚ} (hP : P ∈ q13 p) (i : ℕ) :
    P.coeff i ∈ (Rat.padicValuation p).integer := by
  obtain ⟨P, rfl⟩ := hP
  simp

noncomputable def q17 (P : Polynomial ℚ) : ℕ :=
  (Finset.range (P.natDegree+1)).lcm (fun j => (P.coeff j).den)

lemma q18 (P : Polynomial ℚ) : q17 P ≠ 0 :=
  Finset.lcm_ne_zero_iff.mpr (fun _ _ => Rat.den_nz _)

lemma q19 (p : ℕ) [Fact p.Prime] (P : Polynomial ℚ) (D : ℕ) (hD : D ≠ 0)
    (hP : Polynomial.C (D : ℚ) * P ∈ q13 p) :
    (q17 P).factorization p ≤ D.factorization p := by
  rw [q17, Finset.factorization_lcm (fun _ _ => Rat.den_nz _)]
  apply Finset.sup_le; intro i hi
  have hlocal := q16 p hP i
  rw [Polynomial.coeff_C_mul] at hlocal
  let c := P.coeff i
  have hunit : ¬ p ∣ ((D : ℚ) * c).den := Rat.padicValuation_le_one_iff.mp hlocal
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have he : ((D : ℚ) * c) * (D : ℚ)⁻¹ = c := by field_simp
  have hd := Rat.mul_den_dvd ((D : ℚ) * c) (D : ℚ)⁻¹
  rw [he, Rat.inv_natCast_den, if_neg hD] at hd
  have hf := (Nat.factorization_le_iff_dvd (Rat.den_nz c) (Nat.mul_ne_zero (Rat.den_nz _) hD)).mpr hd p
  simpa [Nat.factorization_mul (Rat.den_nz _) hD, Nat.factorization_eq_zero_of_not_dvd hunit] using hf

lemma q20 (p q : ℕ) [Fact p.Prime] (hq : ¬p ∣ q) :
    (q : ℚ)⁻¹ ∈ (Rat.padicValuation p).integer := by
  apply Rat.padicValuation_le_one_iff.mpr
  have h0 : q ≠ 0 := by rintro rfl; simp at hq
  rwa [Rat.inv_natCast_den, if_neg h0]

lemma q21 (p i : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (hi : ¬(p-1) ∣ i) :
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
    apply q20
    intro hd
    have h := (Nat.prime_dvd_prime_iff_eq Fact.out hq').mp hd
    exact hi (h ▸ hq'')
  · by_cases h : i = 1
    · subst i; rw [bernoulli'_one, one_div]
      exact q20 p 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    · rw [bernoulli'_eq_zero_of_odd ho (by rcases ho with ⟨a,ha⟩; omega)]
      exact A.zero_mem

lemma q22 (p u n : ℕ) [Fact p.Prime] (hn : 0<n) (hsize : n<p^(u+1)) :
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
  exact Subring.mul_mem _ (Subring.pow_mem _ (natCast_mem _ p) _) (q20 p m hpm)

noncomputable def q23 (p k j : ℕ) : Polynomial ℚ :=
  Polynomial.C ((p : ℚ)^k / j) * q9 (2*j)

lemma q24 (p k j : ℕ) [Fact p.Prime]
    (h : ∀ i < 2*j+1, (p : ℚ)^k / (j * (2*j+1)) *
      (bernoulli' i * (↑((2*j+1).choose i) : ℚ)) ∈ (Rat.padicValuation p).integer) :
    q23 p k j ∈ q13 p := by
  rw [q23, q9, Finset.mul_sum]
  apply (q13 p).sum_mem; intro i hi
  rw [← mul_assoc, ← map_mul]
  apply (q13 p).mul_mem _ ((q13 p).pow_mem (q15 p) _)
  apply q14
  convert h i (Finset.mem_range.mp hi) using 1
  push_cast; simp only [div_eq_mul_inv, mul_inv_rev]; ring

lemma q25 (p k j : ℕ) [Fact p.Prime] (hj : 0<j)
    (hb : (p : ℚ)^k / (j * (2*j+1)) ∈ (Rat.padicValuation p).integer) :
    q23 p (k+1) j ∈ q13 p := by
  apply q24; intro i hi
  have h := Subring.mul_mem _ (Subring.mul_mem _ hb (q12 p i))
    (natCast_mem (Rat.padicValuation p).integer ((2*j+1).choose i))
  convert h using 1; rw [pow_succ]; ring

lemma q26 (p N i : ℕ) [Fact p.Prime] (hp : 3≤p)
    (hbad : i ≠ 0 → (p-1) ∣ i → p ∣ N.choose i) :
    bernoulli' i * (N.choose i : ℚ) ∈ (Rat.padicValuation p).integer := by
  by_cases h0 : i=0
  · subst i; simp [bernoulli'_zero]
  by_cases h : (p-1) ∣ i
  · obtain ⟨t,ht⟩ := hbad h0 h
    rw [ht,Nat.cast_mul,←mul_assoc,mul_comm (bernoulli' _)]
    exact Subring.mul_mem _ (q12 p i) (natCast_mem _ _)
  · exact Subring.mul_mem _ (q21 p i hp h) (natCast_mem _ _)

lemma q27 (p k j : ℕ) [Fact p.Prime] (hj : 0<j)
    (hjlt : j<p^(k+1)) (hNlt : 2*j+1<p^(k+1)) :
    q23 p (k+1) j ∈ q13 p := by
  apply q25 p k j hj
  have he : ((2*j+1 : ℕ) : ℚ) = 2*(j : ℚ)+1 := by push_cast; ring
  by_cases hd : p ∣ j
  · have hN : ¬p ∣ 2*j+1 := by
      rw [Nat.dvd_add_right (dvd_mul_of_dvd_right hd 2)]
      exact (Fact.out : p.Prime).not_dvd_one
    rw [← he, div_mul_eq_div_div, div_eq_mul_inv _ (↑(2*j+1) : ℚ)]
    exact Subring.mul_mem _ (q22 p k j hj hjlt) (q20 p _ hN)
  · rw [← he, mul_comm (j:ℚ), div_mul_eq_div_div, div_eq_mul_inv _ (j:ℚ)]
    exact Subring.mul_mem _ (q22 p k _ (by omega) hNlt) (q20 p j hd)


lemma double_index_unit (p j : ℕ) [Fact p.Prime] (h : p ∣ j) :
    ¬ p ∣ 2*j+1 := by
  rw [Nat.dvd_add_right (dvd_mul_of_dvd_right h 2)]
  exact (Fact.out : p.Prime).not_dvd_one

lemma q28 (p j : ℕ) [Fact p.Prime] (hj : ¬p ∣ j) (hN : ¬p ∣ 2*j+1) :
    (p : ℚ)^0 / (j*(2*j+1)) ∈ (Rat.padicValuation p).integer := by
  have he : (p : ℚ)^0 / (j*(2*j+1)) = (j : ℚ)⁻¹ * ((2*j+1 : ℕ) : ℚ)⁻¹ := by
    push_cast
    simp [mul_comm]
  rw [he]
  exact Subring.mul_mem _ (q20 p j hj) (q20 p _ hN)

lemma q29 (p d : ℕ) [Fact p.Prime] (hp : 3≤p) (hd : 2*d+1=p) :
    q23 p 1 d ∈ q13 p := by
  have hden : (p : ℚ)^1 / (d*(2*d+1)) ∈ (Rat.padicValuation p).integer := by
    have he : 2*(d : ℚ)+1 = p := by exact_mod_cast hd
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [he,pow_one,div_mul_eq_div_div_swap,div_self hpq,one_div]
    exact q20 p d (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  apply q24
  intro i hi
  apply Subring.mul_mem _ hden
  apply q26 p _ i hp
  rw [hd] at hi ⊢
  intro hi0 _
  exact (Fact.out : p.Prime).dvd_choose_self hi0 hi

lemma q30 (p k : ℕ) (hp : 3≤p) (hk : 2≤k) : (k+1)*p ≤ p^k := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_two]; exact Nat.mul_le_mul_right p hp
  | succ k hk ih =>
    rw [pow_succ]
    calc
      (k+1+1)*p ≤ ((k+1)*p)*2 := by nlinarith
      _ ≤ _ := Nat.mul_le_mul ih (by omega)

theorem q31 (p d j : ℕ) [Fact p.Prime] (hp : 3≤p) (hd : 2*d+1=p) (hj : 0<j) :
    q23 p (j/d) j ∈ q13 p := by
  have hd0 : 0<d := by omega
  have hm := Nat.mod_add_div j d
  have hr := Nat.mod_lt j hd0
  generalize hk : j/d = k
  rw [hk] at hm
  rcases k with _|k
  · have hjd : j<d := by simp at hm; omega
    have hN : 2*j+1<p := by omega
    have hden := q28 p j (Nat.not_dvd_of_pos_of_lt hj (by omega))
      (Nat.not_dvd_of_pos_of_lt (by omega) hN)
    apply q24
    intro i hi
    apply Subring.mul_mem _ hden
    apply q26 p _ i hp
    intro hi0 h
    exact False.elim (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi0) (by omega : i<p-1) h)
  · cases k with
    | zero =>
      change q23 p 1 j ∈ _
      by_cases he : j=d
      · subst j; exact q29 p d hp hd
      have hjlt : j<p := by simp at hm; omega
      have hNlt : 2*j+1 < 2*p := by simp at hm; omega
      have hNu : ¬p ∣ 2*j+1 := by
        rintro ⟨b,hb⟩
        have hb2 : b<2 := by by_contra! h; have hm := Nat.mul_le_mul_left p h; omega
        interval_cases b <;> simp_all <;> omega
      exact q25 p 0 j hj
        (q28 p j (Nat.not_dvd_of_pos_of_lt hj hjlt) hNu)
    | succ k =>
      have hb : j < (k+3)*d := by
        calc
          j = j%d + (k+2)*d := by simpa [Nat.mul_comm] using hm.symm
          _ < d + (k+2)*d := Nat.add_lt_add_right hr _
          _ = _ := by ring
      have hbound : 2*j+1 < p^(k+2) := by
        apply lt_of_lt_of_le _ (q30 p (k+2) hp (by omega))
        rw [show k+2+1=k+3 by omega]
        have h : (k+3)*p = 2*((k+3)*d)+(k+3) := by rw [←hd]; ring
        omega
      exact q27 p (k+1) j hj (lt_trans (by omega : j<2*j+1) hbound) hbound

lemma q32 (j : ℕ) (hj : 0<j) : q23 2 j j ∈ q13 2 := by
  have hpow : j<2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ]
      omega
  have he : j-1+1=j := by omega
  have hn : ¬2 ∣ 2*j+1 := by omega
  have hden :
      (2 : ℚ)^(j-1)/(j*(2*j+1)) ∈ (Rat.padicValuation 2).integer := by
    have he' : ((2*j+1 : ℕ):ℚ) = 2*(j:ℚ)+1 := by push_cast; ring
    rw [←he',div_mul_eq_div_div,div_eq_mul_inv _ (↑(2*j+1) : ℚ)]
    exact Subring.mul_mem _ (q22 2 (j-1) j hj (he ▸ hpow)) (q20 2 _ hn)
  simpa [he] using q25 2 (j-1) j hj hden

local instance threePrime : Fact (Nat.Prime 3) := ⟨by decide⟩

lemma q33 (j : ℕ) (hj : 2≤j) :
    q23 3 (j-1) j ∈ q13 3 := by
  by_cases h : j=2
  · subst j
    exact q25 3 0 2 (by decide) (q28 3 2 (by decide) (by decide))
  have hsize : 2*j+1 < 3^(j-1) := by
    have hj3 : 3≤j := by omega
    induction j, hj3 using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [show j+1-1=(j-1)+1 by omega,pow_succ]
      omega
  have he : j-2+1=j-1 := by omega
  have hsize' : 2*j+1 < 3^(j-2+1) := by rwa [he]
  simpa [he] using q27 3 (j-2) j (by omega)
    (lt_trans (by omega : j<2*j+1) hsize') hsize'


end SquareFactorial



open PowerSeries Finset
open scoped PowerSeries

namespace SquareFactorial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

noncomputable def q34 (j : ℕ) (b : R) : R⟦X⟧ :=
  (rescale b (exp R)).subst ((X : R⟦X⟧)^j)

theorem q35 {j : ℕ} (hj : j ≠ 0) (b : R) (k : ℕ) :
    coeff k (q34 j b) = if j ∣ k then
      b^(k/j) * algebraMap ℚ R (1 / (k/j).factorial) else 0 := by
  simp [q34, coeff_subst_X_pow hj, coeff_rescale]

lemma q36 (b : R) :
    derivative R (rescale b (exp R)) = rescale b (exp R) * C b := by
  ext n
  have h := congrArg (coeff n) (derivative_exp R)
  rw [coeff_derivative] at h
  rw [coeff_derivative, coeff_mul_C, coeff_rescale, coeff_rescale, pow_succ]
  linear_combination (b ^ n * b) * h

lemma q37 {j : ℕ} (hj : j≠0) (b : R) :
    derivative R (q34 j b) = q34 j b * (C ((j : R)*b) * X^(j-1)) := by
  have hg : HasSubst ((X : R⟦X⟧)^j) := .X_pow hj
  rw [q34, derivative_subst hg, q36, subst_mul hg, show (C b).subst (X^j : R⟦X⟧) = C b from subst_C b]
  simp [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_mul]
  ring

theorem q38 (s : Finset ℕ) (b : ℕ → R) (hs : 0 ∉ s) :
    derivative R (∏ j ∈ s, q34 j (b j)) =
      (∏ j ∈ s, q34 j (b j)) *
        ∑ j ∈ s, C ((j : R)*b j) * X^(j-1) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    have hne : j≠0 := by rintro rfl; simp at hs
    have hs' : 0 ∉ s := fun h => hs (Finset.mem_insert_of_mem h)
    rw [prod_insert hj, sum_insert hj, Derivation.leibniz, q37 hne, ih hs']
    simp only [smul_eq_mul]; ring

omit [Algebra ℚ R] in
lemma q39 (a : ℕ → R) {k N : ℕ} (hk : k<N) :
    coeff k (∑ j ∈ Icc 1 N, C (a j) * X^(j-1)) = a (k+1) := by
  rw [map_sum, Finset.sum_eq_single (k+1)]
  · simp [coeff_C_mul]
  · intro j hj hne
    have hj' := (Finset.mem_Icc.mp hj).1
    rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  · simp [show k+1 ≤ N by omega]

/-- A Newton recurrence determines the coefficients through the chosen truncation order. -/
theorem q40 [IsDomain R] [CharZero R] (a b : ℕ → R)
    (h0 : a 0=1)
    (hrec : ∀ k, a (k+1) * (k+1 : R) =
      ∑ ij ∈ antidiagonal k, a ij.1 * ((ij.2+1 : ℕ) * b (ij.2+1)))
    (N k : ℕ) (hk : k≤N) :
    coeff k (∏ j ∈ Icc 1 N, q34 j (b j)) = a k := by
  let P := ∏ j ∈ Icc 1 N, q34 j (b j)
  change coeff k P = a k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [h0, coeff_zero_eq_constantCoeff, show P = _ by rfl, map_prod]
      apply Finset.prod_eq_one; intro j hj
      have hj' := (Finset.mem_Icc.mp hj).1
      rw [← coeff_zero_eq_constantCoeff, q35 (by omega)]
      simp
    | succ k =>
      apply mul_right_cancel₀ (show (k : R)+1≠0 by exact_mod_cast (Nat.succ_ne_zero k))
      rw [← coeff_derivative, hrec]
      have h := q38 (Icc 1 N) b (by simp)
      change derivative R P = P * _ at h
      rw [h, coeff_mul]
      apply Finset.sum_congr rfl; intro ij hij
      have he : ij.1+ij.2=k := by simpa using hij
      rw [ih _ (by omega) (by omega), q39 (fun j => (j : R)*b j) (by omega)]
      
theorem q41 [IsDomain R] [CharZero R] (a b : ℕ → R)
    (h0 : a 0=1)
    (hrec : ∀ k, a (k+1) * (k+1 : R) =
      ∑ ij ∈ antidiagonal k, a ij.1 * ((ij.2+1 : ℕ) * b (ij.2+1)))
    (n : ℕ) :
    a n = ∑ l ∈ (Icc 1 n).finsuppAntidiag n, ∏ j ∈ Icc 1 n,
      if j ∣ l j then b j^(l j / j) * algebraMap ℚ R (1/(l j / j).factorial) else 0 := by
  rw [← q40 a b h0 hrec n n le_rfl, PowerSeries.coeff_prod]
  apply Finset.sum_congr rfl; intro l hl
  apply Finset.prod_congr rfl; intro j hj
  exact q35 (by have := (Finset.mem_Icc.mp hj).1; omega) _ _

omit [CommRing R] [Algebra ℚ R] in
theorem q42 (p d s t q : ℕ) [Fact p.Prime]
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
def q43 (p d n : ℕ) : ℕ :=
  n/d + padicValNat p (n/d).factorial

theorem q44 (p : ℕ) [Fact p.Prime] {a b : ℕ} (h : a≤b) :
    padicValNat p a.factorial ≤ padicValNat p b.factorial := by
  rw [← Nat.factorization_def _ Fact.out, ← Nat.factorization_def _ Fact.out]
  exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
    (Nat.factorial_dvd_factorial h) p

theorem q45 (p d a b : ℕ) [Fact p.Prime] :
    q43 p d a + q43 p d b ≤ q43 p d (a+b) := by
  have hq : a/d+b/d ≤ (a+b)/d := Nat.div_add_div_le_add_div
  have hprod : (a/d).factorial * (b/d).factorial ∣ ((a+b)/d).factorial :=
    (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial hq)
  have hval := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _)).mpr hprod p
  simp only [Nat.factorization_def _ (Fact.out : p.Prime), padicValNat.mul (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)] at hval
  unfold q43; omega

theorem q46 (p d j m : ℕ) [Fact p.Prime] (hd : 0<d) (hsmall : d ≤ p-1)
    (hj : 0<j) :
    (j/d)*m + padicValNat p m.factorial ≤ q43 p d (j*m) := by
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
    simpa [q43,q] using q42 p d 0 m q hsmall (Nat.zero_le _) ht
  · have hk : 1 ≤ j/d := (Nat.le_div_iff_mul_le hd).2 (by omega)
    have hm : m ≤ q := (Nat.le_mul_of_pos_left _ hk).trans hq
    exact Nat.add_le_add hq (q44 p hm)

theorem q47 {ι : Type*} (p d : ℕ) [Fact p.Prime] (hd : 0<d) (hsmall : d≤p-1)
    (s : Finset ι) (j m : ι → ℕ) (hj : ∀ i ∈ s, 0<j i) :
    (∑ i ∈ s, (((j i)/d)*(m i) + padicValNat p (m i).factorial)) ≤
      q43 p d (∑ i ∈ s, j i*m i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (Nat.add_le_add (q46 p d _ _ hd hsmall (hj _ (mem_insert_self _ _)))
      (ih fun t ht => hj t (mem_insert_of_mem ht))).trans (q45 p d _ _)

lemma q48 (p a b : ℕ) [Fact p.Prime] :
    padicValNat p a.factorial + padicValNat p b.factorial ≤ padicValNat p (a+b).factorial := by
  have h := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _)).mpr (Nat.factorial_mul_factorial_dvd_factorial_add a b) p
  simpa only [Nat.factorization_def _ (Fact.out : p.Prime), padicValNat.mul (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)] using h

theorem q49 {ι : Type*} (p : ℕ) [Fact p.Prime] (u : Finset ι)
    (m s t : ι → ℕ) (h : ∀ i ∈ u, m i ≤ s i ∨ m i ≤ t i) :
    (∑ i ∈ u, padicValNat p (m i).factorial) ≤
      padicValNat p (∑ i ∈ u, s i).factorial + padicValNat p (∑ i ∈ u, t i).factorial := by
  classical
  induction u using Finset.induction with
  | empty => simp
  | insert i u hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi]
    have hprev := ih (fun a ha => h a (mem_insert_of_mem ha))
    have hs := q48 p (s i) (∑ a ∈ u, s a)
    have ht := q48 p (t i) (∑ a ∈ u, t a)
    rcases h i (mem_insert_self i u) with h | h
    · have := q44 p h; omega
    · have := q44 p h; omega

lemma q50 {j d : ℕ} (hj : 0<j) (hd : 2≤d) :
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

end SquareFactorial


namespace SquareFactorial

noncomputable def q51 (j : ℕ) : Polynomial ℚ :=
    Polynomial.C (j : ℚ)⁻¹ * q9 (2*j)

theorem q52 (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ j k : ℕ, (Q (j+1)).eval (k : ℚ) =
      ∑ i ∈ Finset.Icc 1 k, (i : ℚ)^2 * (Q j).eval (i : ℚ)) (n : ℕ) :
    Q n = ∑ l ∈ (Finset.Icc 1 n).finsuppAntidiag n, ∏ j ∈ Finset.Icc 1 n,
      if j ∣ l j then q51 j^(l j / j) *
        algebraMap ℚ (Polynomial ℚ) (1/(l j/j).factorial) else 0 := by
  apply q41 Q q51 h0
  intro k
  convert q11 Q h0 hQ k using 1
  · simp [map_add, Polynomial.C_eq_natCast]
  · apply Finset.sum_congr rfl; intro ij hij
    have he : (↑(ij.2+1) : Polynomial ℚ) * q51 (ij.2+1) =
        q9 (2*(ij.2+1)) := by
      unfold q51
      rw [← mul_assoc, ← Polynomial.C_eq_natCast, ← map_mul]
      rw [mul_inv_cancel₀ (by positivity), map_one, one_mul]
    rw [he]
end SquareFactorial


namespace SquareFactorial

lemma q53 (p k : ℕ) [Fact p.Prime] :
    (p : Polynomial ℚ)^k ∈ q13 p :=
  (q13 p).pow_mem (natCast_mem _ p) _

lemma q54 (p n : ℕ) [Fact p.Prime] (hn : n≠0) :
    (p : ℚ)^(padicValNat p n) / n ∈ (Rat.padicValuation p).integer := by
  have hp : p.Prime := Fact.out
  have he : (p : ℚ)^padicValNat p n * (Nat.divMaxPow n p : ℚ) = n := by
    exact_mod_cast Nat.pow_padicValNat_mul_divMaxPow p n
  have hu := q20 p _ (Nat.not_dvd_divMaxPow hp.one_lt hn)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [←he, div_mul_eq_div_div, div_self (pow_ne_zero _ hp0), one_div]
  exact hu

lemma q55 (p k j : ℕ) :
    q23 p k j = (p : Polynomial ℚ)^k * q51 j := by
  unfold q23 q51
  rw [←mul_assoc, ←Polynomial.C_eq_natCast, ←map_pow, ←map_mul, div_eq_mul_inv]

lemma scaledBlock_mono (p j a b : ℕ) [Fact p.Prime] (hab : a≤b)
    (h : q23 p a j ∈ q13 p) : q23 p b j ∈ q13 p := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [q55] at h ⊢
  rw [Nat.add_comm, pow_add, mul_assoc]
  exact (q13 p).mul_mem (q53 p t) h

lemma q56 (p d j m : ℕ) [Fact p.Prime]
    (h : q23 p (j/d) j ∈ q13 p) :
    (p : Polynomial ℚ)^((j/d)*m+padicValNat p m.factorial) *
      (q51 j^m * algebraMap ℚ (Polynomial ℚ) (1/m.factorial)) ∈ q13 p := by
  have ha := (q13 p).pow_mem h m
  rw [q55, mul_pow, ←pow_mul] at ha
  have hb := q14 p _ (q54 p m.factorial (Nat.factorial_ne_zero _))
  rw [div_eq_mul_inv, map_mul, map_pow, Polynomial.C_eq_natCast] at hb
  have hab := (q13 p).mul_mem ha hb
  rw [pow_add, Polynomial.algebraMap_eq, one_div]
  convert hab using 1 <;> ring

lemma q57 (p d n : ℕ) [Fact p.Prime] (hd : 0<d) (hdp : d≤p-1)
    (hb : ∀ j, 0<j → q23 p (j/d) j ∈ q13 p)
    (l : ℕ →₀ ℕ) (hl : l ∈ (Icc 1 n).finsuppAntidiag n) :
    (p : Polynomial ℚ)^(q43 p d n) * (∏ j ∈ Icc 1 n, if j ∣ l j then
      q51 j^(l j/j) * algebraMap ℚ (Polynomial ℚ) (1/(l j/j).factorial) else 0)
      ∈ q13 p := by
  classical
  by_cases h : ∀ j ∈ Icc 1 n, j ∣ l j
  · let m := fun j => l j/j
    let e := fun j => (j/d)*m j + padicValNat p (m j).factorial
    have hsum : (∑ j ∈ Icc 1 n, j*m j) = n := by
      convert (mem_finsuppAntidiag.mp hl).1 using 1
      exact sum_congr rfl fun j hj => Nat.mul_div_cancel' (h j hj)
    have he := q47 p d hd hdp (Icc 1 n) id m (fun j hj => (mem_Icc.mp hj).1)
    change (∑ j ∈ Icc 1 n, e j) ≤ q43 p d (∑ j ∈ Icc 1 n, j*m j) at he
    rw [hsum] at he
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le he
    rw [ht, Nat.add_comm, pow_add, mul_assoc]
    apply (q13 p).mul_mem (q53 p t)
    rw [←prod_pow_eq_pow_sum, ←prod_mul_distrib]
    apply (q13 p).prod_mem
    intro j hj
    rw [if_pos (h j hj)]
    exact q56 p d j _ (hb _ (mem_Icc.mp hj).1)
  · push_neg at h
    obtain ⟨j,hj,hbad⟩ := h
    rw [prod_eq_zero hj (if_neg hbad), mul_zero]
    exact (q13 p).zero_mem


end SquareFactorial


namespace SquareFactorial

abbrev q58 (p : ℕ) [Fact p.Prime] := (Rat.padicValuation p).integer

local instance pIntegersLocal (p : ℕ) [Fact p.Prime] : IsLocalRing (q58 p) :=
  inferInstanceAs (IsLocalRing (Rat.padicValuation p).valuationSubring)

abbrev q59 (p : ℕ) [Fact p.Prime] := IsLocalRing.ResidueField (q58 p)

noncomputable def q60 (p : ℕ) [Fact p.Prime] :
    Polynomial (q58 p) ≃+* q13 p := by
  let f := Polynomial.mapRingHom (q58 p).subtype
  apply RingEquiv.ofBijective f.rangeRestrict
  constructor
  · intro a b h
    exact Polynomial.map_injective _ Subtype.val_injective (congrArg Subtype.val h)
  · rintro ⟨x,u,hu⟩
    exact ⟨u, Subtype.ext hu⟩

noncomputable def q61 (p : ℕ) [Fact p.Prime] :
    q13 p →+* Polynomial (q59 p) :=
  (Polynomial.mapRingHom (IsLocalRing.residue (q58 p))).comp (q60 p).symm.toRingHom

lemma q62 (p : ℕ) [Fact p.Prime] (P : q13 p) (i : ℕ) :
    (q61 p P).coeff i = IsLocalRing.residue _ ⟨P.val.coeff i,q16 p P.property i⟩ := by
  obtain ⟨A,rfl⟩ := (q60 p).surjective P
  simp only [q61, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
  change (A.map _).coeff i = _
  rw [Polynomial.coeff_map]
  congr 1
  apply Subtype.ext
  change (A.coeff i : ℚ) = (A.map (q58 p).subtype).coeff i
  simp

lemma q63 (p : ℕ) [Fact p.Prime] : (p : q59 p) = 0 := by
  rw [←map_natCast (IsLocalRing.residue (q58 p))]
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  apply Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr
  exact (Int.padicValuation_lt_one_iff (p:=p) (x:=(p : ℤ))).mpr (dvd_refl _)

lemma q64 (p : ℕ) [Fact p.Prime] (P : q13 p) :
    q61 p ((p : q13 p)*P) = 0 := by
  rw [map_mul, map_natCast, ← Polynomial.C_eq_natCast, q63, map_zero, zero_mul]

lemma q65 (p : ℕ) [Fact p.Prime] (P : Polynomial ℚ) :
    Polynomial.C (q17 P : ℚ) * P ∈ q13 p := by
  let D := q17 P
  change Polynomial.C (D : ℚ) * P ∈ _
  rw [P.as_sum_range_C_mul_X_pow, Finset.mul_sum]
  apply (q13 p).sum_mem
  intro i hi
  rw [←mul_assoc, ←map_mul]
  apply (q13 p).mul_mem _ ((q13 p).pow_mem (q15 p) _)
  apply q14
  set a := P.coeff i
  have hd : a.den ∣ D := Finset.dvd_lcm hi
  obtain ⟨u,hu⟩ := hd
  have ha : (a.den : ℚ)*a = a.num := by
    have h := a.num_div_den
    exact (mul_comm _ _).trans ((eq_div_iff (by exact_mod_cast a.den_ne_zero)).mp h.symm)
  rw [hu,Nat.cast_mul,mul_right_comm,ha]
  exact Subring.mul_mem _ (intCast_mem _ _) (natCast_mem _ _)

lemma q66 (p : ℕ) [Fact p.Prime] (P : Polynomial ℚ) :
    (p : Polynomial ℚ)^((q17 P).factorization p) * P ∈ q13 p := by
  let D := q17 P
  have hz : (D : ℚ) ≠ 0 := by exact_mod_cast q18 P
  have hu := q14 p _ (q54 p D (q18 P))
  have h := (q13 p).mul_mem hu (q65 p P)
  rw [←mul_assoc, ←map_mul] at h
  change Polynomial.C ((p : ℚ)^padicValNat p D/D * D) * P ∈ _ at h
  rwa [div_mul_cancel₀ _ hz, map_pow, Polynomial.C_eq_natCast, ←Nat.factorization_def _ (Fact.out : p.Prime)] at h

theorem q67 (p k : ℕ) [Fact p.Prime] (P : Polynomial ℚ)
    (h : (p : Polynomial ℚ)^k * P ∈ q13 p)
    (hne : q61 p ⟨_,h⟩ ≠ 0) : (q17 P).factorization p = k := by
  let v := (q17 P).factorization p
  have hupper : v≤k := by
    have h' := q19 p P (p^k) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    rw [Nat.factorization_pow_self (Fact.out : p.Prime)] at h'
    apply h'; simpa using h
  by_contra! hbad
  have hv : v+1≤k := by dsimp [v] at *; omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hv
  let A : q13 p := ⟨_,q66 p P⟩
  have he : (⟨_,h⟩ : q13 p) = (p : q13 p)*(p^t*A) := by
    apply Subtype.ext
    change (p : Polynomial ℚ)^k * P = p*(p^t*(p^v*P))
    rw [ht,pow_add,pow_succ]; ring
  exact hne (he ▸ q64 p _)

lemma reducePoly_X (p : ℕ) [Fact p.Prime] :
    q61 p ⟨Polynomial.X,q15 p⟩ = Polynomial.X := by
  have he : (q60 p) Polynomial.X = ⟨Polynomial.X,q15 p⟩ := by
    apply Subtype.ext
    change Polynomial.map (q58 p).subtype Polynomial.X = _
    simp
  rw [←he]
  simp [q61]


end SquareFactorial


namespace SquareFactorial

open Polynomial in
lemma q68 (e : ℕ) : (q9 e).natDegree ≤ e+1 := by
  unfold q9
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.sub_le _ _))

lemma q69 (e : ℕ) : (q9 e).coeff (e+1) = 1/(e+1) := by
  unfold q9
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single 0]
  · simp [bernoulli'_zero]
  · intro i hi hi0
    have hne : e+1-i ≠ e+1 := by omega
    simp [hne, Ne.symm hne]
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))

lemma q70 (j : ℕ) : (q51 j).natDegree ≤ 2*j+1 :=
  (Polynomial.natDegree_C_mul_le _ _).trans (q68 _)

lemma q71 (j : ℕ) :
    (q51 j).coeff (2*j+1) = ((j : ℚ)*(2*j+1))⁻¹ := by
  rw [q51, Polynomial.coeff_C_mul, q69]
  push_cast
  simp [one_div,mul_comm]

noncomputable def q72 (u : Finset ℕ) (m : ℕ → ℕ) : Polynomial ℚ :=
  ∏ j ∈ u, q51 j^(m j) * Polynomial.C ((m j).factorial : ℚ)⁻¹

lemma q73 (u : Finset ℕ) (m : ℕ → ℕ) :
    (q72 u m).natDegree ≤ (∑ j ∈ u, (2*(j*m j)+m j)) := by
  unfold q72
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [mul_comm]
  refine (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_pow_le_of_le (m j) (q70 j)).trans ?_)
  exact le_of_eq (by ring)

lemma q74 (u : Finset ℕ) (d : ℕ) (m : ℕ → ℕ) :
    d*(∑ j ∈ u, (j/d)*m j) + (∑ j ∈ u, (j%d)*m j) = ∑ j ∈ u, j*m j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←mul_assoc, ←add_mul, add_comm, Nat.mod_add_div]

lemma q75 (u : Finset ℕ) (d : ℕ) (m : ℕ → ℕ)
    (hd : 2≤d) (hu : ∀ j∈u, 0<j) :
    (∑ j∈u, m j) ≤ (∑ j∈u, (j/d)*m j) + (∑ j∈u, (j%d)*m j) := by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  rw [←add_mul]
  exact Nat.le_mul_of_pos_left _ (q50 (hu j hj) hd).1

lemma q76 (u : Finset ℕ) (d : ℕ) (m : ℕ → ℕ)
    (hd : 2≤d) (hu : ∀ j∈u, 0<j)
    (h : ∃ j : ℕ, j ∈ u ∧ 0 < m j ∧ j≠1 ∧ j≠d) :
    (∑ j∈u, m j) < (∑ j∈u, (j/d)*m j) + (∑ j∈u, (j%d)*m j) := by
  obtain ⟨j,hj,hm,h1,hdd⟩ := h
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro i hi
    rw [←add_mul]
    exact Nat.le_mul_of_pos_left _ (q50 (hu i hi) hd).1
  · refine ⟨j,hj,?_⟩
    rw [←add_mul]
    have hc := q50 (hu j hj) hd
    have hne : j/d+j%d≠1 := fun he => (hc.2.mp he).elim h1 hdd
    simpa using Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hc.1 hne.symm) hm

def q77 (p : ℕ) (u : Finset ℕ) (k m : ℕ → ℕ) : ℕ :=
  ∑ j ∈ u, (k j*m j + padicValNat p (m j).factorial)

lemma q78 (p d : ℕ) [Fact p.Prime] (u : Finset ℕ) (m : ℕ → ℕ)
    (hu : ∀ j∈u, 0<j) :
    let s := ∑ j∈u, (j/d)*m j
    let t := ∑ j∈u, (j%d)*m j
    q77 p u (fun j => j/d) m ≤ s + padicValNat p s.factorial + padicValNat p t.factorial := by
  dsimp [q77]
  rw [Finset.sum_add_distrib, add_assoc]
  apply Nat.add_le_add_left
  apply q49
  intro j hj
  by_cases hd : j<d
  · exact Or.inr (Nat.le_mul_of_pos_left _ (by rw [Nat.mod_eq_of_lt hd]; exact hu j hj))
  · rcases Nat.eq_zero_or_pos d with rfl|hd0
    · exact Or.inr (by simpa using Nat.le_mul_of_pos_left (m j) (hu j hj))
    · exact Or.inl (Nat.le_mul_of_pos_left _ ((Nat.le_div_iff_mul_le hd0).2 (by omega)))

lemma q79 (p d n : ℕ) [Fact p.Prime]
    (hd : 0<d) (hdp : d≤p-1) (u : Finset ℕ) (m : ℕ → ℕ)
    (hu : ∀ j∈u, 0<j) (hn : ∑ j∈u, j*m j = n)
    (he : q77 p u (fun j => j/d) m = q43 p d n) :
    let s := ∑ j∈u, (j/d)*m j
    let t := ∑ j∈u, (j%d)*m j
    s + padicValNat p s.factorial + padicValNat p t.factorial = q43 p d n := by
  dsimp
  have hw := q74 u d m
  rw [hn] at hw
  let s := ∑ j∈u, (j/d)*m j
  let t := ∑ j∈u, (j%d)*m j
  change d*s+t=n at hw
  change s + padicValNat p s.factorial + padicValNat p t.factorial = _
  have hlo := q78 p d u m hu
  rw [he] at hlo
  refine le_antisymm ?_ hlo
  have hs : s≤n/d := (Nat.le_div_iff_mul_le hd).2 (by rw [Nat.mul_comm, ←hw]; omega)
  have hq := Nat.mod_add_div n d
  have hr := Nat.mod_lt n hd
  have hdsub : d*(n/d-s)=d*(n/d)-d*s := Nat.mul_sub ..
  have ht : t<d*(n/d-s+1) := by
    rw [Nat.mul_add, mul_one,hdsub]
    omega
  exact q42 p d s t (n/d) hdp hs ht

end SquareFactorial


namespace SquareFactorial

noncomputable def q80 (p m : ℕ) [Fact p.Prime] : q13 p :=
  ⟨_,q14 p _ (q54 p m.factorial (Nat.factorial_ne_zero _))⟩

noncomputable def q81 (p : ℕ) [Fact p.Prime] (u : Finset ℕ)
    (k m : ℕ → ℕ) (hb : ∀ j∈u, q23 p (k j) j ∈ q13 p) : q13 p :=
  u.attach.prod fun j =>
    (⟨_,hb j j.property⟩ : q13 p)^(m j) * q80 p (m j)

lemma q82 (p m : ℕ) [Fact p.Prime] :
    (q80 p m : Polynomial ℚ) =
      Polynomial.C ((Nat.divMaxPow m.factorial p : ℚ)⁻¹) := by
  have hp : p.Prime := Fact.out
  have he : (p : ℚ)^padicValNat p m.factorial * (Nat.divMaxPow m.factorial p : ℚ) = m.factorial := by
    exact_mod_cast Nat.pow_padicValNat_mul_divMaxPow p m.factorial
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  change Polynomial.C ((p : ℚ)^padicValNat p m.factorial / m.factorial) = _
  rw [←he, div_mul_eq_div_div, div_self (pow_ne_zero _ hp0), one_div]

lemma q83 (p : ℕ) [Fact p.Prime] (u : Finset ℕ)
    (k m : ℕ → ℕ) (hb : ∀ j∈u, q23 p (k j) j ∈ q13 p) :
    (q81 p u k m hb : Polynomial ℚ) =
      (p : Polynomial ℚ)^(q77 p u k m) * q72 u m := by
  change ((q13 p).subtype (q81 p u k m hb)) = _
  unfold q81 q77 q72
  rw [map_prod]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  rw [← Finset.prod_attach u]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [map_mul,map_pow]
  change (q23 p (k j) j)^(m j) * Polynomial.C ((p : ℚ)^padicValNat p (m j).factorial /
    (m j).factorial) = _
  rw [q55, mul_pow, ←pow_mul, div_eq_mul_inv, map_mul,map_pow,
    Polynomial.C_eq_natCast, pow_add]
  ring

lemma q84 (p : ℕ) [Fact p.Prime] (u : Finset ℕ) (k m : ℕ → ℕ)
    (hb : ∀ j∈u, q23 p (k j) j ∈ q13 p)
    (e : ℕ) (he : q77 p u k m ≤ e) :
    ∃ h : (p : Polynomial ℚ)^e * q72 u m ∈ q13 p,
      q61 p ⟨_,h⟩ =
        if e = q77 p u k m then q61 p (q81 p u k m hb) else 0 := by
  classical
  have hv := q83 p u k m hb
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le he
  let A := q81 p u k m hb
  let B := (p : q13 p)^t*A
  have heq : (B : Polynomial ℚ) = (p : Polynomial ℚ)^e*q72 u m := by
    change (p : Polynomial ℚ)^t * (A : Polynomial ℚ) = _
    rw [hv, ht, pow_add]; ring
  refine ⟨heq ▸ B.property,?_⟩
  have hB : (⟨_,heq ▸ B.property⟩ : q13 p)=B := Subtype.ext heq.symm
  rw [hB]
  cases t with
  | zero => simp [B,A,ht]
  | succ t =>
    have hne : e ≠ q77 p u k m := by omega
    rw [if_neg hne]
    change q61 p ((p : q13 p)^(t+1)*A) = 0
    rw [pow_succ', mul_assoc, q64]

lemma q85 (p : ℕ) [Fact p.Prime] (P : q13 p) :
    (q61 p P).natDegree ≤ P.val.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [q62]
  have hz : (⟨P.val.coeff i,q16 p P.property i⟩ : q58 p) = 0 :=
    Subtype.ext (Polynomial.coeff_eq_zero_of_natDegree_lt hi)
  rw [hz,map_zero]

lemma q86 (p n : ℕ) [Fact p.Prime] (hn : ¬p ∣ n)
    (h : (n : ℚ)⁻¹ ∈ q58 p) :
    IsLocalRing.residue (q58 p) ⟨(n : ℚ)⁻¹,h⟩ ≠ 0 := by
  intro hz
  have hval := Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp
    ((IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp hz))
  have hu : Rat.padicValuation p (n : ℚ) = 1 := by
    exact (Int.padicValuation_eq_one_iff (p:=p) (x:=(n : ℤ))).mpr (by exact_mod_cast hn)
  change Rat.padicValuation p ((n : ℚ)⁻¹) < 1 at hval
  rw [map_inv₀,hu,inv_one] at hval
  exact (lt_irrefl 1) hval

end SquareFactorial


namespace SquareFactorial

def q87 (i j a b k : ℕ) : ℕ := if k=i then a else if k=j then b else 0

lemma q88 {M : Type*} [CommMonoid M] (u : Finset ℕ) (i j a b : ℕ)
    (hij : i≠j) (hi : a≠0 → i∈u) (hj : b≠0 → j∈u)
    (f : ℕ → ℕ → M) (hf : ∀ k, f k 0 = 1) :
    (∏ k ∈ u, f k (q87 i j a b k)) = f i a * f j b := by
  classical
  calc
    (∏ k ∈ u, f k (q87 i j a b k)) =
        ∏ k∈u, ((if k=i then f i a else 1) * (if k=j then f j b else 1)) := by
      apply Finset.prod_congr rfl
      intro k hk
      by_cases hki : k=i
      · subst k; simp [q87,hij]
      by_cases hkj : k=j
      · subst k; simp [q87,hij.symm]
      · simp [q87,hki,hkj,hf]
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.prod_ite_eq']
      split_ifs with h₁ h₂ h₂ <;> simp_all

lemma q89 {M : Type*} [AddCommMonoid M] (u : Finset ℕ) (i j a b : ℕ)
    (hij : i≠j) (hi : a≠0 → i∈u) (hj : b≠0 → j∈u)
    (f : ℕ → ℕ → M) (hf : ∀ k, f k 0 = 0) :
    (∑ k ∈ u, f k (q87 i j a b k)) = f i a + f j b :=
  q88 (M:=Multiplicative M) u i j a b hij hi hj f hf

lemma q90 (u : Finset ℕ) (d : ℕ) (m : ℕ → ℕ)
    (hd : 2≤d) (hsupport : ∀ j, j∉u → m j=0)
    (hpure : ∀ j∈u, j≠1 → j≠d → m j=0) :
    m = q87 d 1 (∑ j∈u, (j/d)*m j) (∑ j∈u, (j%d)*m j) := by
  have hf : m = q87 d 1 (m d) (m 1) := by
    funext j
    by_cases hjd : j=d
    · subst j; simp [q87]
    by_cases hj1 : j=1
    · subst j; simp [q87,show 1≠d by omega]
    · by_cases hj : j∈u
      · simp [q87,hjd,hj1,hpure j hj hj1 hjd]
      · simp [q87,hjd,hj1,hsupport j hj]
  have hdu : m d ≠ 0 → d∈u := fun h => not_not.mp (mt (hsupport d) h)
  have h1u : m 1 ≠ 0 → 1∈u := fun h => not_not.mp (mt (hsupport 1) h)
  have ha : (∑ j∈u, (j/d)*m j)=m d := by
    conv_lhs => arg 2; intro j; rw [congrFun hf j]
    rw [q89 u d 1 (m d) (m 1) (by omega) hdu h1u (fun j x => j/d*x) (by simp)]
    simp [Nat.div_self (by omega : 0<d),Nat.div_eq_of_lt (by omega : 1<d)]
  have hb : (∑ j∈u, (j%d)*m j)=m 1 := by
    conv_lhs => arg 2; intro j; rw [congrFun hf j]
    rw [q89 u d 1 (m d) (m 1) (by omega) hdu h1u (fun j x => j%d*x) (by simp)]
    simp [Nat.mod_eq_of_lt (by omega : 1<d)]
  rwa [ha,hb]

lemma q91 (p d n : ℕ) [Fact p.Prime] (hd : 0<d) (hdp : d≤p-1) :
    ∃ s≤n/d, s + padicValNat p s.factorial + padicValNat p (n-d*s).factorial = q43 p d n := by
  refine ⟨n/d,le_rfl,?_⟩
  have he : n-d*(n/d) = n%d := by
    have hm := Nat.mod_add_div n d
    omega
  have hp : p.Prime := Fact.out
  have hunit : ¬p ∣ (n%d).factorial :=
    fun h => (not_le.mpr (by have := Nat.mod_lt n hd; omega)) (hp.dvd_factorial.mp h)
  rw [he, padicValNat.eq_zero_of_not_dvd hunit, add_zero, q43]

lemma q92 (p d n : ℕ) [Fact p.Prime]
    (hd : 2≤d) (hdp : d≤p-1)
    (u : Finset ℕ) (m : ℕ → ℕ) (hsupport : ∀ j, j∉u → m j=0)
    (hpos : ∀ j∈u, 0<j) (hn : ∑ j∈u, j*m j=n)
    (he : q77 p u (fun j=>j/d) m = q43 p d n) :
    let s := Nat.find (q91 p d n (by omega) hdp)
    m = q87 d 1 s (n-d*s) ∨
      (q72 u m).natDegree < 2*n+s+(n-d*s) := by
  dsimp only
  let s := Nat.find (q91 p d n (by omega) hdp)
  let a := ∑ j∈u, (j/d)*m j
  let b := ∑ j∈u, (j%d)*m j
  change m = q87 d 1 s (n-d*s) ∨
    (q72 u m).natDegree < 2*n+s+(n-d*s)
  have hwt : d*a+b=n := by simpa [a,b,hn] using q74 u d m
  have hat : a≤n/d := (Nat.le_div_iff_mul_le (by omega : 0<d)).2 (by rw [mul_comm,←hwt]; omega)
  have hb : b=n-d*a := by omega
  have hav := q79 p d n (by omega) hdp u m hpos hn he
  change a + padicValNat p a.factorial + padicValNat p b.factorial = _ at hav
  have hsa : s≤a := by
    apply Nat.find_min'
    exact ⟨hat,hb ▸ hav⟩
  have hsum : (q72 u m).natDegree ≤ 2*n+(∑ j∈u,m j) := by
    simpa only [Finset.sum_add_distrib, ←Finset.mul_sum, hn] using q73 u m
  have hcount : (∑ j∈u,m j) ≤ a+b := q75 u d m hd hpos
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
  · have hc : (∑ j∈u,m j) < a+b := q76 u d m hd hpos h
    exact Or.inr (by omega)
  · have hz : ∀ j∈u, j≠1 → j≠d → m j=0 := by
      intro j hj h1 h2
      by_contra! hn
      exact h ⟨j,hj,by omega,h1,h2⟩
    have heq := q90 u d m hd hsupport hz
    change m=q87 d 1 a b at heq
    rw [heq,hb,hsa']
    exact Or.inl rfl

end SquareFactorial


namespace SquareFactorial

lemma q93 (p e : ℕ) [Fact p.Prime] (P : Polynomial ℚ) :
    ((p : Polynomial ℚ)^e * P).natDegree ≤ P.natDegree := by
  rw [←Polynomial.C_eq_natCast,←map_pow]
  exact Polynomial.natDegree_C_mul_le _ _

lemma q94 (p e j : ℕ) :
    (q23 p e j).coeff (2*j+1) = (p : ℚ)^e * ((j : ℚ)*(2*j+1))⁻¹ := by
  rw [q55,←Polynomial.C_eq_natCast,←map_pow, Polynomial.coeff_C_mul,q71]

lemma q95 (p e j : ℕ) [Fact p.Prime]
    (hb : q23 p e j ∈ q13 p) :
    (q61 p ⟨_,hb⟩).natDegree ≤ 2*j+1 := by
  refine (q85 p ⟨_,hb⟩).trans ?_
  change (q23 p e j).natDegree ≤ _
  rw [q55]
  exact (q93 p e _).trans (q70 j)

lemma q96 (p e j n : ℕ) [Fact p.Prime]
    (hb : q23 p e j ∈ q13 p)
    (hn : ¬p ∣ n) (ht : (p : ℚ)^e * ((j : ℚ)*(2*j+1))⁻¹ = (n : ℚ)⁻¹) :
    (q61 p ⟨_,hb⟩).natDegree = 2*j+1 := by
  refine le_antisymm (q95 p e j hb) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [q62]
  have h := q86 p n hn (q20 p n hn)
  convert h using 2
  apply Subtype.ext
  exact (q94 p e j).trans ht

lemma q97 (p m : ℕ) [Fact p.Prime] :
    ∃ a : q59 p, a≠0 ∧ q61 p (q80 p m) = Polynomial.C a := by
  let n := Nat.divMaxPow m.factorial p
  have hn : ¬p ∣ n := Nat.not_dvd_divMaxPow (Fact.out : p.Prime).one_lt (Nat.factorial_ne_zero _)
  let a : q58 p := ⟨_,q20 p n hn⟩
  have he : (q80 p m) = q60 p (Polynomial.C a) := by
    apply Subtype.ext
    rw [q82]
    change Polynomial.C ((n : ℚ)⁻¹) = (Polynomial.C a).map (q58 p).subtype
    simp [a]
  refine ⟨IsLocalRing.residue _ a,q86 p n hn _,?_⟩
  rw [he]
  simp [q61]

lemma q98 (p : ℕ) [Fact p.Prime] (u : Finset ℕ)
    (k m : ℕ → ℕ) (hb : ∀ j, q23 p (k j) j ∈ q13 p) :
    q61 p (q81 p u k m (fun j _ => hb j)) =
      ∏ j ∈ u, (q61 p ⟨_,hb j⟩)^(m j) * q61 p (q80 p (m j)) := by
  unfold q81
  rw [map_prod,← Finset.prod_attach u (fun j : ℕ =>
    (q61 p ⟨_,hb j⟩)^(m j) * q61 p (q80 p (m j)))]
  simp only [map_mul,map_pow]

lemma q99 (p e : ℕ) [Fact p.Prime] :
    q23 p e 0 ∈ q13 p := by
  simp [q23]

lemma q100 (p : ℕ) [Fact p.Prime] (u : Finset ℕ) (k : ℕ → ℕ)
    (hb : ∀ j, q23 p (k j) j ∈ q13 p)
    (i j a b : ℕ) (hij : i≠j) (hi : a≠0 → i∈u) (hj : b≠0 → j∈u)
    (hni : q61 p ⟨_,hb i⟩≠0) (hnj : q61 p ⟨_,hb j⟩≠0) :
    let R := q61 p (q81 p u k (q87 i j a b) (fun l _ => hb l))
    R ≠ 0 ∧ R.natDegree =
      a*(q61 p ⟨_,hb i⟩).natDegree + b*(q61 p ⟨_,hb j⟩).natDegree := by
  dsimp only
  rw [q98, q88 u i j a b hij hi hj
    (fun l c => (q61 p ⟨_,hb l⟩)^c * q61 p (q80 p c))]
  · obtain ⟨c,hc,hC⟩ := q97 p a
    obtain ⟨d,hd,hD⟩ := q97 p b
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
    have h : q80 p 0 = 1 := by
      apply Subtype.ext
      simp [q80]
    simp only [pow_zero, h, map_one, mul_one]

end SquareFactorial


namespace SquareFactorial

lemma q101 (p d : ℕ) [Fact p.Prime] (hp : 5≤p) (hd : 2*d+1=p) :
    (q61 p ⟨_,q31 p d 1 (by omega) hd (by decide)⟩).natDegree = 3 ∧
    (q61 p ⟨_,q31 p d d (by omega) hd (by omega)⟩).natDegree = 2*d+1 := by
  have hd0 : 0<d := by omega
  constructor
  · have hdiv : 1/d=0 := Nat.div_eq_of_lt (by omega)
    simp only [hdiv]
    exact q96 p 0 1 3 _
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) (by norm_num)
  · simp only [Nat.div_self hd0]
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    apply q96 p 1 d d _ (Nat.not_dvd_of_pos_of_lt hd0 (by omega))
    rw [show 2*(d:ℚ)+1 = p by exact_mod_cast hd,pow_one]
    field_simp

end SquareFactorial


namespace SquareFactorial

noncomputable def q102 (n : ℕ) (l : ℕ →₀ ℕ) : Polynomial ℚ :=
  ∏ j ∈ Icc 1 n, if j ∣ l j then q51 j^(l j/j) *
    algebraMap ℚ (Polynomial ℚ) (1/(l j/j).factorial) else 0

lemma q103 (n : ℕ) (l : ℕ →₀ ℕ) (h : ∀ j∈Icc 1 n, j∣l j) :
    q102 n l = q72 (Icc 1 n) (fun j => l j/j) := by
  unfold q102 q72
  apply Finset.prod_congr rfl
  intro j hj
  simp [h j hj, Polynomial.algebraMap_eq, one_div]

lemma q104 (n : ℕ) (l : ℕ →₀ ℕ) (h : ¬∀ j∈Icc 1 n, j∣l j) :
    q102 n l = 0 := by
  push Not at h
  obtain ⟨j,hj,h⟩ := h
  exact Finset.prod_eq_zero hj (if_neg h)

lemma q105 (n : ℕ) (l : ℕ →₀ ℕ)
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

lemma q106 (n : ℕ) (a b : ℕ →₀ ℕ)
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

lemma q107 (d n a b : ℕ) (hd : 2≤d) (hw : d*a+b=n) :
    (a≠0 → d ∈ Icc 1 n) ∧ (b≠0 → 1 ∈ Icc 1 n) := by
  constructor
  · intro ha
    have hl := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero ha)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro hb
    exact mem_Icc.mpr ⟨le_rfl,by omega⟩

lemma q108 (d n a b : ℕ) (hd : 2≤d) (hw : d*a+b=n) :
    ∃ l ∈ (Icc 1 n).finsuppAntidiag n,
      (∀ j∈Icc 1 n, j∣l j) ∧ (fun j => l j/j) = q87 d 1 a b := by
  classical
  obtain ⟨ha,hb⟩ := q107 d n a b hd hw
  let m := q87 d 1 a b
  have hs : ∀ j, j*m j≠0 → j∈Icc 1 n := by
    intro j hj
    by_cases h : j=d
    · subst j; apply ha; intro h; simp [m,q87,h] at hj
    by_cases h1 : j=1
    · subst j; apply hb; intro hh; simp [m,q87,h,hh] at hj
    · simp [m,q87,h,h1] at hj
  refine ⟨Finsupp.onFinset (Icc 1 n) (fun j => j*m j) hs, ?_, ?_, ?_⟩
  · apply Finset.mem_finsuppAntidiag.mpr
    refine ⟨?_,Finsupp.support_onFinset_subset⟩
    change (∑ j∈Icc 1 n, j*(q87 d 1 a b j)) = n
    rw [q89 (Icc 1 n) d 1 a b (by omega) ha hb (fun j c => j*c) (by simp),one_mul,hw]
  · intro j hj
    exact dvd_mul_right j (m j)
  · funext j
    change (j*m j)/j = m j
    rcases Nat.eq_zero_or_pos j with rfl|h
    · simp [m,q87,show 0≠d by omega]
    · rw [Nat.mul_div_cancel_left _ h]

lemma q109 (p d n a b : ℕ) (hd : 2≤d) (hw : d*a+b=n) :
    q77 p (Icc 1 n) (fun j => j/d) (q87 d 1 a b) =
      a + padicValNat p a.factorial + padicValNat p b.factorial := by
  obtain ⟨ha,hb⟩ := q107 d n a b hd hw
  unfold q77
  rw [q89 _ d 1 a b (by omega) ha hb
    (fun j c => (j/d)*c + padicValNat p c.factorial) (by simp)]
  simp [Nat.div_self (by omega : 0<d),Nat.div_eq_of_lt (by omega : 1<d)]

lemma q110 (p d n : ℕ) [Fact p.Prime]
    (hd : 0<d) (hdp : d≤p-1) (hb : ∀ j, 0<j → q23 p (j/d) j ∈ q13 p)
    (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j k : ℕ, (Q (j+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^2 * (Q j).eval (i : ℚ)) :
    ∃ h : (p : Polynomial ℚ)^(q43 p d n)*Q n ∈ q13 p,
      q61 p ⟨_,h⟩ = ∑ l ∈ ((Icc 1 n).finsuppAntidiag n).attach,
        q61 p ⟨_,q57 p d n hd hdp hb l l.property⟩ := by
  let A := ((Icc 1 n).finsuppAntidiag n).attach.sum fun l =>
      (⟨_,q57 p d n hd hdp hb l l.property⟩ : q13 p)
  have hA : (A : Polynomial ℚ) = (p : Polynomial ℚ)^(q43 p d n)*Q n := by
    change (q13 p).subtype A = _
    unfold A
    rw [map_sum,q52 Q h0 hQ n,Finset.mul_sum]
    change (∑ l ∈ ((Icc 1 n).finsuppAntidiag n).attach,
      (p : Polynomial ℚ)^(q43 p d n)*q102 n l.val) =
      ∑ l ∈ (Icc 1 n).finsuppAntidiag n,
      (p : Polynomial ℚ)^(q43 p d n)*q102 n l
    exact Finset.sum_attach _ (fun l => (p : Polynomial ℚ)^(q43 p d n)*q102 n l)
  refine ⟨hA ▸ A.property,?_⟩
  have he : (⟨_,hA ▸ A.property⟩ : q13 p) = A := Subtype.ext hA.symm
  rw [he]
  exact map_sum _ _ _

end SquareFactorial

namespace SquareFactorial

lemma q111 (p d n : ℕ) [Fact p.Prime]
    (hd : 0<d) (hdp : d≤p-1)
    (hb : ∀ j, 0<j → q23 p (j/d) j ∈ q13 p)
    (k : ℕ → ℕ) (hk : ∀ j, q23 p (k j) j ∈ q13 p)
    (l : ℕ →₀ ℕ) (hl : l ∈ (Icc 1 n).finsuppAntidiag n)
    (hgood : ∀ j∈Icc 1 n, j∣l j)
    (hle : q77 p (Icc 1 n) k (fun j => l j/j) ≤ q43 p d n) :
    q61 p ⟨_,q57 p d n hd hdp hb l hl⟩ =
      if q43 p d n = q77 p (Icc 1 n) k (fun j => l j/j)
      then q61 p (q81 p (Icc 1 n) k (fun j => l j/j) (fun j _ => hk j))
      else 0 := by
  obtain ⟨h,he⟩ := q84 p (Icc 1 n) k (fun j => l j/j)
    (fun j _ => hk j) (q43 p d n) hle
  have hc : (⟨_,q57 p d n hd hdp hb l hl⟩ : q13 p) =
      ⟨_,h⟩ := Subtype.ext (congrArg ((p : Polynomial ℚ)^(q43 p d n) * ·)
        (q103 n l hgood))
  exact hc.symm ▸ he

theorem q112 (p d : ℕ) [Fact p.Prime] (hp : 5≤p)
    (hd : 2*d+1=p)
    (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j k : ℕ, (Q (j+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^2 * (Q j).eval (i : ℚ)) (n : ℕ) :
    (q17 (Q n)).factorization p = q43 p d n := by
  classical
  have hd2 : 2≤d := by omega
  have hd0 : 0<d := by omega
  have hdp : d≤p-1 := by omega
  have hb (j : ℕ) (hj : 0<j) := q31 p d j (by omega) hd hj
  let k := fun j => j/d
  have hk (j : ℕ) : q23 p (k j) j ∈ q13 p := by
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · exact q99 _ _
    · exact hb j hj
  obtain ⟨hQloc,hQsum⟩ := q110 p d n hd0 hdp hb Q h0 hQ
  apply q67 p _ (Q n) hQloc
  rw [hQsum]
  let s := Nat.find (q91 p d n hd0 hdp)
  let t := n-d*s
  let D := 2*n+s+t
  have hspec : s≤n/d ∧ s + padicValNat p s.factorial + padicValNat p t.factorial =
      q43 p d n := Nat.find_spec (q91 p d n hd0 hdp)
  have hwt : d*s+t=n := Nat.add_sub_of_le (by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hd0).mp hspec.1)
  obtain ⟨v,hv,hvdiv,hvm⟩ := q108 d n s t hd2 hwt
  let V : {l // l ∈ (Icc 1 n).finsuppAntidiag n} := ⟨v,hv⟩
  let R (l : {l // l ∈ (Icc 1 n).finsuppAntidiag n}) :=
    q61 p ⟨_,q57 p d n hd0 hdp hb l l.property⟩
  have hR (l : {l // l ∈ (Icc 1 n).finsuppAntidiag n})
      (hgood : ∀ j∈Icc 1 n, j∣l.val j) :
      R l = if q43 p d n = q77 p (Icc 1 n) k (fun j => l.val j/j)
        then q61 p (q81 p (Icc 1 n) k (fun j => l.val j/j) (fun j _ => hk j))
        else 0 := by
    have hwt := (q105 n l l.property hgood).1
    apply q111 p d n hd0 hdp hb k hk l l.property hgood
    simpa only [q77,k,id_eq,hwt] using
      q47 p d hd0 hdp (Icc 1 n) id (fun j => l.val j/j) (fun j hj => (mem_Icc.mp hj).1)
  have htop : (R V).coeff D ≠ 0 := by
    have hspec' := (q109 p d n s t hd2 hwt).trans hspec.2
    have hRV := hR V hvdiv
    change R V = _ at hRV
    dsimp only [V] at hRV
    rw [hvm] at hRV
    change q77 p (Icc 1 n) k (q87 d 1 s t) = q43 p d n at hspec'
    rw [if_pos hspec'.symm] at hRV
    obtain ⟨hs,ht⟩ := q107 d n s t hd2 hwt
    obtain ⟨h1,hdg⟩ := q101 p d hp hd
    change (q61 p ⟨_,hk 1⟩).natDegree = 3 at h1
    change (q61 p ⟨_,hk d⟩).natDegree = 2*d+1 at hdg
    have hn1 : q61 p ⟨_,hk 1⟩ ≠ 0 := by intro hz; simp [hz] at h1
    have hnd : q61 p ⟨_,hk d⟩ ≠ 0 := by intro hz; simp [hz] at hdg
    obtain ⟨hne,hdeg⟩ := q100 p (Icc 1 n) k hk d 1 s t (by omega) hs ht hnd hn1
    rw [hdg,h1] at hdeg
    have hD : s*(2*d+1)+t*3 = D := by
      dsimp [D]
      rw [←hwt]
      ring
    rw [hD] at hdeg
    rw [hRV,←hdeg,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne
  suffices hcoeff : (∑ l ∈ ((Icc 1 n).finsuppAntidiag n).attach, R l).coeff D ≠ 0 by
    intro hz
    apply hcoeff
    simpa only [R,Polynomial.coeff_zero] using congrArg (fun P : Polynomial (q59 p) => P.coeff D) hz
  simp only [Polynomial.finsetSum_coeff]
  change (∑ l∈((Icc 1 n).finsuppAntidiag n).attach, (R l).coeff D) ≠ 0
  rw [Finset.sum_eq_single_of_mem V (Finset.mem_attach _ _)]; exact htop
  intro l hl hne
  by_cases hgood : ∀ j∈Icc 1 n, j∣l.val j
  · rw [hR l hgood]
    split_ifs with he
    · have ⟨hn,hsupp⟩ := q105 n l l.property hgood
      rcases q92 p d n hd2 hdp (Icc 1 n) (fun j => l.val j/j)
          hsupp (fun j hj => (mem_Icc.mp hj).1) hn he.symm with hcanon | hlt
      · exact False.elim (hne (Subtype.ext (q106 n l v l.property hv hgood hvdiv (hcanon.trans hvm.symm))))
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine lt_of_le_of_lt ((q85 p _).trans ?_) hlt
        rw [q83]
        exact q93 _ _ _
    · simp
  · have hr : (⟨_,q57 p d n hd0 hdp hb l l.property⟩ : q13 p)=0 := by
      apply Subtype.ext
      change (p : Polynomial ℚ)^(q43 p d n)*q102 n l=0
      rw [q104 n l hgood,mul_zero]
    change (q61 p ⟨_,q57 p d n hd0 hdp hb l l.property⟩).coeff D = 0
    rw [hr,map_zero,Polynomial.coeff_zero]

end SquareFactorial


namespace SquareFactorial
private lemma q113 {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι) (w : ι → ℕ) :
    (∑ i∈s, padicValNat p (w i).factorial) ≤ padicValNat p (∑ i∈s,w i).factorial := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (Nat.add_le_add_left ih _).trans (q48 p _ _)

/-- For any partition containing a part of size at least two, its multiplicity factorials
have strictly smaller total binary valuation than the factorial of its weight. -/
theorem q114 (s : Finset ℕ) (m : ℕ → ℕ)
    (hs : ∀ j∈s, 0<j) (ht : ∃ j : ℕ, j∈s ∧ 2≤j ∧ 0 < m j) :
    (∑ j∈s, padicValNat 2 (m j).factorial) <
      padicValNat 2 (∑ j∈s, j*m j).factorial := by
  obtain ⟨j,hj,hj2,hm⟩ := ht
  refine lt_of_lt_of_le ?_ (q113 2 s (fun j => j*m j))
  apply Finset.sum_lt_sum
  · intro i hi
    exact q44 2 (Nat.le_mul_of_pos_left _ (hs i hi))
  · refine ⟨j,hj,?_⟩
    have hval := q44 2 (Nat.mul_le_mul_right (m j) hj2)
    rw [padicValNat_factorial_mul] at hval
    omega


end SquareFactorial


namespace SquareFactorial

local instance threePrimeWork : Fact (Nat.Prime 3) := ⟨by decide⟩

lemma q115 (p : ℕ) [Fact p.Prime] (k : ℕ → ℕ)
    (hk1 : k 1=1) (hb : ∀ j, 0<j → q23 p j j ∈ q13 p)
    (hk : ∀ j, q23 p (k j) j ∈ q13 p)
    (hunit : q61 p ⟨_,hk 1⟩ ≠ 0)
    (hbudget : ∀ (u : Finset ℕ) (m : ℕ → ℕ), (∀ j∈u,0<j) →
      q77 p u k m ≤ q43 p 1 (∑ j∈u,j*m j))
    (hstrict : ∀ (u : Finset ℕ) (m : ℕ → ℕ), (∀ j∈u,0<j) →
      (∃ j : ℕ, j∈u ∧ 2≤j ∧ 0 < m j) →
      q77 p u k m < q43 p 1 (∑ j∈u,j*m j))
    (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j n : ℕ, (Q (j+1)).eval (n : ℚ) =
      ∑ i∈Icc 1 n, (i : ℚ)^2*(Q j).eval (i : ℚ)) (n : ℕ) :
    (q17 (Q n)).factorization p = q43 p 1 n := by
  classical
  by_cases hn : n=0
  · subst n; simp [h0,q17,q43]
  have hs (j : ℕ) (hj : 0<j) : q23 p (j/1) j ∈ q13 p := by simpa using hb j hj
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
  obtain ⟨hlocal,hsum⟩ := q110 p 1 n (by decide) hd hs Q h0 hQ
  apply q67 p _ (Q n) hlocal
  rw [hsum]
  let R (l : {l // l ∈ u.finsuppAntidiag n}) :=
    q61 p ⟨_,q57 p 1 n (by decide) hd hs l l.property⟩
  change (∑ l ∈ (u.finsuppAntidiag n).attach, R l) ≠ 0
  have hu (j : ℕ) (hj : j ∈ u) : 0<j := (mem_Icc.mp hj).1
  have hR (l : {l // l ∈ u.finsuppAntidiag n})
      (hgood : ∀ j ∈ u, j∣l.val j) :
      R l = if q43 p 1 n = q77 p u k (fun j => l.val j/j) then
        q61 p (q81 p u k (fun j => l.val j/j) (fun j _ => hk j)) else 0 := by
    have hwt := (q105 n l l.property hgood).1
    apply q111 p 1 n (by decide) hd hs k hk l l.property hgood
    simpa only [u,hwt] using hbudget u (fun j => l.val j/j) hu
  have hpole : q77 p u k (fun j => v j/j) = q43 p 1 n := by
    unfold q77
    rw [Finset.sum_eq_single_of_mem 1 h1]
    · simp [v,hk1,q43]
    · intro j hj hj1
      simp [v,Finsupp.single_eq_of_ne hj1]
  rw [Finset.sum_eq_single_of_mem V (Finset.mem_attach _ _)]
  · have he := hR V hvdiv
    dsimp only [V] at he
    rw [if_pos hpole.symm] at he
    rw [he,q98,Finset.prod_eq_single_of_mem 1 h1]
    · obtain ⟨z,hz,hC⟩ := q97 p n
      simpa [v,hC] using mul_ne_zero (pow_ne_zero n hunit) (Polynomial.C_ne_zero.mpr hz)
    · intro j hj hj1
      have hone : q80 p 0=1 := by
        apply Subtype.ext
        simp [q80]
      simp [v,Finsupp.single_eq_of_ne hj1,hone]
  · intro l hl hne
    by_cases hgood : ∀ j∈u, j∣l.val j
    · rw [hR l hgood]
      have ⟨hwt,hsupp⟩ := q105 n l l.property hgood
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
        apply q106 n l v l.property hv hgood hvdiv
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
    · have hz : (⟨_,q57 p 1 n (by decide) hd hs l l.property⟩ : q13 p)=0 := by
        apply Subtype.ext
        change (p : Polynomial ℚ)^(q43 p 1 n)*q102 n l=0
        rw [q104 n l hgood,mul_zero]
      change q61 p ⟨_,q57 p 1 n (by decide) hd hs l l.property⟩ = 0
      rw [hz,map_zero]

end SquareFactorial

namespace SquareFactorial

lemma q116 (p : ℕ) [Fact p.Prime] (u : Finset ℕ) (k m : ℕ → ℕ)
    (hu : ∀ j∈u,0<j) (hk : ∀ j∈u,k j≤j) :
    q77 p u k m ≤ q43 p 1 (∑ j∈u,j*m j) := by
  have hp : p.Prime := Fact.out
  have htwo := hp.two_le
  have hle := q47 p 1 (by decide) (by omega) u id m hu
  simp only [id_eq,Nat.div_one] at hle
  apply le_trans _ hle
  exact Finset.sum_le_sum fun j hj =>
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (hk j hj)) _

lemma q117 :
    q61 2 ⟨_,q32 1 (by decide)⟩ ≠ 0 := by
  let P : q13 2 := ⟨_,q32 1 (by decide)⟩
  have hc : (q23 2 1 1).coeff 2=1 := by
    norm_num [q23,q9,Finset.mul_sum,Finset.sum_range_succ,
      Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
      ←mul_assoc,bernoulli'_zero,bernoulli'_one,bernoulli'_two,Nat.choose]
  intro hz
  have he := congrArg (fun A : Polynomial (q59 2) => A.coeff 2) hz
  change (q61 2 P).coeff 2 = _ at he
  rw [q62,Polynomial.coeff_zero] at he
  have hunit := q86 2 1 (by decide) (q20 2 1 (by decide))
  apply hunit
  convert he using 2
  apply Subtype.ext
  simpa [P] using hc.symm

lemma q118 (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j n : ℕ, (Q (j+1)).eval (n : ℚ) =
      ∑ i∈Icc 1 n, (i : ℚ)^2*(Q j).eval (i : ℚ)) (n : ℕ) :
    (q17 (Q n)).factorization 2 = q43 2 1 n := by
  have hb (j : ℕ) : q23 2 j j ∈ q13 2 := by
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · exact q99 _ _
    · exact q32 j hj
  apply q115 2 id rfl q32 hb q117
    (fun u m hu => q116 2 u id m hu (by simp)) _ Q h0 hQ n
  intro u m hu hj
  simp only [q77, id_eq, sum_add_distrib, q43, Nat.div_one]
  exact Nat.add_lt_add_left (q114 u m hu hj) _

def q119 (j : ℕ) : ℕ := if 2≤j then j-1 else j

lemma q120 (j : ℕ) : q23 3 (q119 j) j ∈ q13 3 := by
  unfold q119
  split_ifs with h
  · exact q33 j h
  · interval_cases j
    · exact q99 _ _
    · exact q29 3 1 (by decide) (by decide)

lemma q121 : q61 3 ⟨_,q120 1⟩ ≠ 0 := by
  have h := q96 3 1 1 1 (q29 3 1 (by decide) (by decide))
    (by decide) (by norm_num)
  change (q61 3 ⟨_,q120 1⟩).natDegree = 3 at h
  intro hz
  simp [hz] at h

lemma q122 (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j n : ℕ, (Q (j+1)).eval (n : ℚ) =
      ∑ i∈Icc 1 n, (i : ℚ)^2*(Q j).eval (i : ℚ)) (n : ℕ) :
    (q17 (Q n)).factorization 3 = q43 3 1 n := by
  have hb (j : ℕ) (hj : 0<j) : q23 3 j j ∈ q13 3 := by
    simpa only [Nat.div_one] using q31 3 1 j (by decide) (by decide) hj
  have hk (j : ℕ) : q119 j ≤ j := by
    unfold q119
    split_ifs <;> omega
  apply q115 3 q119 (by decide) hb q120
    q121 (fun u m hu => q116 3 u _ m hu (fun j _ => hk j)) _ Q h0 hQ n
  intro u m hu hj
  simp only [q77,sum_add_distrib,q43,Nat.div_one]
  have hs : (∑ j∈u, q119 j*m j) < ∑ j∈u,j*m j := by
    obtain ⟨a,ha,ha2,hma⟩ := hj
    apply Finset.sum_lt_sum
    · intro j hj
      exact Nat.mul_le_mul_right _ (hk j)
    · refine ⟨a,ha,?_⟩
      rw [q119,if_pos ha2]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hma
  have hv : (∑ j∈u, padicValNat 3 (m j).factorial) ≤
      padicValNat 3 (∑ j∈u,j*m j).factorial := by
    apply le_trans _ (q113 3 u (fun j => j*m j))
    exact Finset.sum_le_sum fun j hj => q44 3 (Nat.le_mul_of_pos_left _ (hu j hj))
  exact Nat.add_lt_add_of_lt_of_le hs hv

theorem q123 (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j n : ℕ, (Q (j+1)).eval (n : ℚ) =
      ∑ i∈Icc 1 n, (i : ℚ)^2*(Q j).eval (i : ℚ)) (n p : ℕ) (hp : p.Prime) :
    (q17 (Q n)).factorization p = q43 p (p/2) n := by
  by_cases h2 : p=2
  · subst p; exact q118 Q h0 hQ n
  by_cases h3 : p=3
  · subst p; exact q122 Q h0 hQ n
  have hp5 : 5≤p := by
    have := hp.two_le
    by_contra! hp'
    interval_cases p <;> simp_all
    exact (by decide : ¬Nat.Prime 4) hp
  have hodd : 2*(p/2)+1=p := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two h2
    omega
  letI : Fact p.Prime := ⟨hp⟩
  exact q112 p (p/2) hp5 hodd Q h0 hQ n

end SquareFactorial


namespace SquareFactorial

lemma q124 (p q : ℕ) [Fact p.Prime] :
    (∑ᶠ k : ℕ, q / p^k) = q + padicValNat p q.factorial := by
  let b := Nat.log p q + 1
  have hp : p.Prime := Fact.out
  have hbound : q<p^b := Nat.lt_pow_succ_log_self hp.one_lt q
  have hsupport : Function.support (fun k : ℕ => q / p^k) ⊆ range b := by
    intro k hk
    apply mem_range.mpr
    by_contra! h
    exact hk (Nat.div_eq_of_lt (hbound.trans_le (Nat.pow_le_pow_right hp.pos h)))
  rw [finsum_eq_finsetSum_of_support_subset _ hsupport]
  have h0 : 0∈range b := mem_range.mpr (by dsimp [b]; omega)
  have hI : (range b).erase 0 = Ico 1 b := by
    ext k
    simp only [mem_erase,mem_range,mem_Ico]
    omega
  have hb : Nat.log p q < b := by dsimp [b]; omega
  rw [←Finset.sum_erase_add _ _ h0,hI,←padicValNat_factorial hb,pow_zero,Nat.div_one,add_comm]

lemma q125 (D m : ℕ) (hD : D≠0)
    (hf : ∀ p : ℕ, p.Prime → D.factorization p = q43 p (p/2) m) :
    D = ∏ᶠ (p : ℕ) (_ : p.Prime), p^(∑ᶠ k : ℕ, m/((p/2)*p^k)) := by
  classical
  have h (p : ℕ) (hp : p.Prime) :
      (∑ᶠ k : ℕ, m/((p/2)*p^k)) = D.factorization p := by
    letI : Fact p.Prime := ⟨hp⟩
    simp only [←Nat.div_div_eq_div_mul]
    rw [q124,hf p hp,q43]
  have he : (∏ᶠ (p : ℕ) (_ : p.Prime), p^(∑ᶠ k : ℕ, m/((p/2)*p^k))) =
      ∏ᶠ p : ℕ, p^(D.factorization p) := by
    apply congrArg finprod
    funext p
    rw [finprod_eq_if]
    by_cases hp : p.Prime
    · rw [if_pos hp,h p hp]
    · rw [if_neg hp,Nat.factorization_eq_zero_of_not_prime _ hp,pow_zero]
  rw [he]
  have hs : Function.mulSupport (fun p : ℕ => p^(D.factorization p)) ⊆ D.primeFactors := by
    intro p hp
    change p∈D.factorization.support
    rw [Finsupp.mem_support_iff]
    intro hz
    exact hp (by simp [hz])
  rw [finprod_eq_prod_of_mulSupport_subset _ hs, Nat.prod_primeFactors_prod_factorization]
  exact (Nat.prod_factorization_pow_eq_self hD).symm

end SquareFactorial




namespace OMA.S_oeis_a202367

open Finset

private lemma q126 (k n : ℕ) (hk : 0 < k) :
    (powSumPoly1 k).eval (n : ℚ) = ∑ i ∈ Icc 1 n, (i : ℚ)^k := by
  rw [powSumPoly1, Polynomial.eval_comp]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hset : Icc 1 n = (range (n+1)).erase 0 := by
    ext i
    simp only [mem_Icc,mem_erase,mem_range]
    omega
  have hs := Finset.sum_erase_add (range (n+1)) (fun i : ℕ => (i : ℚ)^k)
    (mem_range.mpr (by omega : 0<n+1))
  simp only [Nat.cast_zero,zero_pow hk.ne',add_zero] at hs
  rw [hset,hs]
  rw [sum_range_pow]
  simp only [powSumPoly,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    Nat.cast_add,Nat.cast_one]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma q127 (m n : ℕ) :
    (qpoly (m+1)).eval (n : ℚ) = ∑ i ∈ Icc 1 n, (i : ℚ)^2 * (qpoly m).eval (i : ℚ) := by
  rw [qpoly,sumOp]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  have he : (∑ k ∈ (qpoly m).support, (qpoly m).coeff k * (powSumPoly1 (k+2)).eval (n : ℚ)) =
      ∑ k ∈ (qpoly m).support, (qpoly m).coeff k * ∑ i ∈ Icc 1 n, (i : ℚ)^(k+2) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [q126 (k+2) n (by omega)]
  rw [he]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  conv_rhs => rw [←(qpoly m).sum_C_mul_X_pow_eq]
  simp only [Polynomial.sum,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [pow_add]
  ring

lemma q128 (P : Polynomial ℚ) :
    P.support.lcm (fun k => (P.coeff k).den) = SquareFactorial.q17 P := by
  unfold SquareFactorial.q17
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    exact Finset.dvd_lcm (P.supp_subset_range_natDegree_succ hi)
  apply Finset.lcm_dvd
  intro i hi
  by_cases hm : i ∈ P.support
  · exact Finset.dvd_lcm hm
  · rw [Polynomial.notMem_support_iff.mp hm]
    exact one_dvd _

end OMA.S_oeis_a202367

namespace OMA.S_oeis_a202367

theorem q129 : ∀ n : ℕ, 1 ≤ n →
    a n = ∏ᶠ (p : ℕ) (_ : p.Prime), p ^ (∑ᶠ k : ℕ, (n - 1) / ((p / 2) * p ^ k)) := by
  intro n hn
  rw [a,q128]
  apply SquareFactorial.q125 _ _ (SquareFactorial.q18 _)
  intro p hp
  exact SquareFactorial.q123 qpoly rfl q127 (n-1) p hp

end OMA.S_oeis_a202367

theorem OMA.solution : type_of% @OMA.S_oeis_a202367.main :=
  OMA.S_oeis_a202367.q129
