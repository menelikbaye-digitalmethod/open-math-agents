import OMAStatements.S_oeis_a182818
import Mathlib

/-!
Proof of Arndt's conjecture in A182818 for every s >= 1, by logarithmic derivatives
(F' = G*F, written `LD F G`), with no logarithms of power series:
* `T_eq`: sigma(s*n) = Sum_{d|s, d|n} moebius(d)*d*sigma(s/d)*sigma(n/d), by strong induction on s,
  peeling off the full power of a prime p dividing s (coprime splitting of divisor sums and the
  p-local identity sigma(p^(a+b)) = sigma(p^a)sigma(p^b) - p*sigma(p^(a-1))sigma(p^(b-1)));
* `ld_eta`: eta(x^d)' = Geta(d)*eta(x^d) with coeff_i Geta(d) = -d*sigma((i+1)/d) for d | i+1,
  via the finite products over k <= n+1 (whose coefficients up to x^(n+1) are those of eta);
* `ld_mul`, `ld_inv`, `ld_zpow`, `ld_prod`: the log-derivative rules, so the right side B
  satisfies B' = (Sum_d e_d*Geta(d))*B, and by `T_eq` the series Sum_d e_d*Geta(d) has
  coefficients sigma(s*(i+1));
* `ld_A`: the chain rule for exp gives A' = (Sum_i sigma(s*(i+1)) x^i)*A;
* `ld_unique`: two solutions with the same constant term 1 coincide.
-/

namespace A182818P

open ArithmeticFunction Finset

lemma sum_divisors_coprime_mul {A B : ℕ} (h : A.Coprime B) (f : ℕ → ℤ) :
    ∑ d ∈ (A * B).divisors, f d = ∑ a ∈ A.divisors, ∑ b ∈ B.divisors, f (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image (h.mul_injOn_divisors), Finset.sum_product]

/-- geometric sum G k = 1 + p + ... + p^k -/
lemma plocal_poly (q : ℤ) (hq : q - 1 ≠ 0) (a b : ℕ) :
    (∑ i ∈ range (a + 1 + b + 1 + 1), q ^ i) =
      (∑ i ∈ range (a + 1 + 1), q ^ i) * (∑ i ∈ range (b + 1 + 1), q ^ i)
        - q * ((∑ i ∈ range (a + 1), q ^ i) * (∑ i ∈ range (b + 1), q ^ i)) := by
  have hG : ∀ k, (∑ i ∈ range k, q ^ i) * (q - 1) = q ^ k - 1 := fun k => geom_sum_mul q k
  apply mul_right_cancel₀ (pow_ne_zero 2 hq)
  have h1 := hG (a + 1 + b + 1 + 1)
  have h2 := hG (a + 1 + 1)
  have h3 := hG (b + 1 + 1)
  have h4 := hG (a + 1)
  have h5 := hG (b + 1)
  linear_combination (q - 1) * h1 - ((∑ i ∈ range (b + 1 + 1), q ^ i) * (q - 1)) * h2
    - (q ^ (a + 1 + 1) - 1) * h3 + q * ((∑ i ∈ range (b + 1), q ^ i) * (q - 1)) * h4
    + q * (q ^ (a + 1) - 1) * h5

lemma plocal {p : ℕ} (hp : p.Prime) (a b : ℕ) (ha : 1 ≤ a) :
    ∑ i ∈ range (a + 1), (moebius (p ^ i) : ℤ) * (p ^ i : ℕ) * (sigma 1 (p ^ (a - i)) : ℤ) *
        (if i ≤ b then (sigma 1 (p ^ (b - i)) : ℤ) else 0)
      = sigma 1 (p ^ (a + b)) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : ∀ i ∈ range a, (moebius (p ^ (i + 1 + 1)) : ℤ) * (p ^ (i + 1 + 1) : ℕ) *
      (sigma 1 (p ^ (a + 1 - (i + 1 + 1))) : ℤ) *
        (if i + 1 + 1 ≤ b then (sigma 1 (p ^ (b - (i + 1 + 1))) : ℤ) else 0) = 0 := by
    intro i _
    rw [moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
    simp
  rw [Finset.sum_eq_zero hz, zero_add]
  have hq : (p : ℤ) - 1 ≠ 0 := by
    have := hp.two_le
    omega
  rcases b with _ | b
  · simp [moebius_apply_prime hp]
  · simp only [moebius_apply_prime hp, pow_zero, pow_one, moebius_apply_one, Nat.cast_one,
      Int.cast_one, Int.cast_neg, one_mul, Nat.sub_zero, if_pos (Nat.zero_le _),
      if_pos (show 0 + 1 ≤ b + 1 by omega)]
    simp only [sigma_one_apply_prime_pow hp, Nat.cast_sum, Nat.cast_pow]
    rw [show a + 1 - (0 + 1) = a by omega, show b + 1 - (0 + 1) = b by omega,
      show a + 1 + (b + 1) + 1 = a + 1 + b + 1 + 1 by omega, plocal_poly (p : ℤ) hq a b]
    rw [zero_add, pow_one, moebius_apply_prime hp]
    ring


/-- the Möbius divisor sum of the sigma(m n) identity -/
noncomputable def T (s n : ℕ) : ℤ :=
  ∑ d ∈ s.divisors, (moebius d : ℤ) * (d : ℤ) * (sigma 1 (s / d) : ℤ) *
    (if d ∣ n then (sigma 1 (n / d) : ℤ) else 0)

lemma term {p : ℕ} (hp : p.Prime) (a b s' n' : ℕ) (hs'p : ¬ p ∣ s') (hn'p : ¬ p ∣ n')
    (i : ℕ) (hi : i ≤ a) (d : ℕ) (hd : d ∣ s') (hs' : s' ≠ 0) :
    (moebius (p ^ i * d) : ℤ) * ((p ^ i * d : ℕ) : ℤ) * (sigma 1 (p ^ a * s' / (p ^ i * d)) : ℤ) *
        (if p ^ i * d ∣ p ^ b * n' then (sigma 1 (p ^ b * n' / (p ^ i * d)) : ℤ) else 0)
      = ((moebius (p ^ i) : ℤ) * (p ^ i : ℕ) * (sigma 1 (p ^ (a - i)) : ℤ) *
          (if i ≤ b then (sigma 1 (p ^ (b - i)) : ℤ) else 0)) *
        ((moebius d : ℤ) * (d : ℤ) * (sigma 1 (s' / d) : ℤ) *
          (if d ∣ n' then (sigma 1 (n' / d) : ℤ) else 0)) := by
  have hpc : ∀ m, ¬ p ∣ m → ∀ k, (p ^ k).Coprime m := fun m hm k =>
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  have hdp : ¬ p ∣ d := fun h => hs'p (h.trans hd)
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hs')
  have hpi : 0 < p ^ i := pow_pos hp.pos i
  obtain ⟨t, rfl⟩ := hd
  have htp : ¬ p ∣ t := fun h => hs'p (h.trans (Dvd.intro_left d rfl))
  have hdiv1 : p ^ a * (d * t) / (p ^ i * d) = p ^ (a - i) * t := by
    apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos hpi hd0)
    have : p ^ a = p ^ (a - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
    rw [this]; ring
  rw [isMultiplicative_moebius.map_mul_of_coprime (hpc d hdp i), hdiv1,
    isMultiplicative_sigma.map_mul_of_coprime (hpc t htp (a - i)),
    Nat.mul_div_cancel_left t hd0]
  by_cases hc : i ≤ b ∧ d ∣ n'
  · obtain ⟨hib, u, rfl⟩ := hc
    have hup : ¬ p ∣ u := fun h => hn'p (h.trans (Dvd.intro_left d rfl))
    have hdiv2 : p ^ b * (d * u) / (p ^ i * d) = p ^ (b - i) * u := by
      apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos hpi hd0)
      have : p ^ b = p ^ (b - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel hib]
      rw [this]; ring
    rw [if_pos (Nat.mul_dvd_mul (pow_dvd_pow p hib) (Dvd.intro u rfl)), if_pos hib,
      if_pos (Dvd.intro u rfl), hdiv2, isMultiplicative_sigma.map_mul_of_coprime (hpc u hup _),
      Nat.mul_div_cancel_left u hd0]
    push_cast; ring
  · have hnd : ¬ p ^ i * d ∣ p ^ b * n' := by
      intro h
      apply hc
      constructor
      · have h1 : p ^ i ∣ p ^ b * n' := (Dvd.intro d rfl).trans h
        have h2 : p ^ i ∣ p ^ b := (hpc n' hn'p i).dvd_of_dvd_mul_right h1
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h2
      · have h1 : d ∣ p ^ b * n' := (Dvd.intro_left _ rfl).trans h
        exact ((hpc d hdp b).symm).dvd_of_dvd_mul_left h1
    rw [if_neg hnd]
    by_cases hib : i ≤ b
    · have hdn : ¬ d ∣ n' := fun h => hc ⟨hib, h⟩
      rw [if_neg hdn]; ring
    · rw [if_neg hib]; ring

theorem T_eq : ∀ s : ℕ, 0 < s → ∀ n : ℕ, 0 < n → T s n = sigma 1 (s * n) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs n hn
    by_cases h1 : s = 1
    · subst h1
      simp [T]
    obtain ⟨p, hp, hps⟩ : ∃ p, p.Prime ∧ p ∣ s := ⟨s.minFac, Nat.minFac_prime h1, Nat.minFac_dvd s⟩
    obtain ⟨a, s', hs'p, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hs.ne' p hp.ne_one
    obtain ⟨b, n', hn'p, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
    have hs'0 : s' ≠ 0 := by rintro rfl; simp at hs
    have hn'0 : n' ≠ 0 := by rintro rfl; simp at hn
    have ha : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · rw [h, pow_zero, one_mul] at hps; exact absurd hps hs'p
      · exact h
    have hpc : ∀ m, ¬ p ∣ m → ∀ k, (p ^ k).Coprime m := fun m hm k =>
      Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
    have hlt : s' < p ^ a * s' := by
      have : 2 ≤ p ^ a := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
      have : 0 < s' := Nat.pos_of_ne_zero hs'0
      nlinarith
    have ihs := ih s' hlt (Nat.pos_of_ne_zero hs'0) n' (Nat.pos_of_ne_zero hn'0)
    unfold T
    rw [sum_divisors_coprime_mul (hpc s' hs'p a), Nat.sum_divisors_prime_pow hp]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun d hd =>
      term hp a b s' n' hs'p hn'p i (by simpa [Nat.lt_succ_iff] using hi) d
        (Nat.dvd_of_mem_divisors hd) hs'0]
    rw [← Finset.sum_mul_sum, plocal hp a b ha]
    unfold T at ihs
    rw [ihs, show p ^ a * s' * (p ^ b * n') = p ^ (a + b) * (s' * n') by ring,
      isMultiplicative_sigma.map_mul_of_coprime
        (hpc (s' * n') (fun h => (Nat.Prime.dvd_mul hp).1 h |>.elim hs'p hn'p) (a + b))]
    push_cast; ring

end A182818P

namespace A182818P

open PowerSeries Finset

/-- logarithmic derivative relation F' = G * F -/
def LD (F G : PowerSeries ℚ) : Prop := d⁄dX ℚ F = G * F

lemma ld_one : LD 1 0 := by simp [LD, derivative_one]

lemma ld_mul {F G H K : PowerSeries ℚ} (h1 : LD F G) (h2 : LD H K) : LD (F * H) (G + K) := by
  unfold LD at *
  rw [Derivation.leibniz, h1, h2, smul_eq_mul, smul_eq_mul]
  ring

lemma ld_pow {F G : PowerSeries ℚ} (h : LD F G) (m : ℕ) : LD (F ^ m) ((m : ℚ) • G) := by
  induction m with
  | zero => simpa using ld_one
  | succ m ih =>
    rw [pow_succ]
    have := ld_mul ih h
    convert this using 1
    rw [Nat.cast_succ, add_smul, one_smul]

lemma ld_inv {F G : PowerSeries ℚ} (h : LD F G) (h0 : constantCoeff F ≠ 0) : LD F⁻¹ (-G) := by
  unfold LD at *
  rw [derivative_inv', h]
  have := PowerSeries.inv_mul_cancel F h0
  linear_combination (-(G * F⁻¹)) * this

lemma ld_prod {ι : Type*} (s : Finset ι) (F G : ι → PowerSeries ℚ) (h : ∀ i ∈ s, LD (F i) (G i)) :
    LD (∏ i ∈ s, F i) (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ld_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ld_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma ld_zpow {F G : PowerSeries ℚ} (h : LD F G) (h0 : constantCoeff F ≠ 0) (e : ℤ) :
    LD (OMA.S_oeis_a182818.zpowPS F e) ((e : ℚ) • G) := by
  unfold OMA.S_oeis_a182818.zpowPS
  split_ifs with he
  · have := ld_pow h e.toNat
    convert this using 2
    exact_mod_cast (Int.toNat_of_nonneg he).symm
  · have := ld_pow (ld_inv h h0) (-e).toNat
    convert this using 1
    rw [smul_neg, ← neg_smul]
    congr 1
    have : ((-e).toNat : ℤ) = -e := Int.toNat_of_nonneg (by omega)
    have h2 : (((-e).toNat : ℕ) : ℚ) = ((-e : ℤ) : ℚ) := by exact_mod_cast this
    rw [h2]; push_cast; ring

/-- uniqueness of solutions of F' = G F with given constant term -/
lemma ld_unique {F H G : PowerSeries ℚ} (h1 : LD F G) (h2 : LD H G)
    (h0 : constantCoeff F = constantCoeff H) : F = H := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simpa using h0
    · have e1 := congrArg (coeff n) h1
      have e2 := congrArg (coeff n) h2
      rw [coeff_derivative, coeff_mul] at e1 e2
      have hs : ∑ p ∈ antidiagonal n, coeff p.1 G * coeff p.2 F
          = ∑ p ∈ antidiagonal n, coeff p.1 G * coeff p.2 H := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [ih p.2 (Finset.Nat.antidiagonal.snd_lt hp)]
      have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
      apply mul_right_cancel₀ hn
      rw [e1, e2, hs]

end A182818P

namespace A182818P

open PowerSeries Finset

/-- log derivative of 1 - X^m -/
noncomputable def g (m : ℕ) : PowerSeries ℚ := PowerSeries.mk fun i => -(if m ∣ i + 1 then (m : ℚ) else 0)

lemma ld_factor (m : ℕ) (hm : 1 ≤ m) : LD (1 - X ^ m) (g m) := by
  unfold LD
  ext i
  rw [coeff_derivative, mul_sub, mul_one, map_sub, map_sub, coeff_mul_X_pow', coeff_one, coeff_X_pow]
  simp only [g, coeff_mk]
  by_cases him : m ≤ i
  · rw [if_pos him]
    have h1 : i + 1 = (i - m + 1) + m := by omega
    have h2 : (m ∣ i + 1 ↔ m ∣ i - m + 1) := by rw [h1, Nat.dvd_add_self_right]
    rw [if_neg (by omega), if_neg (by omega)]
    simp only [h2]
    simp
  · rw [if_neg him, if_neg (by omega)]
    by_cases hi : i + 1 = m
    · rw [if_pos hi, if_pos (by rw [hi])]
      rw [← hi]; push_cast; ring
    · rw [if_neg hi, if_neg]
      · simp
      · intro h
        exact hi (Nat.le_antisymm (by omega) (Nat.le_of_dvd (by omega) h))

/-- the finite product of 1 - X^(d k) over 1 <= k <= N -/
noncomputable def FN (d N : ℕ) : PowerSeries ℚ := ∏ k ∈ Icc 1 N, (1 - X ^ (d * k) : PowerSeries ℚ)

lemma ld_FN (d N : ℕ) (hd : 1 ≤ d) : LD (FN d N) (∑ k ∈ Icc 1 N, g (d * k)) :=
  ld_prod _ _ _ fun k hk => ld_factor _ (Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (by omega) (by simp at hk; omega)))

lemma FN_stab (d j : ℕ) (hd : 1 ≤ d) : ∀ M, j ≤ M → coeff j (FN d M) = coeff j (FN d j) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => rfl
  | succ M hjM ih =>
    rw [← ih, FN, Finset.prod_Icc_succ_top (by omega), mul_sub, mul_one, map_sub,
      coeff_mul_X_pow', if_neg (by nlinarith), sub_zero]
    rfl

lemma eta_coeff (d j M : ℕ) (hd : 1 ≤ d) (hM : j ≤ M) :
    coeff j (OMA.S_oeis_a182818.etaAt d) = coeff j (FN d M) := by
  rw [FN_stab d j hd M hM, OMA.S_oeis_a182818.etaAt, coeff_mk]
  rfl

lemma sum_Icc_dvd (d m N : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) (hmN : m ≤ N) :
    ∑ k ∈ Icc 1 N, (if d * k ∣ m then ((d * k : ℕ) : ℚ) else 0)
      = if d ∣ m then (d : ℚ) * (ArithmeticFunction.sigma 1 (m / d) : ℚ) else 0 := by
  rw [← Finset.sum_filter]
  by_cases hdm : d ∣ m
  · rw [if_pos hdm]
    obtain ⟨t, rfl⟩ := hdm
    have ht0 : t ≠ 0 := by rintro rfl; simp at hm
    have hfil : (Icc 1 N).filter (fun k => d * k ∣ d * t) = t.divisors := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      rw [Nat.mul_dvd_mul_iff_left (by omega)]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, ht0⟩
      · rintro ⟨h, _⟩
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) h
        have h2 : t ≤ d * t := Nat.le_mul_of_pos_left t (by omega)
        have h3 : 0 < k := Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero ht0)
        exact ⟨⟨h3, by omega⟩, h⟩
    rw [hfil, Nat.mul_div_cancel_left t (by omega), ArithmeticFunction.sigma_one_apply,
      Nat.cast_sum, Finset.mul_sum]
    push_cast; rfl
  · rw [if_neg hdm, Finset.sum_eq_zero]
    intro k hk
    exact absurd ((Dvd.intro k rfl).trans (Finset.mem_filter.1 hk).2) hdm

/-- log derivative of eta(x^d) -/
noncomputable def Geta (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun i => -(if d ∣ i + 1 then (d : ℚ) * (ArithmeticFunction.sigma 1 ((i + 1) / d) : ℚ) else 0)

lemma coeff_GN (d N i : ℕ) (hd : 1 ≤ d) (hi : i + 1 ≤ N) :
    coeff i (∑ k ∈ Icc 1 N, g (d * k)) = coeff i (Geta d) := by
  rw [map_sum]
  simp only [g, Geta, coeff_mk]
  rw [Finset.sum_neg_distrib, sum_Icc_dvd d (i + 1) N hd (by omega) hi]

lemma ld_eta (d : ℕ) (hd : 1 ≤ d) : LD (OMA.S_oeis_a182818.etaAt d) (Geta d) := by
  unfold LD
  ext n
  have h := congrArg (coeff n) (ld_FN d (n + 1) hd)
  rw [coeff_derivative, coeff_mul] at h
  rw [coeff_derivative, coeff_mul, eta_coeff d (n + 1) (n + 1) hd le_rfl, h]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h1 := Finset.Nat.antidiagonal.fst_lt hp
  have h2 := Finset.Nat.antidiagonal.snd_lt hp
  rw [coeff_GN d (n + 1) p.1 hd (by omega), eta_coeff d p.2 (n + 1) hd (by omega)]

lemma eta_const (d : ℕ) : constantCoeff (OMA.S_oeis_a182818.etaAt d) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, OMA.S_oeis_a182818.etaAt, coeff_mk]
  simp

end A182818P

namespace A182818P

open PowerSeries Finset

noncomputable def Lp (s : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun i => (ArithmeticFunction.sigma 1 (s * (i + 1)) : ℚ)

lemma ld_A (s : ℕ) : LD (OMA.S_oeis_a182818.A s) (Lp s) := by
  have hL : HasSubst (PowerSeries.mk fun n => (ArithmeticFunction.sigma 1 (s * n) : ℚ) / n) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  unfold LD OMA.S_oeis_a182818.A
  rw [derivative_subst hL, derivative_exp, mul_comm]
  congr 1
  ext i
  rw [coeff_derivative, coeff_mk, Lp, coeff_mk]
  have : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast at this ⊢
  field_simp

lemma A_const (s : ℕ) : constantCoeff (OMA.S_oeis_a182818.A s) = 1 := by
  unfold OMA.S_oeis_a182818.A
  have hL : HasSubst (PowerSeries.mk fun n => (ArithmeticFunction.sigma 1 (s * n) : ℚ) / n) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  erw [constantCoeff_subst hL]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    have h0 : constantCoeff (PowerSeries.mk fun n => (ArithmeticFunction.sigma 1 (s * n) : ℚ) / n) = 0 := by
      simp
    simp [hd]
    exact Or.inr h0

theorem all (s : ℕ) (hs : 1 ≤ s) :
    OMA.S_oeis_a182818.A s = ∏ d ∈ s.divisors,
      OMA.S_oeis_a182818.zpowPS (OMA.S_oeis_a182818.etaAt d)
        (-(ArithmeticFunction.moebius d) * (ArithmeticFunction.sigma 1 (s / d) : ℤ)) := by
  have hB := ld_prod s.divisors
    (fun d => OMA.S_oeis_a182818.zpowPS (OMA.S_oeis_a182818.etaAt d)
        (-(ArithmeticFunction.moebius d) * (ArithmeticFunction.sigma 1 (s / d) : ℤ)))
    (fun d => (((-(ArithmeticFunction.moebius d) * (ArithmeticFunction.sigma 1 (s / d) : ℤ)) : ℤ) : ℚ)
      • Geta d)
    (fun d hd => ld_zpow (ld_eta d (Nat.pos_of_mem_divisors hd)) (by rw [eta_const]; norm_num) _)
  have hG : (∑ d ∈ s.divisors, (((-(ArithmeticFunction.moebius d) *
      (ArithmeticFunction.sigma 1 (s / d) : ℤ)) : ℤ) : ℚ) • Geta d) = Lp s := by
    ext i
    rw [map_sum, Lp, coeff_mk]
    have hT := congrArg (Int.cast : ℤ → ℚ) (T_eq s hs (i + 1) (by omega))
    unfold T at hT
    push_cast at hT
    rw [← hT]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [coeff_smul, Geta, coeff_mk, smul_eq_mul]
    push_cast
    split_ifs <;> ring
  rw [hG] at hB
  refine ld_unique (ld_A s) hB ?_
  rw [A_const, map_prod]
  symm
  refine Finset.prod_eq_one fun d _ => ?_
  unfold OMA.S_oeis_a182818.zpowPS
  split_ifs
  · rw [map_pow, eta_const, one_pow]
  · rw [map_pow, constantCoeff_inv, eta_const, inv_one, one_pow]

end A182818P

theorem OMA.solution : type_of% @OMA.S_oeis_a182818.main := A182818P.all
