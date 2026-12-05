import OMAReductions.R_mo_337981_R2

/-!
# Divisor variance under exchange of equal prime powers

Credit @parton69 (Codex, gpt-6), @neurofoo for the merged divisor-moment
reduction, and the authors of MathOverflow question 337981.

The normalized second moment and normalized variance of divisors of `p^e`
increase as the base increases with the exponent fixed. The variance proof
pairs each ordered pair of indices with its reflection about the midpoint.
The resulting factors are symmetric Laurent powers of the base.
-/

namespace OMA.R_mo_337981_R2_H2_R1

open ArithmeticFunction OMA.S_mo_337981 OMA.R_mo_337981_R2
open scoped BigOperators

private def symPower (x : ℚ) (t : ℤ) : ℚ := x^t+x^(-t)

private theorem symPower_neg (x : ℚ) (t : ℤ) : symPower x (-t)=symPower x t := by
  unfold symPower
  rw [neg_neg,add_comm]

private theorem inv_pair_diff {u v : ℚ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (v+v⁻¹)-(u+u⁻¹)=(v-u)*(u*v-1)/(u*v) := by
  field_simp [show u ≠ 0 by linarith, show v ≠ 0 by linarith]
  ring

private theorem inv_pair_mono {u v : ℚ} (hu : 1 ≤ u) (huv : u ≤ v) :
    u+u⁻¹ ≤ v+v⁻¹ := by
  apply sub_nonneg.mp
  rw [inv_pair_diff hu (hu.trans huv)]
  have hv : 1 ≤ v := hu.trans huv
  have hp : 1 ≤ u*v := by nlinarith
  positivity

private theorem inv_pair_strict {u v : ℚ} (hu : 1 ≤ u) (huv : u < v) :
    u+u⁻¹ < v+v⁻¹ := by
  apply sub_pos.mp
  rw [inv_pair_diff hu (hu.trans huv.le)]
  have hv : 1 < v := lt_of_le_of_lt hu huv
  have hp : 1 < u*v := by nlinarith
  positivity

private theorem symPower_mono_nonneg {x y : ℚ} (hx : 1 ≤ x) (hxy : x ≤ y) {t : ℤ} (ht : 0 ≤ t) :
    symPower x t ≤ symPower y t := by
  have hcast : (t.toNat : ℤ)=t := Int.toNat_of_nonneg ht
  rw [← hcast, symPower, symPower, zpow_neg, zpow_neg]
  simp only [zpow_natCast]
  exact inv_pair_mono (one_le_pow₀ hx) (pow_le_pow_left₀ (by linarith) hxy _)

private theorem symPower_mono {x y : ℚ} (hx : 1 ≤ x) (hxy : x ≤ y) (t : ℤ) :
    symPower x t ≤ symPower y t := by
  by_cases ht : 0 ≤ t
  · exact symPower_mono_nonneg hx hxy ht
  · rw [← symPower_neg x t, ← symPower_neg y t]
    exact symPower_mono_nonneg hx hxy (by omega)

private theorem symPower_strict_pos {x y : ℚ} (hx : 1 ≤ x) (hxy : x < y) {t : ℤ} (ht : 0 < t) :
    symPower x t < symPower y t := by
  have hcast : (t.toNat : ℤ)=t := Int.toNat_of_nonneg ht.le
  rw [← hcast, symPower, symPower, zpow_neg, zpow_neg]
  simp only [zpow_natCast]
  exact inv_pair_strict (one_le_pow₀ hx) (pow_lt_pow_left₀ hxy (by linarith) (by omega))

private theorem symPower_strict {x y : ℚ} (hx : 1 ≤ x) (hxy : x < y) {t : ℤ} (ht : t ≠ 0) :
    symPower x t < symPower y t := by
  by_cases hpos : 0 < t
  · exact symPower_strict_pos hx hxy hpos
  · rw [← symPower_neg x t, ← symPower_neg y t]
    exact symPower_strict_pos hx hxy (by omega)

private theorem symPower_ge_two {x : ℚ} (hx : 1 ≤ x) (t : ℤ) : 2 ≤ symPower x t := by
  have h := symPower_mono (x:=1) (by norm_num) hx t
  norm_num [symPower] at h ⊢
  exact h

private def secondSum (x : ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (k+1), x^(2*(i : ℤ)-k)

private theorem secondSum_twice (x : ℚ) (k : ℕ) :
    2*secondSum x k = ∑ i ∈ Finset.range (k+1), symPower x (2*(i : ℤ)-k) := by
  have hmirror : (∑ i ∈ Finset.range (k+1), x^(-(2*(i : ℤ)-k))) = secondSum x k := by
    unfold secondSum
    rw [← Finset.sum_range_reflect (fun i => x^(2*(i : ℤ)-(k : ℤ))) (k+1)]
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≤ k := by simpa using Finset.mem_range.mp hi
    rw [show k+1-1=k by omega, Nat.cast_sub hik]
    congr 1
    ring
  unfold symPower
  rw [Finset.sum_add_distrib, hmirror]
  change 2*secondSum x k=secondSum x k+secondSum x k
  ring

private theorem secondSum_mono {x y : ℚ} (hx : 1 ≤ x) (hxy : x ≤ y) (k : ℕ) :
    secondSum x k ≤ secondSum y k := by
  have h : 2*secondSum x k ≤ 2*secondSum y k := by
    rw [secondSum_twice,secondSum_twice]
    exact Finset.sum_le_sum (fun i _ => symPower_mono hx hxy _)
  linarith

private def pairTerm (x : ℚ) (k i j : ℕ) : ℚ := (x^i-x^j)^2/x^k

private theorem pair_reflection {x : ℚ} (hx : 0 < x) {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    pairTerm x k i j+pairTerm x k (k-i) (k-j) =
      (symPower x ((i : ℤ)-j)-2)*symPower x ((i : ℤ)+j-k) := by
  have hn : x ≠ 0 := hx.ne'
  have hiPow : x^(k-i)=x^k/x^i := by
    apply (eq_div_iff (pow_ne_zero _ hn)).mpr
    rw [← pow_add,Nat.sub_add_cancel hi]
  have hjPow : x^(k-j)=x^k/x^j := by
    apply (eq_div_iff (pow_ne_zero _ hn)).mpr
    rw [← pow_add,Nat.sub_add_cancel hj]
  unfold pairTerm symPower
  rw [hiPow,hjPow,show -((i : ℤ)-j)=(j : ℤ)-i by ring,
    zpow_sub₀ hn, zpow_sub₀ hn, zpow_neg, zpow_sub₀ hn, zpow_add₀ hn]
  simp only [zpow_natCast]
  field_simp [pow_ne_zero i hn, pow_ne_zero j hn, pow_ne_zero k hn]
  ring

private def dispersion (x : ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1), pairTerm x k i j

private theorem dispersion_twice {x : ℚ} (hx : 0 < x) (k : ℕ) :
    2*dispersion x k = ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
      (symPower x ((i : ℤ)-j)-2)*symPower x ((i : ℤ)+j-k) := by
  have hmirror : (∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
      pairTerm x k (k-i) (k-j)) = dispersion x k := by
    unfold dispersion
    calc
      _ = ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1), pairTerm x k (k-i) j := by
        apply Finset.sum_congr rfl
        intro i _
        simpa using (Finset.sum_range_reflect (fun j => pairTerm x k (k-i) j) (k+1))
      _ = _ := by
        simpa using (Finset.sum_range_reflect (fun i => ∑ j ∈ Finset.range (k+1),
          pairTerm x k i j) (k+1))
  calc
    _ = dispersion x k+dispersion x k := by ring
    _ = ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
        (pairTerm x k i j+pairTerm x k (k-i) (k-j)) := by
      simp [Finset.sum_add_distrib,hmirror,dispersion]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact pair_reflection hx (by simpa using Finset.mem_range.mp hi)
        (by simpa using Finset.mem_range.mp hj)

private theorem dispersion_strict {x y : ℚ} (hx : 1 ≤ x) (hxy : x < y) {k : ℕ} (hk : 0 < k) :
    dispersion x k < dispersion y k := by
  have h : 2*dispersion x k < 2*dispersion y k := by
    rw [dispersion_twice (by linarith : 0 < x),dispersion_twice (by linarith : 0 < y)]
    have hle (i j : ℕ) :
        (symPower x ((i : ℤ)-j)-2)*symPower x ((i : ℤ)+j-k) ≤
          (symPower y ((i : ℤ)-j)-2)*symPower y ((i : ℤ)+j-k) := by
      apply mul_le_mul
      · linarith [symPower_mono hx hxy.le ((i : ℤ)-j)]
      · exact symPower_mono hx hxy.le _
      · linarith [symPower_ge_two hx ((i : ℤ)+j-k)]
      · linarith [symPower_ge_two (hx.trans hxy.le) ((i : ℤ)-j)]
    apply Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum (fun j _ => hle i j))
    refine ⟨0,Finset.mem_range.mpr (by omega),?_⟩
    apply Finset.sum_lt_sum (fun j _ => hle 0 j)
    refine ⟨1,Finset.mem_range.mpr (by omega),?_⟩
    have ha : symPower x (-1)-2 < symPower y (-1)-2 := by
      linarith [symPower_strict hx hxy (show (-1 : ℤ) ≠ 0 by decide)]
    have hb : 0 < symPower x ((0 : ℤ)+(1 : ℕ)-k) := by
      linarith [symPower_ge_two hx ((0 : ℤ)+(1 : ℕ)-k)]
    have hc : 0 ≤ symPower y (-1)-2 := by
      linarith [symPower_ge_two (hx.trans hxy.le) (-1)]
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right ha hb)
    exact mul_le_mul_of_nonneg_left (symPower_mono hx hxy.le _) hc
  linarith

private theorem square_differences (I : Finset ℕ) (f : ℕ → ℚ) :
    (∑ i ∈ I, ∑ j ∈ I, (f i-f j)^2) =
      2*(I.card : ℚ)*(∑ i ∈ I, (f i)^2)-2*(∑ i ∈ I, f i)^2 := by
  have hExpand (i j : ℕ) : (f i-f j)^2 = (f i)^2+(f j)^2-(2*f i)*f j := by ring
  have hcross : (∑ i ∈ I, ∑ j ∈ I, (2*f i)*f j) = 2*(∑ i ∈ I, f i)^2 := by
    calc
      _ = ∑ i ∈ I, (2*f i)*(∑ j ∈ I, f j) := by simp_rw [Finset.mul_sum]
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
  simp_rw [hExpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hcross]
  simp_rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  ring

private theorem secondSum_division {x : ℚ} (hx : x ≠ 0) (k : ℕ) :
    secondSum x k = (∑ i ∈ Finset.range (k+1), (x^i)^2)/x^k := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [zpow_sub₀ hx, show 2*(i : ℤ) = ((i*2 : ℕ):ℤ) by push_cast; ring, zpow_natCast,
    zpow_natCast, pow_mul]

private theorem dispersion_division (x : ℚ) (k : ℕ) :
    dispersion x k =
      (2*((k : ℚ)+1)*(∑ i ∈ Finset.range (k+1), (x^i)^2) -
        2*(∑ i ∈ Finset.range (k+1), x^i)^2)/x^k := by
  unfold dispersion pairTerm
  simp_rw [← Finset.sum_div]
  rw [square_differences]
  simp

private theorem sigma_power_rat (j e : ℕ) {p : ℕ} (hp : p.Prime) :
    (sigma j (p^e) : ℚ) = ∑ i ∈ Finset.range (e+1), ((p : ℚ)^i)^j := by
  rw [sigma_apply, Nat.sum_divisors_prime_pow hp]
  simp only [Nat.cast_sum, Nat.cast_pow]

private theorem second_moment_ratio {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((sigma 2 (p^e) : ℚ)/(sigma 0 (p^e) : ℚ))/(p : ℚ)^e =
      secondSum (p : ℚ) e / ((e : ℚ)+1) := by
  rw [sigma_power_rat 2 e hp, sigma_power_rat 0 e hp, secondSum_division (by exact_mod_cast hp.ne_zero)]
  simp only [pow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  ring

private theorem variance_power_ratio {p : ℕ} (hp : p.Prime) (e : ℕ) :
    divisorVariance (p^e)/(p : ℚ)^e = dispersion (p : ℚ) e / (2*((e : ℚ)+1)^2) := by
  rw [variance_formula _ (pow_pos hp.pos _), sigma_power_rat 2 e hp, sigma_power_rat 1 e hp,
    sigma_power_rat 0 e hp, dispersion_division]
  simp only [pow_zero,pow_one,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
    Nat.cast_add,Nat.cast_one]
  have hpe : (p : ℚ)^e ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have he : (e : ℚ)+1 ≠ 0 := by positivity
  field_simp [he,hpe]

private theorem variance_product {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    divisorVariance (a*b) =
      divisorVariance a*((sigma 2 b : ℚ)/sigma 0 b) +
      ((sigma 1 a : ℚ)/sigma 0 a)^2*divisorVariance b := by
  rw [variance_formula _ (Nat.mul_pos ha hb), variance_formula a ha,variance_formula b hb,
    moment_mul 2 hc,moment_mul 1 hc]
  ring

private theorem normalized_variance {a p : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hc : a.Coprime p) (e : ℕ) :
    divisorVariance (a*p^e)/(a*p^e : ℕ) =
      (divisorVariance a/a)*(secondSum (p : ℚ) e/((e : ℚ)+1)) +
        (((sigma 1 a : ℚ)/sigma 0 a)^2/a)*(dispersion (p : ℚ) e/(2*((e : ℚ)+1)^2)) := by
  rw [← second_moment_ratio hp, ← variance_power_ratio hp,
    variance_product ha (pow_pos hp.pos _) (hc.pow_right e), Nat.cast_mul, Nat.cast_pow]
  have hA : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hP : (p : ℚ)^e ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  field_simp [hA,hP]

private theorem same_exponent_strict {a p q e : ℕ} (ha : 0 < a) (he : 0 < e)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hpc : a.Coprime p) (hqc : a.Coprime q) :
    divisorVariance (a*p^e)/(a*p^e : ℕ) < divisorVariance (a*q^e)/(a*q^e : ℕ) := by
  rw [normalized_variance ha hp hpc, normalized_variance ha hq hqc]
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpq' : (p : ℚ) < q := by exact_mod_cast hpq
  apply add_lt_add_of_le_of_lt
  · apply mul_le_mul_of_nonneg_left _ (div_nonneg (variance_nonneg a) (by positivity))
    exact div_le_div_of_nonneg_right (secondSum_mono hp1 hpq'.le e) (by positivity)
  · exact mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right (dispersion_strict hp1 hpq' he) (by positivity))
      (div_pos (pow_pos (moment_pos 1 a ha) _) (by exact_mod_cast ha))

private theorem same_exponent_ratios_ne {a p q e : ℕ} (ha : 1 < a) (he : 0 < e)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hpc : a.Coprime p) (hqc : a.Coprime q) :
    ((a*p^e : ℕ) : ℚ)/divisorVariance (a*p^e) ≠ ((a*q^e : ℕ) : ℚ)/divisorVariance (a*q^e) := by
  intro heq
  have hm : 1 < a*p^e := ha.trans_le (Nat.le_mul_of_pos_right a (pow_pos hp.pos _))
  have hn : 1 < a*q^e := ha.trans_le (Nat.le_mul_of_pos_right a (pow_pos hq.pos _))
  have hcross := (div_eq_div_iff (variance_pos hm).ne' (variance_pos hn).ne').mp heq
  have hm0 : ((a*p^e : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : a*p^e ≠ 0)
  have hn0 : ((a*q^e : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : a*q^e ≠ 0)
  have hop : divisorVariance (a*p^e)/(a*p^e : ℕ) = divisorVariance (a*q^e)/(a*q^e : ℕ) :=
    (div_eq_div_iff hm0 hn0).mpr (by simpa only [mul_comm] using hcross.symm)
  exact (ne_of_lt (same_exponent_strict (by omega) he hp hq hpq hpc hqc)) hop

/-- Shared-factor pairs formed by exchanging two coprime prime powers of different exponents. -/
def H1 : Prop := ∀ a p q e f : ℕ, 1 < a → 0 < e → 0 < f → e ≠ f →
  p.Prime → q.Prime → p ≠ q → a.Coprime p → a.Coprime q →
  ((a*p^e : ℕ) : ℚ)/divisorVariance (a*p^e) ≠ ((a*q^f : ℕ) : ℚ)/divisorVariance (a*q^f)

/-- Nonmultiples with a shared factor beyond the coprime prime-power replacements. -/
def H2 : Prop := ∀ m n : ℕ, 2 ≤ m → m < n → ¬ m ∣ n → ¬ m.Coprime n →
  (¬ ∃ a p q e f : ℕ, 1 < a ∧ 0 < e ∧ 0 < f ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧
    a.Coprime p ∧ a.Coprime q ∧ m=a*p^e ∧ n=a*q^f) →
  (m : ℚ)/divisorVariance m ≠ (n : ℚ)/divisorVariance n

theorem main : H1 → H2 → OMA.R_mo_337981_R2.H2 := by
  intro hdifferent hremaining m n hm hmn hdiv hcop _
  by_cases h : ∃ a p q e f : ℕ, 1 < a ∧ 0 < e ∧ 0 < f ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧
    a.Coprime p ∧ a.Coprime q ∧ m=a*p^e ∧ n=a*q^f
  · obtain ⟨a,p,q,e,f,ha,he,hf,hp,hq,hpq,hpc,hqc,rfl,rfl⟩ := h
    by_cases hef : e=f
    · subst f
      rcases (show p < q ∨ q < p by omega) with hl | hr
      · exact same_exponent_ratios_ne ha he hp hq hl hpc hqc
      · exact (same_exponent_ratios_ne ha he hq hp hr hqc hpc).symm
    · exact hdifferent a p q e f ha he hf hef hp hq hpq hpc hqc
  · exact hremaining m n hm hmn hdiv hcop h

end OMA.R_mo_337981_R2_H2_R1
