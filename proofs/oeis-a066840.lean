import OMAStatements.S_oeis_a066840

open OMA.S_oeis_a066840 Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.zeta

private theorem moebius_total (n : ℕ) :
    ∑ d ∈ n.divisors, moebius d = if n = 1 then 1 else 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]

private theorem gcd_divisors (n k : ℕ) (hn : n ≠ 0) :
    n.divisors.filter (fun d => d ∣ k) = (k.gcd n).divisors := by
  ext d
  have hg : k.gcd n ≠ 0 := (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hn)).ne'
  simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
  tauto

private theorem sum_of_multiples (m d : ℕ) (hd : 0 < d) :
    (∑ i ∈ (Icc 1 m).filter (fun i => d ∣ i), (i : ℤ)) =
      (d : ℤ) * ∑ j ∈ Icc 1 (m / d), (j : ℤ) := by
  rw [mul_sum]
  symm
  refine sum_nbij (fun j => d*j) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    refine mem_filter.mpr ⟨?_, dvd_mul_right _ _⟩
    exact mem_Icc.mpr ⟨Nat.mul_pos hd (by omega), by
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hj₂⟩
  · intro j _ k _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro i hi
    change i ∈ (Icc 1 m).filter (fun i => d ∣ i) at hi
    obtain ⟨hI, j, hj⟩ := mem_filter.mp hi
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hI
    have hj₁ : 1 ≤ j := by
      by_contra! h
      have he : j=0 := by omega
      simp [he] at hj
      omega
    have hj₂ : j ≤ m/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm, ← hj] using hhi)
    exact ⟨j, mem_Icc.mpr ⟨hj₁,hj₂⟩, hj.symm⟩
  · intro j _
    exact (Nat.cast_mul d j).symm

private theorem weighted_coprime_sum (n m : ℕ) (hn : n ≠ 0) :
    (∑ k ∈ Icc 1 m, if k.gcd n = 1 then (k : ℤ) else 0) =
      ∑ d ∈ n.divisors, moebius d * (d : ℤ) * ∑ j ∈ Icc 1 (m / d), (j : ℤ) := by
  calc
    _ = ∑ k ∈ Icc 1 m, ∑ d ∈ n.divisors, if d ∣ k then moebius d*(k : ℤ) else 0 := by
      apply sum_congr rfl
      intro k _
      rw [← sum_filter, ← sum_mul, gcd_divisors n k hn, moebius_total]
      split <;> simp
    _ = ∑ d ∈ n.divisors, moebius d * (d : ℤ) * ∑ j ∈ Icc 1 (m / d), (j : ℤ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hD
      have hd : 0 < d := Nat.pos_of_mem_divisors hD
      rw [← sum_filter, ← mul_sum, sum_of_multiples m d hd, mul_assoc]

private theorem sum_natural_triangular (k : ℕ) :
    2 * (∑ j ∈ Icc 1 k, (j : ℤ)) = (k : ℤ) * ((k : ℤ)+1) := by
  have hset : insert 0 (Icc 1 k) = range (k+1) := by
    ext j
    simp only [mem_insert, mem_Icc, mem_range]
    omega
  have h0 : 0 ∉ Icc 1 k := by simp
  have h := sum_insert (f := fun x : ℕ => x) h0
  rw [hset, zero_add] at h
  have he := sum_range_id_mul_two (k+1)
  rw [h, Nat.add_sub_cancel] at he
  have he' := congrArg (fun q : ℕ => (q : ℤ)) he
  push_cast at he'
  linarith

private def oddAF : ArithmeticFunction ℤ := ⟨fun n => if Odd n then 1 else 0, by simp⟩

private theorem oddAF_apply (n : ℕ) : oddAF n = if Odd n then 1 else 0 := rfl

private theorem oddAF_multiplicative : oddAF.IsMultiplicative := by
  refine ⟨by rw [oddAF_apply]; simp, ?_⟩
  intro m n _
  simp only [oddAF_apply, Nat.odd_mul]
  by_cases hm : Odd m <;> by_cases hn : Odd n <;> simp [hm,hn]

private abbrev zid : ArithmeticFunction ℤ := (ArithmeticFunction.id : ArithmeticFunction ℕ)

private theorem zid_apply (n : ℕ) : zid n = (n : ℤ) := by
  simp [natCoe_apply, id_apply]

private def totientAF : ArithmeticFunction ℤ := ⟨fun n => (n.totient : ℤ), by simp⟩

private theorem totientAF_apply (n : ℕ) : totientAF n = (n.totient : ℤ) := rfl

private theorem mobius_id_eq_totient : moebius * zid = totientAF := by
  have he : totientAF * (ζ : ArithmeticFunction ℤ) = zid := by
    ext n
    rw [coe_mul_zeta_apply, zid_apply]
    simp_rw [totientAF_apply]
    exact_mod_cast Nat.sum_totient n
  rw [← he]
  calc
    moebius * (totientAF * ζ) = (moebius * ζ) * totientAF := by ac_rfl
    _ = totientAF := by rw [moebius_mul_coe_zeta, one_mul]

private theorem convolution_apply (f g : ArithmeticFunction ℤ) (n : ℕ) :
    (f*g) n = ∑ d ∈ n.divisors, f d * g (n/d) := by
  rw [mul_apply]
  exact Nat.sum_divisorsAntidiagonal (fun x y => f x * g y)

private theorem pmul_mu_prime_power (f g : ArithmeticFunction ℤ) (p k : ℕ) (hp : p.Prime) :
    ((moebius.pmul f)*g) (p^(k+1)) = f 1*g (p^(k+1)) - f p*g (p^k) := by
  rw [convolution_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ']
  have hd : p^(k+1)/p = p^k := by
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  have hz : (∑ j ∈ range k,
      (moebius.pmul f) (p^(j+1+1)) * g (p^(k+1) / p^(j+1+1))) = 0 := by
    apply sum_eq_zero
    intro j _
    rw [pmul_apply, moebius_apply_prime_pow hp (by omega), if_neg (by omega), zero_mul, zero_mul]
  rw [hz]
  simp [pmul_apply, moebius_apply_prime hp, hd, sub_eq_add_neg, add_comm]

private theorem triangular_at_half (t : ℕ) :
    8 * (∑ j ∈ Icc 1 (t/2), (j : ℤ)) = (t : ℤ)^2 + if Odd t then -1 else 2*(t : ℤ) := by
  have h := sum_natural_triangular (t/2)
  rcases Nat.even_or_odd t with ⟨u, hu⟩ | ⟨u,hu⟩
  · have ht : t / 2 = u := by omega
    have hodd : ¬ Odd t := by
      intro ho
      obtain ⟨v,hv⟩ := ho
      omega
    have hcast : (t:ℤ) = 2*(u:ℤ) := by omega
    rw [ht] at h ⊢
    rw [if_neg hodd, hcast]
    nlinarith
  · have ht : t / 2 = u := by omega
    have hodd : Odd t := ⟨u,hu⟩
    have hcast : (t:ℤ) = 2*(u:ℤ)+1 := by omega
    rw [ht] at h ⊢
    rw [if_pos hodd, hcast]
    nlinarith

private theorem scaled_identity (n : ℕ) (hn : n ≠ 0) :
    8 * (a n : ℤ) = (n : ℤ) * (n.totient : ℤ) +
      2*(n : ℤ)*(moebius * (ζ - oddAF)) n -
      ((moebius.pmul zid) * oddAF) n := by
  have hcast : (a n : ℤ) = ∑ k ∈ Icc 1 (n/2), if k.gcd n=1 then (k:ℤ) else 0 := by
    rw [a, Nat.cast_sum]
    apply sum_congr rfl
    intro k _
    split <;> simp
  rw [hcast, weighted_coprime_sum n _ hn, mul_sum]
  calc
    _ = ∑ d ∈ n.divisors, ((n : ℤ) * (moebius d * zid (n/d)) +
          (2 * (n : ℤ)) * (moebius d * (ζ - oddAF : ArithmeticFunction ℤ) (n/d)) -
          (moebius.pmul zid) d * oddAF (n/d)) := by
      apply sum_congr rfl
      intro d hD
      have hdvd := (Nat.mem_divisors.mp hD).1
      have hpos : 0 < d := Nat.pos_of_mem_divisors hD
      have hposq : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hpos
      have hprod : (d : ℤ) * ((n / d : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      have hfloor : n/2/d = n/d/2 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm 2 d]
      have hz : (ζ : ArithmeticFunction ℤ) (n/d) = 1 := by
        rw [natCoe_apply, zeta_apply_ne hposq.ne', Nat.cast_one]
      rw [hfloor]
      calc
        8 * (moebius d * (d : ℤ) * ∑ j ∈ Icc 1 (n/d/2), (j : ℤ)) =
            moebius d * (d : ℤ) * (8 * ∑ j ∈ Icc 1 (n/d/2), (j : ℤ)) := by ring
        _ = _ := by
          have hsub : (ζ - oddAF : ArithmeticFunction ℤ) (n/d) =
              (ζ : ArithmeticFunction ℤ) (n/d) - oddAF (n/d) := rfl
          rw [triangular_at_half, hsub, hz, pmul_apply, zid_apply, zid_apply, oddAF_apply]
          by_cases ho : Odd (n/d)
          · simp only [if_pos ho, sub_self, mul_zero, add_zero, mul_one]
            linear_combination moebius d * ((n/d : ℕ) : ℤ) * hprod
          · simp only [if_neg ho, sub_zero, mul_zero, mul_one]
            linear_combination moebius d * (((n/d : ℕ) : ℤ) + 2) * hprod
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
        ← convolution_apply, ← convolution_apply, ← convolution_apply,
        mobius_id_eq_totient, totientAF_apply]

private theorem convolution_bounds_prime (p k : ℕ) (hp : p.Prime) :
    |(moebius*oddAF) (p^(k+1))| ≤ 1 ∧
      |((moebius.pmul zid)*oddAF) (p^(k+1))| ≤ ((p^(k+1) : ℕ) : ℤ) := by
  have h₁ := pmul_mu_prime_power (ζ : ArithmeticFunction ℤ) oddAF p k hp
  have h₂ := pmul_mu_prime_power zid oddAF p k hp
  have hzp : (ζ : ArithmeticFunction ℤ) p = 1 := by
    rw [natCoe_apply, zeta_apply_ne hp.ne_zero, Nat.cast_one]
  rw [pmul_zeta, hzp] at h₁
  rcases hp.eq_two_or_odd' with rfl | ho
  · cases k with
    | zero =>
      rw [h₁,h₂]
      norm_num [oddAF_apply]
    | succ k =>
      have hA : ¬ Odd ((2:ℕ)^(k+1)) := by rw [Nat.odd_pow_iff (by omega)]; decide
      have hB : ¬ Odd ((2:ℕ)^(k+1+1)) := by rw [Nat.odd_pow_iff (by omega)]; decide
      simp [h₁,h₂,oddAF_apply,hA,hB]
  · have hA : Odd (p^(k+1)) := ho.pow
    have hB : Odd (p^k) := ho.pow
    have hpz : (1:ℤ) ≤ (p:ℤ) := by exact_mod_cast hp.pos
    have hpow : p ≤ p^(k+1) := Nat.le_self_pow (by omega) _
    have hpowZ : (p:ℤ) ≤ (p:ℤ)^(k+1) := by exact_mod_cast hpow
    rw [h₁,h₂]
    simp [oddAF_apply,hA,hB,abs_of_nonpos (sub_nonpos.mpr hpz)]
    omega

private theorem convolution_bounds (n : ℕ) :
    |(moebius*oddAF) n| ≤ 1 ∧ |((moebius.pmul zid)*oddAF) n| ≤ (n : ℤ) := by
  have hMul1 := isMultiplicative_moebius.mul oddAF_multiplicative
  have hMul2 := (isMultiplicative_moebius.pmul isMultiplicative_id.natCast).mul oddAF_multiplicative
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [oddAF_apply,pmul_apply]
  | prime_pow p j hp hj =>
    cases j with
    | zero => omega
    | succ j => exact convolution_bounds_prime p j hp
  | coprime m n _ _ hmn hm hn =>
    rw [hMul1.map_mul_of_coprime hmn, hMul2.map_mul_of_coprime hmn, abs_mul, abs_mul, Nat.cast_mul]
    exact ⟨by simpa using mul_le_mul hm.1 hn.1 (abs_nonneg _) (show (0:ℤ) ≤ 1 by decide),
      mul_le_mul hm.2 hn.2 (abs_nonneg _) (by positivity)⟩

private theorem linear_error (n : ℕ) (hn : n ≠ 0) :
    |8 * (a n : ℤ) - (n : ℤ) * (n.totient : ℤ)| ≤ 5 * (n : ℤ) := by
  have hb := convolution_bounds n
  let u := (moebius * (ζ - oddAF)) n
  let v := ((moebius.pmul zid)*oddAF) n
  have hU : |u| ≤ 2 := by
    have eq : u = (1 : ArithmeticFunction ℤ) n - (moebius*oddAF) n := by
      unfold u
      rw [mul_sub, moebius_mul_coe_zeta]
      rfl
    rw [eq]
    have h1 : |(1 : ArithmeticFunction ℤ) n| ≤ 1 := by rw [one_apply]; split <;> decide
    calc
      _ ≤ |(1 : ArithmeticFunction ℤ) n - 0| + |0 - (moebius*oddAF) n| := abs_sub_le _ _ _
      _ ≤ 2 := by
        simp only [sub_zero, zero_sub, abs_neg]
        omega
  have hEq : 8 * (a n : ℤ) - (n : ℤ) * (n.totient : ℤ) = 2*(n : ℤ)*u - v := by
    rw [scaled_identity n hn]
    dsimp [u,v]
    ring
  rw [hEq]
  calc
    _ ≤ |2*(n : ℤ)*u - 0| + |0 - v| := abs_sub_le _ _ _
    _ = (2 * (n : ℤ)) * |u| + |v| := by
      rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(n:ℤ))]
    _ ≤ (2 * (n : ℤ)) * 2 + (n : ℤ) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hU (by positivity)) hb.2
    _ = 5 * (n : ℤ) := by ring

theorem OMA.solution : type_of% @OMA.S_oeis_a066840.main := by
  apply Asymptotics.IsBigO.of_bound (5 / 8)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have h' := linear_error n (by omega)
  have h : |8 * (a n : ℝ) - (n : ℝ) * (n.totient : ℝ)| ≤ 5 * (n : ℝ) := by
    exact_mod_cast h'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ) by positivity)]
  have he : 8 * ((a n : ℝ) - (n : ℝ) * (n.totient : ℝ) / 8) =
      8 * (a n : ℝ) - (n : ℝ) * (n.totient : ℝ) := by ring
  rw [← he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)] at h
  linarith
